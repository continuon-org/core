// SPDX-License-Identifier: MIT OR Apache-2.0
// The loader and comparison are inputs. Keep all lane, queue and transmit control.
`default_nettype none
module job_change(input clk, rst, load, label, receipt, input [63:0] first, output ok);
    localparam N = `LANES;
    localparam PERIOD = 2604;
    wire [N-1:0] running, valid, found, waiting, turn;
    wire [9*N-1:0] warmup;
    wire [64*N-1:0] counter, result, queued;
    wire [1152*N-1:0] header;
    wire hit_valid, loaded, holding, sending, tx;
    wire [63:0] hit_counter, loaded_check;
    wire [71:0] held;
    wire [89:0] message;
    wire [6:0] tx_bits;
    wire [15:0] tx_clocks;

    // expose -cut gives the real lane result and a separate queue input.
    // Route the loaded header bit as a job label in all 64 payload positions.
    pow_uart dut(
        .clk(clk), .rst(1'b0), .rx(1'b1), .tx(tx),
        .rst_q(rst), .load(load), .job({1408'd0, first, 191'd0, label}), .check({64{receipt}}),
        .\miner.turn (turn), .\miner.waiting (waiting), .\miner.waiting_counter (queued),
        .\miner.found (found), .hit_valid(hit_valid), .hit_counter(hit_counter),
        .loaded(loaded), .loaded_check(loaded_check), .holding(holding), .held(held),
        .sending(sending), .message(message), .tx_bits(tx_bits), .tx_clocks(tx_clocks)
        `include "lanes.vh"
    );

    reg active, pending, owner, ack;
    reg [7:0] age;
    reg [63:0] next_result, expected;
    reg [N-1:0] eligible;
    reg [6:0] left;
    reg [11:0] phase;
    reg [89:0] frame;

    always @(posedge clk) begin
        if (rst) begin
            active <= 0;
            pending <= 0;
        end else if (load) begin
            active <= 1;
            pending <= 1;
            owner <= label;
            ack <= receipt;
        end else if (left == 0) pending <= 0;

        // 216 pipeline clocks plus two comparison clocks. Advance on misses too.
        eligible <= !rst && !load && active && age == 218 ? valid : 0;
        expected <= next_result;
        if (load) begin
            age <= 0;
            next_result <= first;
        end else if (active) begin
            if (age < 218) age <= age + 1;
            else next_result <= next_result + N;
        end
    end

    // During warmup, the lane leads the next eligible counter by age strides.
    // Once warmup ends, age saturates and only next_result advances.
    genvar i;
    wire [N-1:0] lane_ok;
    generate for (i = 0; i < N; i = i + 1) begin : lanes
        assign lane_ok[i] = running[i] == active && found[i] == eligible[i]
          && (!active || (header[1152*i] == owner && age <= 218 && warmup[9*i+:9] + age == 218
              && counter[64*i+:64] == next_result + N * age + i))
          && (!found[i] || (active && result[64*i+:64] == expected + i))
          && (!waiting[i] || (active && queued[64*i+:64] == {64{owner}}));
    end endgenerate

    // The old message may finish during replacement. Start a fresh message
    // only when idle. Follow all 90 bits including start and stop bits.
    wire [71:0] reply = pending ? {{64{ack}}, 8'h4a} : {{64{owner}}, held[7:0]};
    integer b;
    always @(posedge clk) begin
        if (rst) begin
            left <= 0;
            frame <= {90{1'b1}};
        end else if (left != 0) begin
            if (phase == PERIOD - 1) begin
                frame <= {1'b1, frame[89:1]};
                left <= left - 1;
                phase <= 0;
            end else phase <= phase + 1;
        end else if (pending || holding) begin
            for (b = 0; b < 9; b = b + 1)
                frame[10*b+:10] <= {1'b1, reply[8*b+:8], 1'b0};
            left <= 90;
            phase <= 0;
        end
    end

    // A valid slot, offered hit or held hit carries this job's label. A held hit
    // cannot survive while an acknowledgement is pending.
    assign ok = (&lane_ok) && (|turn) && !(|(turn & (turn - 1'b1)))
        && (!hit_valid || (active && hit_counter == {64{owner}}))
        && loaded == pending && (!pending || (active && loaded_check == {64{ack}}))
        && (!holding || (active && !pending && held[71:8] == {64{owner}}
                            && (held[7:0] == 8'h48 || held[7:0] == 8'h4c)))
        && sending == (left != 0) && tx == frame[0] && message == frame
        && (!sending || (left <= 90 && phase < PERIOD
                        && tx_bits + 1 == left && tx_clocks + phase == PERIOD - 1));
endmodule
`default_nettype wire

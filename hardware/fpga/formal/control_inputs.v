// SPDX-License-Identifier: MIT OR Apache-2.0
// Neither check needs the datapath. SAT may choose either answer independently
// on each lane and clock. The serial test forces hits to keep the queues busy.
`default_nettype none
module pow_hash(input clk, input [1151:0] header, input [255:0] context_hash,
                input [63:0] counter, outer_counter, output [255:0] digest);
    assign digest = 0;
endmodule

module meets_target(input clk, input [255:0] digest, target, output valid);
`ifdef WITNESS
    assign valid = 1;
`else
    (* anyseq *) wire answer;
    assign valid = answer;
`endif
endmodule
`default_nettype wire

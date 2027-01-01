"""Internal MPyC worker. Use private_gate.evaluate, not this file directly."""
import asyncio
from itertools import combinations
import json
import socket
import signal
import sys


class LocalLoop(asyncio.SelectorEventLoop):
    # MPyC 0.11 normally listens on every interface, even with -P 127.0.0.1.
    # Supply the already-bound descriptor instead, without changing MPC math.
    async def create_server(self, factory, *, port, ssl):
        sock = socket.socket(fileno=fd)
        if sock.getsockname() != ("127.0.0.1", port) or ssl is not None:
            sock.close()
            raise RuntimeError("unexpected listener")
        return await super().create_server(factory, sock=sock)


async def run(row):
    if (len(mpc.parties) != 3 or mpc.threshold != 1
            or any(p.host != "127.0.0.1" for p in mpc.parties)):
        raise RuntimeError("requires three local parties")
    await mpc.start()
    integer = mpc.SecInt(8)
    rows = mpc.input([integer(bit) for bit in row])
    checks = [1 - rows[a][j] * rows[b][j]
              for a, b in combinations(range(3), 2) for j in range(4)]
    result = await mpc.output(mpc.prod(checks))
    await mpc.shutdown()
    print(int(result))


if __name__ == "__main__":
    fd = int(sys.argv.pop())
    # Independent parties submit a single JSON line; EOF also works.
    signal.alarm(60)
    data = json.loads(sys.stdin.readline())
    if type(data) is not list or len(data) != 4 or not all(
            type(x) is int and x in (0, 1) for x in data):
        raise ValueError("expected four integer bits")
    import mpyc
    if mpyc.__version__ != "0.11":
        raise RuntimeError("requires MPyC 0.11")
    asyncio.set_event_loop(LocalLoop())
    from mpyc.runtime import mpc
    mpc.run(run(data))
    signal.alarm(0)

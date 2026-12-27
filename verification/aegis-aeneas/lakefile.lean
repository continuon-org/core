import Lake
open Lake DSL

package «aegis-aeneas»

-- The commit of the Aeneas release in `../rules-aeneas/install.sh`. Change both together.
require aeneas from git "https://github.com/AeneasVerif/aeneas" @
  "7d2dc3990a5947c7769da8ef5e16c028fc49b592" / "backends/lean"

require «aegis-checker» from "../../lean/aegis-checker"

@[default_target]
lean_lib AegisAeneas

@[default_target]
lean_exe axioms where
  root := `Axioms
  supportInterpreter := true

import Lean

/-! Cross-platform driver. All mathematical checks live in the Lake targets. -/
open Lean

private def runLake (args : Array String) : IO Unit := do
  let threads := (← IO.getEnv "LEAN_NUM_THREADS").getD "4"
  (← IO.getStdout).flush
  let child ← IO.Process.spawn {
    cmd := "lake", args := args
    env := #[("LEAN_NUM_THREADS", some threads), ("LEAN_ABORT_ON_PANIC", some "1")]
  }
  let code ← child.wait
  if code != 0 then
    throw <| IO.userError s!"lake {String.intercalate " " args.toList} failed (exit {code})."

/-- Pass only actual mathlib roots to the cache tool. It fetches their dependencies. -/
private def importsForCache : IO (Array String) := do
  let mut roots := #[]
  for file in #["FirstProof.lean", "SecondProof.lean"] do
    for line in (← IO.FS.readFile file).splitOn "\n" do
      let line := line.trim
      if line.startsWith "import Mathlib." then
        let name := (line.drop 7).trim
        unless roots.contains name do
          roots := roots.push name
  if roots.isEmpty then throw <| IO.userError "No mathlib imports found."
  return roots

private def checkConfig : IO Unit := do
  let version := (← IO.FS.readFile "lean-toolchain").trim
  unless version == "leanprover/lean4:v4.19.0" && Lean.versionString == "4.19.0" do
    throw <| IO.userError s!"Use Lean 4.19.0 in this directory. Found Lean {Lean.versionString}."
  unless (← IO.FS.readFile "makefile.toml") == (← IO.FS.readFile "lakefile.toml") do
    throw <| IO.userError "The two Lake configuration files differ."
  let expected := Json.mkObj [
    ("challenge_module", toJson "CheckFirst"),
    ("solution_module", toJson "CheckSecond"),
    ("theorem_names", toJson #["Dujella.problem_1_7d"]),
    ("permitted_axioms", toJson #["propext", "Classical.choice", "Quot.sound"])]
  let config ← IO.ofExcept <| Json.parse (← IO.FS.readFile "comparator.json")
  unless config == expected do
    throw <| IO.userError "comparator.json does not match the two checked targets and axiom policy."
  unless ← System.FilePath.pathExists "lake-manifest.json" do
    throw <| IO.userError "Missing lake-manifest.json. Restore the supplied dependency lock."

def main (args : List String) : IO Unit := do
  if args.contains "--help" then
    IO.println "Options: --fresh rebuilds local proofs. --skip-cache skips the mathlib download."
    return
  for arg in args do
    unless ["--fresh", "--skip-cache"].contains arg do
      throw <| IO.userError s!"Unknown option {arg}. Use --help for options."
  checkConfig
  IO.println s!"Lean {Lean.versionString}. Checking both proofs separately."
  let roots ← importsForCache
  if args.contains "--fresh" then
    runLake #["clean", "dnFiniteness"]
  unless args.contains "--skip-cache" do
    IO.println s!"Preparing the mathlib cache for {roots.size} imports and their dependencies."
    runLake (#["exe", "cache", "get"] ++ roots)
  -- A first build warms the larger targets in sequence to limit peak memory.
  IO.println "Building the first proof. Large proofs can take several minutes."
  runLake #["-f", "makefile.toml", "-q", "build", "CheckFirst"]
  IO.println "Building the second proof and reporting both checks."
  runLake #["build"]

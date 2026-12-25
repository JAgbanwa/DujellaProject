# Verify both Lean proofs of Problem 1.7(d)

For each nonsquare integer $n$, there are only finitely many quadruples of
positive integers $a<b<c<d$ for which all six pairwise products plus $n$
are integer squares. Both proofs are unconditional. They cover negative
$n$ and allow zero as a square witness. The checks below accept only
Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Already in this folder with Git and Elan installed?** Run `bash verify.sh`
in macOS Terminal, or `lean -DwarningAsError=true --run -- Verify.lean`
in Windows PowerShell. Wait for **both** `PASS` lines and the final
`Build completed successfully.`

For a first run, follow the section for your system. You need internet
access and several GB of free disk space. The first run downloads the
pinned Lean toolchain and mathlib dependencies. Each proof can take
several minutes without printing anything.

The two parent directory names on GitHub end in spaces. The commands
below extract this folder into a new directory with an ordinary name.
This also avoids Windows checkout failures. Keep the spaces immediately
before the two slashes in the quoted `HEAD:` path.

## macOS Terminal

### 1. Install the tools once

Run `git --version`. If Git is missing, run `xcode-select --install`,
finish the installation, then reopen Terminal. If `elan --version`
already works, skip the next block. Otherwise install
[Elan](https://github.com/leanprover/elan), Lean's toolchain manager.

```bash
installer="$(mktemp "${TMPDIR:-/tmp}/elan-init.XXXXXX")" &&
curl -fsSL https://elan.lean-lang.org/elan-init.sh -o "$installer" &&
sh "$installer" -y --default-toolchain none &&
export PATH="$HOME/.elan/bin:$PATH" &&
elan --version
```

### 2. Download and verify

Copy this whole block into Terminal. It prints the new project directory.
Save that path for future runs.

```bash
work="$(mktemp -d "$HOME/dujella-lean.XXXXXX")" &&
git clone --no-checkout --depth 1 --branch main https://github.com/JAgbanwa/DujellaProject.git "$work/source" &&
git -C "$work/source" archive --format=tar --output="$work/proofs.tar" 'HEAD:Problem 1.7(d) /Lean formalization /' &&
mkdir "$work/proofs" &&
tar -xf "$work/proofs.tar" -C "$work/proofs" &&
cd "$work/proofs" &&
pwd &&
bash verify.sh
```

## Windows PowerShell

### 1. Install the tools once

Use 64-bit Windows 10 or 11 with `curl.exe` and `tar.exe` available for
mathlib's cache. Open PowerShell and run `git --version` and `elan --version`. Install only
the tools you are missing. If Git is missing, install
[Git for Windows](https://gitforwindows.org/), or run the following command.
Reopen PowerShell after installation.

```powershell
winget install --id Git.Git -e
```

If Elan is missing, this block downloads the official
[64-bit Windows installer](https://github.com/leanprover/elan/releases)
and puts the Lean commands on the current session's path.

```powershell
$ErrorActionPreference = 'Stop'
$setup = Join-Path $env:TEMP ("elan-" + [guid]::NewGuid().ToString("N"))
New-Item -ItemType Directory -Path $setup | Out-Null
$url = 'https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-pc-windows-msvc.zip'
Invoke-WebRequest -UseBasicParsing -Uri $url -OutFile "$setup\elan.zip"
Expand-Archive -LiteralPath "$setup\elan.zip" -DestinationPath $setup
& "$setup\elan-init.exe" -y --default-toolchain none
if ($LASTEXITCODE -ne 0) { throw "Elan installation failed" }
$env:Path = "$HOME\.elan\bin;$env:Path"
elan --version
```

### 2. Download and verify

Copy the whole block into PowerShell. It prints the new project directory.
The last command runs the same Lean driver as the macOS script and works
without changing PowerShell's execution policy.

```powershell
$ErrorActionPreference = 'Stop'
$work = Join-Path $HOME ("dn-" + [guid]::NewGuid().ToString("N").Substring(0,8))
New-Item -ItemType Directory -Path $work | Out-Null
$repo = Join-Path $work 'source'
$zip = Join-Path $work 'proofs.zip'
$project = Join-Path $work 'proofs'
git clone --no-checkout --depth 1 --branch main https://github.com/JAgbanwa/DujellaProject.git $repo
if ($LASTEXITCODE -ne 0) { throw "Git clone failed" }
git -C $repo archive --format=zip "--output=$zip" 'HEAD:Problem 1.7(d) /Lean formalization /'
if ($LASTEXITCODE -ne 0) { throw "Git archive failed" }
Expand-Archive -LiteralPath $zip -DestinationPath $project
Set-Location -LiteralPath $project
Get-Location
lean -DwarningAsError=true --run -- Verify.lean
if ($LASTEXITCODE -ne 0) { throw "Verification failed" }
```

If your machine allows local PowerShell scripts, `.\verify.ps1` is a
shorter equivalent command from the project directory.

## How to recognize success

Lake reports the following markers among the theorem statements and
compiler messages. The order of the two checks can vary.

```text
PASS FirstProof
PASS SecondProof
Build completed successfully.
```

A successful run exits with code 0. Check the last command immediately
with `echo $?` in macOS Terminal or `$LASTEXITCODE` in PowerShell.
The lines beginning with `info:` include Lean's answers to `#check` and
`#print axioms`. An error from either route fails the verification.

## Repeat a check

Open the saved project directory in Terminal or PowerShell. It should
contain both proof files and `lean-toolchain`. The checks below use the
same files you downloaded. Repeat the download step for a new snapshot
of `main`.

| Goal | Command on either system |
| --- | --- |
| Check the selected compiler | `lean --version` |
| Build both targets with the existing cache | `lake build` |
| Check only the first route | `lake build CheckFirst` |
| Check only the second route | `lake build CheckSecond` |
| Recompile both local proofs and checks from scratch | `lean -DwarningAsError=true --run -- Verify.lean --fresh` |
| Reuse prepared dependencies and skip the cache download | `lean -DwarningAsError=true --run -- Verify.lean --skip-cache` |

Both scripts accept the same flags. For example, `bash verify.sh --fresh --skip-cache`
rebuilds the project's own targets while keeping the downloaded mathlib
builds. Lake can print `Replayed` on ordinary repeat runs when a target
has not changed. Use `--fresh` if you want to see a new compilation.

## What is checked

- [FirstProof.lean](FirstProof.lean) and [SecondProof.lean](SecondProof.lean)
  contain overlapping declarations. Each is built in a separate Lean
  environment. Do not concatenate them or import both into one file.
- [CheckFirst.lean](CheckFirst.lean) and [CheckSecond.lean](CheckSecond.lean)
  independently prove the same explicit statement, `Dujella.problem_1_7d`,
  from `Dn.First.finiteness_explicit` and `Dn.Second.finiteness_explicit`.
  You can inspect the six square conditions directly in either check file.
- [ProofAudit.lean](ProofAudit.lean) checks that the designated theorems
  exist in the intended module, follows the dependencies of each final
  result, and rejects unexpected axioms, including `sorryAx`. It also
  inspects all safe, nonpartial declarations in each proof module.
  Warnings in the local Lean builds are errors.
- [Verify.lean](Verify.lean) checks the selected toolchain and configuration,
  requests the cache for the actual mathlib imports, and stages the two
  large builds sequentially to reduce peak memory use. Both shell scripts
  call this driver. It needs no Python, Make, or additional theorem checker.
- [lean-toolchain](lean-toolchain) selects Lean 4.19.0.
  [lake-manifest.json](lake-manifest.json) locks mathlib v4.19.0 at
  [c44e0c8](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b)
  and its transitive dependencies. Keep the lock file and avoid
  `lake update` when reproducing this build.
- [lakefile.toml](lakefile.toml) is Lake's default configuration.
  [makefile.toml](makefile.toml) is an identical alternate configuration
  used via `lake -f makefile.toml build CheckFirst`. The driver checks that
  they agree.
- [formalization.yaml](formalization.yaml) describes the project.
  [comparator.json](comparator.json) uses the standalone
  [Comparator](https://github.com/leanprover/comparator) configuration
  format. The driver validates its module names, target, and axiom list.
  The local checks use Lean 4.19.0 directly. They do not invoke the
  external Comparator program or require a Linux sandbox.

## Troubleshooting

- **Command not found.** Reopen the terminal after installation. Check
  `git --version` and `elan --version`. In the project directory,
  `lean --version` should report 4.19.0. If needed, run
  `elan toolchain install leanprover/lean4:v4.19.0`.
- **Missing mathlib object files.** Run the full verification command
  again with internet access and without `--skip-cache`. Opening a proof
  in an unrelated Lean editor can select a different mathlib version.
- **Windows path errors.** Use the archive block above. If your home
  directory is very long, choose a shorter writable path for `$work`.
  Keep the folder names inside the quoted Git path unchanged.
- **Build stopped for memory.** Close other heavy applications and use
  the driver instead of starting two builds at once. Set
  `export LEAN_NUM_THREADS=2` on macOS or `$env:LEAN_NUM_THREADS='2'`
  on Windows before retrying.
- **Different older files.** This guide checks the two standalone files
  in this folder. The older [DnLean.zip](DnLean.zip) and
  [verification.txt](verification.txt) concern the separate modular project.

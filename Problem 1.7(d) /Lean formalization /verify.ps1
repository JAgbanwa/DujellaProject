# Compatible with Windows PowerShell 5.1 and PowerShell 7.
$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    foreach ($tool in 'git', 'lean', 'lake') {
        if (-not (Get-Command $tool -CommandType Application -ErrorAction SilentlyContinue)) {
            throw "Missing $tool. Follow the setup in README.md, then reopen PowerShell."
        }
    }
    & lean -DwarningAsError=true --run -- Verify.lean @args
    if ($LASTEXITCODE -ne 0) {
        throw "Lean verification failed (exit $LASTEXITCODE)."
    }
} finally {
    Pop-Location
}

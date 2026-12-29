# Compile RamakrishnanDegreeFive against the local Mathlib v4.34.1 workspace.
#
# This machine cannot reach github.com via git, so dependencies and Mathlib
# v4.34.1 live in a local workspace (../mathlib4) with prebuilt oleans from
# cache.mathlib.org.  The script compiles each project module with `lake env
# lean`, writes oleans into Mathlib's build `lib/lean` tree, and finally runs
# `Main.lean` (which imports every module and prints the axiom dependencies of
# the main theorems).
#
# Usage:
#   pwsh -File scripts/verify_lean.ps1 [-MathlibDir <path>]

param(
  [string]$MathlibDir = (Join-Path (Split-Path -Parent (Split-Path -Parent $PSScriptRoot)) "mathlib4")
)

$ErrorActionPreference = "Stop"
$env:ELAN_HOME = Join-Path $env:USERPROFILE ".elan"
$env:PATH = (Join-Path $env:ELAN_HOME "bin") + ";" + $env:PATH

$root = Split-Path -Parent $PSScriptRoot
$pkg = Join-Path $root "RamakrishnanDegreeFive"
if (-not (Test-Path $MathlibDir)) {
  throw "Mathlib workspace not found: $MathlibDir (see README for setup; pass -MathlibDir <path> if elsewhere)"
}
$libdir = Join-Path $MathlibDir ".lake\build\lib\lean\RamakrishnanDegreeFive"
New-Item -ItemType Directory -Path $libdir -Force | Out-Null

$modules = @("Core", "BasicTheorems", "SmallSupport", "VpEval", "GeneratedEval", "Classes", "SignedPrimes", "TargetStatement", "ReductionLogic")

Push-Location $MathlibDir
try {
  foreach ($m in $modules) {
    Write-Host "== compiling $m =="
    & lake env lean -R $root -o (Join-Path $libdir "$m.olean") (Join-Path $pkg "$m.lean")
    if ($LASTEXITCODE -ne 0) { throw "compilation failed for $m (exit $LASTEXITCODE)" }
  }
  Write-Host "== compiling Main.lean and auditing axioms =="
  & lake env lean (Join-Path $pkg "Main.lean")
  if ($LASTEXITCODE -ne 0) { throw "Main.lean failed (exit $LASTEXITCODE)" }
} finally {
  Pop-Location
}

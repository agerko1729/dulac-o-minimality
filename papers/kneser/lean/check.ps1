# Run in transexponential/lean. Use -compile to build into the local Lake directory.
param([Parameter(Mandatory=$true)][string]$file, [switch]$compile, [switch]$old)
$ErrorActionPreference="Stop"
$base = (Resolve-Path "$PSScriptRoot/../..").Path
$localLib = "$PSScriptRoot/.lake/build/lib/lean"
$pkgs = "$base/dulac-o-minimality/.lake/packages"
$bin = "$base/tmp/lean435/lean-4.35.0-windows/bin"
if($old){
    $pkgs = "$base/dulac-o-minimality/.lake/packages"
    $bin = "$base/tmp/lean435/lean-4.35.0-windows/bin"
    $localLib = "$PSScriptRoot/.lake/test435"
}
$paths = @($localLib) + @((Get-ChildItem -Directory $pkgs | ForEach-Object {
    Join-Path $_.FullName ".lake/build/lib/lean"
}))
$env:LEAN_PATH = ($paths -join ';')
$env:LEAN_NUM_THREADS = "2"
$file = $file -replace '\\','/'
if ($file -notlike '*.lean') { $file = ($file -replace '\.','/') + ".lean" }
if($compile){
    if($file -notmatch '^(Short|AbelFormalization|Ordinary)/[A-Za-z0-9_/.]+\.lean$' -or $file.Contains('..')) {
        throw "Expected a relative module path for compilation"
    }
    $dest=Join-Path $localLib ($file -replace '\.lean$', ".olean")
    New-Item -ItemType Directory -Force (Split-Path $dest) | Out-Null
    & "$bin/lean.exe" -o $dest $file
} else {
    & "$bin/lean.exe" $file
}
exit $LASTEXITCODE

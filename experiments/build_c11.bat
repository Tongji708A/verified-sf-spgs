@echo off
setlocal
cd /d "%~dp0"
where clang >nul 2>nul
if %ERRORLEVEL% EQU 0 (
    set "CC=clang"
) else if exist "C:\Program Files\LLVM\bin\clang.exe" (
    set "CC=C:\Program Files\LLVM\bin\clang.exe"
) else (
    echo [ERROR] clang not found in PATH or C:\Program Files\LLVM\bin\clang.exe
    exit /b 1
)
"%CC%" -O3 -std=c11 -Wall -Wextra -Werror sf_spgs_eval.c -o sf_spgs_eval.exe
if %ERRORLEVEL% NEQ 0 exit /b %ERRORLEVEL%
sf_spgs_eval.exe

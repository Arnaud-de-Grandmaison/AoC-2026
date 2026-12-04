<!-- SPDX-License-Identifier: Apache-2.0 -->

# AoC-2026

[![License: Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)
[![CI status](https://github.com/Arnaud-de-Grandmaison/AoC-2026/actions/workflows/test.yml/badge.svg?branch=main)](https://github.com/Arnaud-de-Grandmaison/AoC-2026/actions/workflows/test.yml)

This is my attempt to solve the [Advent of Code 2026](https://adventofcode.com/2026/) puzzles using Lean 4.

## Getting started

Install Elan, the Lean toolchain manager, using the [official installation guide](https://lean-lang.org/install/manual/). Elan uses the version pinned in [`lean-toolchain`](lean-toolchain), which includes Lake, Lean's build tool.

```sh
git clone https://github.com/Arnaud-de-Grandmaison/AoC-2026.git
cd AoC-2026
lake build
lake exe day1
```

Run the commands from the repository root so each executable can find its checked-in input file, such as `Day1-1.txt`. The available targets are `day1` through `day4`. Each executable prints both answers and checks them against the expected values.

Use `-v` or `--verbose` to see the parsed input. Day 2 also supports `-o` or `--optimized`.

```sh
lake exe day4 --verbose
lake exe day2 --optimized
```

## Tests

`lake build` checks the inline `#guard` tests and the Day 2 equivalence proofs. To run every executable against its puzzle input, including Day 2 in optimized mode, run the same script used by CI.

```sh
./test/run-all-executables.sh
```

## Code layout

- `DayNMain.lean` contains the entry point for day `N` and ends with a `Tests` section.
- [`Day2.lean`](Day2.lean) and [`Day2Opt.lean`](Day2Opt.lean) contain Day 2's reference and optimized implementations.
- [`AoC/Basic.lean`](AoC/Basic.lean) contains the shared logging, command-line flag, and answer-checking helpers.

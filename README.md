# Source Code

**Title of the Submitted Paper:** QuEST: Quantum-Enhanced Multiparty Session Types

---

## Software Requirements

Components can be installed via opam.

| Component | Version |
|-----------|---------|
| ocaml | 4.14.1 |
| Coq | 8.20.1 |
| coq-mathcomp-ssreflect | 1.19.0 |
| coq-paco | 4.2.3 |
| coq-quantumlib | 1.8.0 |
| coq-sqir | 1.3.2 |

## Build Instructions for Linux

1. Open a terminal in the project root directory.
2. Run `eval $(opam env)` to use the opam-installed Coq (required on WSL/Linux if the system Coq is older).
3. Run `ulimit -s unlimited` to increase the stack size.
4. Run `chmod +x compile.sh` to make the compile script executable.
5. Run `./compile.sh` to generate `_build/Makefile` (via `coq_makefile`) and compile the full development. A successful compilation indicates that all results hold.

## Repository Structure

- `src/SST/`: Synchronous multiparty session types (`global`, `local`, `tree`, `projection`, `merge`, `subtype`, `balanced`, `ctx_liveness`).
- `src/QUEST/Utils/`: Finite maps, list utilities, and tactic automation.
- `src/QUEST/Definitions/`: Quantum state primitives (`Primitives.v`), operational semantics (`Process.v`), guardedness (`ProcessGuarding.v`), and linear session typechecking (`Typechecking.v`).
- `src/QUEST/Metatheory/`: Subject reduction, progress/type safety, session fidelity, deadlock freedom, quantum register properties, and liveness.
- `src/QUEST/Examples/`: Five protocol case studies (`QuantumTeleportation`, `BitCommitment`, `SecretSharing`, `QuantumGateTeleportation`, `KeyDistribution`), axiomatic `QOWSpec.v`, and arbitrary-input functional correctness proofs in `src/QUEST/Examples/Correctness/`.
- `src/SimulatorExtr/`: SquidASM Python compiler and OCaml extraction (`Compiler.v`).

---

## Attributes

- id: WI-20261226-N1E49-the-readmes-of-the-drones-and
- created: 2026-12-26T10:27:51Z

- status: Open
- status_agent: claude
- status_at: 2026-12-26T10:27:51Z

- acceptance: cargo-test

## Description

THE READMES OF THE DRONES AND GUARDIANS EXAMPLES DESCRIBE AN OLDER STATE, and the drones one gives a wrong origin for the C++ it includes. Documentation only. Found while writing the language site, which links to both; checked at cc57dc977.

examples/webots-modelling/lf1/README.md
1. It names `leader_follower.anthill` and `safety.anthill`. Neither exists; the files are `leader`, `follower_gps`, `follower_transponder`, `safety_common`, `safety_gps`, `safety_transponder`.
2. "Proof track: still partial … waits on arithmetic-aware tactics", and "SMT bridge … Not started". The Z3 proofs are there and pass: 14 claims are discharged, two of them by trust and one resting on two trusted steps.
3. "Dependency chain" marks the Webots bindings, `anthill-cpp-gen` and the project layout "Not started". All three exist, and the Status section above it says so.
4. "Two Mavic 2 Pro drones"; the world has a leader and two followers.
5. The reference is given as an absolute path in a home directory (also in `leader.anthill`, `world.anthill` and `webots/robot_kinds.anthill`).
6. `cpp/mavic_base.{cpp,hpp}` is "copied verbatim from the Cyberbotics reference". No `MavicBase` is in Webots, installed or on GitHub. The constants and the motor formulas are those of the Mavic controllers Webots ships (`mavic2pro.c`, `mavic2pro_patrol.py`; Apache 2.0, copyright Cyberbotics Ltd.), rewritten as a C++ class. The files carry no notice. State the origin, and add the notice before the repository gets a license. The world file's origin needs the same answer.

examples/guardians/README.md
7. `fixtures/agent/rejected/` is "fourteen that must not"; there are 21 files, and all 21 are refused.

ACCEPTANCE. Each point is corrected against the files. For 6, the author of the C++ version is named by whoever knows.

## Changes

### 2026-12-26T19:23:19Z — feedback — claude

Point 6 is done for mavic_base.{cpp,hpp}, with the license commit: the user wrote the C++ class (2026-12-26); the files' headers, NOTICE and the README now name the Webots controllers it is based on. The other points are open, the world file's origin among them.


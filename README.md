# Mandelstam–Tamm from the centered C19 update

This project proves the orthogonalization form of Mandelstam–Tamm for
normalized finite positive-phase modal states of the centered update:

```text
elapsed native time × spectral frequency standard deviation ≥ π/2
```

The frequency of a mode with squared rate K and step h is obtained from the
C19Core characteristic root. Its phase per tick is
`arccos(1 - h² K / 2)` on the principal branch, and its frequency is that
angle divided by h. No continuum-time phase law or Hamiltonian is assumed for
the exact tick dynamics. Orthogonality means zero normalized complex matter
overlap with the initial layer.

Lean proves that two equally weighted modes first reach exactly zero overlap
at tick 128 for an analytically selected stable h in (0, 1/18). The spatial
profiles are the uniform mode and one axis character on a 4×4×4 periodic
lattice, in orthogonal native matter components. The free tangent has squared
rates 361 and 385. Lean differentiates the actual simultaneous C19Core Ψ–χ
update and verifies the next tangent layer in both fields.

A separate witness uses the full nonlinear centered update. The same spatial
profiles at finite amplitude give squared matter rates 362 and 386 and a
reciprocally loaded χ squared rate of 373/361. χ evolves freely. The proof
selects an admissible timestep for this orbit separately. At that step the
matter overlap first vanishes at tick 128 and again attains the bound.

In each witness the two modal phases differ by exactly π on the specified
tick. At a prescribed timestep, orthogonality instead requires an odd
half-turn of relative phase to land on a tick. There is no guarantee it does.
The proved standard deviation uses the branch-selected frequency generator
and the normalized matter-mode weights. Identifying it with the nonlinear
native energy, a laboratory detector, or an operational clock is outside the
formal result.

## Sharp periodic result

The periodic Fourier synthesis covers both transverse matter components for
every finite cubic period. Parseval identifies the modal overlap with the
sum of the two lattice-averaged matter overlaps. The exact centered action
step supplies the free recurrence by differentiation along the uniform
axial χ equilibrium. Its χ derivative vanishes in this sector, and the
inactive matter component stays zero in the exact launch update.

The squared free matter rates range from 361 to 425. Both endpoints occur on
the period-four torus. For any positive step with `425 h² < 4`, and any
normalized positive-frequency periodic transverse packet, zero overlap is
impossible before tick four. A balanced uniform/checkerboard pair reaches
zero at tick four for a step strictly inside that stability interval and
attains Mandelstam–Tamm with its own native-overlap modal variance. This is a
minimum in tick count over permitted step sizes. The earlier 128-tick
witnesses still apply at their separately selected steps.

The project also bounds the projective angle at every native tick and
characterizes the loss of cancellation from two-mode imbalance. At a fixed
step, an equally weighted pair needs an odd half-turn; for a reduced
phase-gap/π ratio with odd numerator, the first hit is its denominator.

## Main declarations

| Declaration | Result |
| --- | --- |
| `C19SpeedLimit.mandelstam_tamm` | Finite-mode orthogonalization inequality |
| `C19SpeedLimit.centered_mandelstam_tamm` | The bound for exact centered characteristic roots and integer ticks |
| `C19SpeedLimit.twoMode_overlap_zero_iff` | Two-mode relative-phase criterion |
| `C19SpeedLimit.free_first_saturating_tick` | Native free tangent and first-tick equality witness |
| `C19SpeedLimit.occupied_first_saturating_tick` | Full coupled native orbit and first-tick equality witness |
| `C19SpeedLimit.packet_native_step`, `packet_native_overlap` | Native periodic tangent and physical-space Parseval readout |
| `C19SpeedLimit.no_native_orthogonality_before_four`, `four_tick_native_witness` | Exact minimum tick count on the stable free branch |
| `C19SpeedLimit.native_packet_angle` | Full Mandelstam–Tamm angle bound on each tick |
| `C19SpeedLimit.fixed_tick_pair_zero_iff`, `reduced_fraction_ticks` | Fixed-step zero-overlap and resonance law |

## Research paper

Greg D. Partin (2026), *The Sharp Four-Tick Mandelstam-Tamm Limit on a Periodic C19 Lattice: A source-linked Lean 4 formalization of frequency variance and native overlap*, version 1.0. [Published DOI](https://doi.org/10.5281/zenodo.25738000) | [Concept DOI](https://doi.org/10.5281/zenodo.25737999) | [PDF](paper/QuantumSpeedLimit-v1.pdf) | [LaTeX](paper/QuantumSpeedLimit-v1.tex) | [Research paper information](paper/README.md).

The sharp periodic formalization was accepted in [LeanPool PR #1736](https://github.com/LeanPool/lean-pool/pull/1736) and the [exact verified owner revision](https://github.com/gpartin/LeanQuantumSpeedLimitDerivation/tree/b1d48f215dc5f649bb2c41dc993bbb6c33948c09) synchronized to main in [PR #1](https://github.com/gpartin/LeanQuantumSpeedLimitDerivation/pull/1). A normalized positive-frequency periodic free transverse tangent packet under h > 0 and 425 h² < 4 cannot have zero native spatial matter overlap at ticks 0–3. A balanced spectral-edge pair first reaches zero at tick four for an analytically selected stable step, attaining its frequency-variance bound. The separate exact finite-amplitude witness evolves both fields and saturates at tick 128 at its own selected step. Four ticks is a minimum over admissible steps in the stated free sector, not an SI time scale, operational measurement, arbitrary nonlinear energy bound, or empirical validation. The manuscript is CC BY-NC-ND 4.0, separate from the MIT Lean source.

## Verify

Lean and Mathlib use the C19Workspace toolchain. C19Core is pinned at
`c4cc12f3c6b4e99cc7c6a2ce7bc9d0134d7729b7`.

```sh
lake exe cache get
python verify.py
```

The verifier builds all owner modules and audits every imported owner declaration
for unsafe code and axioms outside Lean's standard three. [Proof design and provenance](PROOF_DESIGN.md).

The orthogonalization bound is due to Leonid Mandelstam and Igor Tamm.
For its conventional formulation and historical attribution, see Sebastian
Deffner and Steve Campbell, [Quantum speed limits: from Heisenberg’s uncertainty principle to optimal quantum control](https://doi.org/10.1088/1751-8121/aa86c6).

> [Support independent mathematical research](https://emergentphysicslab.com/sponsor)

### Independent projective metric endpoint

`LeanQuantumSpeedLimitDerivation.FubiniStudyBridge` connects the native centered
phase generator to Tau Ceti's independently defined `fubiniStudyHermitian`, pinned at
`8da081f38942c3b2b4930ac863f772106d6ef9d8`. With that library's normalization,
π times the real metric value equals the native phase-frequency variance. The existing
native packet angle bound is consequently expressed in the external metric; the period-four
balanced extremal packet remains the exact equality witness. This is a projective metric
comparison for the admitted finite periodic free-wave preparation and stable tick band, not
an identification with another tight-binding model or an arbitrary nonlinear speed limit.

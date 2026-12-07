# Verified Arbitrum Bisection Dispute & Optimistic Rollup Safety in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-arbitrum/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-arbitrum/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Arbitrum: Scalable, Private Smart Contracts* by Harry Kalodner, Steven Goldfeder, Xiaoqi Chen, S. Matthew Weinberg, and Edward W. Felten (27th USENIX Security Symposium 2018, pp. 1353–1370), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Arbitrum** (22 machine-checked declarations across 4 modules, kernel trust level 0):

- **Logarithmic Trace Bisection (`BisectionProtocolLogSteps.lean`)**: Proves that for any two execution traces agreeing at `lo` (`a lo = b lo`) and disagreeing at `hi` (`a hi ≠ b hi`), midpoint branching `mid = (lo + hi) / 2` preserves endpoint disagreement while reducing `hi - lo = 2^k` to `1` in exactly `k` steps!
- **Deterministic One-Step Referee (`OneStepProofDeterminism.lean`)**: Proves that once bisection reaches `hi = lo + 1` with `a lo = b lo` and `a hi ≠ b hi`, deterministic VM transition `step(a lo)` uniquely refutes at least one disputant!
- **`1`-of-`m` AnyTrust Safety (`AnyTrustHonestValidator.lean`)**: Proves that a single honest challenger among `m` validators blocks invalid assertions, tolerating `m - 1` corrupt validators vs. `f < m / 3` in BFT.
- **Censorship Window & Verifier-Dilemma Guards (`ArbitrumSoundnessExtractor.lean`)**: Exhibits (a) unchallenged false finalization if censorship duration `D_censor ≥ T_challenge` and (b) negative rational-challenger payoff if `slashReward < challengeGas`, proving soundness under `D_censor < T_challenge ∧ slashReward > challengeGas`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Interactive midpoint bisection preserving boundary disagreement `a_lo = b_lo ∧ a_hi ≠ b_hi` and halving trace interval `2^k → 1` in `k` steps | `bisectStep_preserves_disagree`, `bisectStep_strictly_shrinks`, `bisectStep_halves_pow2`, `log_rounds_beats_linear_replay`, `concrete_million_step_bisection` | [`BisectionProtocolLogSteps.lean`](VerifiedArbitrum/BisectionProtocolLogSteps.lean) |
| Deterministic single-step VM transition `step(s)` ensuring at most one of two distinct post-states `s_A ≠ s_B` passes on-chain verification | `at_most_one_disputant_valid`, `honest_trace_passes_one_step`, `honest_refutes_cheater_at_unit_disagreement`, `trace_induction_uniqueness`, `false_final_state_implies_unit_disagreement_or_start` | [`OneStepProofDeterminism.lean`](VerifiedArbitrum/OneStepProofDeterminism.lean) |
| Arbitrum's `1-of-m` AnyTrust safety guarantee versus `2f+1`-of-`3f+1` BFT quorums and staked bond slashing conservation | `anytrust_at_least_one_honest`, `anytrust_tolerates_more_corrupt_than_bft`, `bond_slash_conservation`, `honest_validator_never_slashed`, `unanimous_fast_path_requires_all_m` | [`AnyTrustHonestValidator.lean`](VerifiedArbitrum/AnyTrustHonestValidator.lean) |
| Short-challenge-window censorship theft (`D_censor ≥ T_challenge`) and verifier-dilemma negative-payoff counterexamples, plus economic deterrence | `censorship_exceeding_challenge_window_breaks_safety`, `bounded_censorship_guarantees_timely_challenge`, `under_rewarded_verifier_dilemma_negative_payoff`, `midpoint_stall_if_bisecting_length_one`, `censorship_regimes_partition`, `rewarded_challenger_nonnegative`, `bisectMid_stalls_at_five_six` | [`ArbitrumSoundnessExtractor.lean`](VerifiedArbitrum/ArbitrumSoundnessExtractor.lean) |

Total machine-checked declarations audited: **22** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **False Assertion Finalization Under L1 Censorship Exceeding `T_challenge` ([`ArbitrumSoundnessExtractor.lean`](VerifiedArbitrum/ArbitrumSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: `1-of-m` AnyTrust safety assumes the honest validator's challenge transaction lands on L1 before timeout `T_challenge`; if L1 block producers censor challenges for `D_censor ≥ T_challenge`, an invalid state root finalizes unchallenged!
   - **Our Solution**: We construct an explicit censorship-timeout breach witness and prove timely challenge inclusion whenever `t_assert + D_censor < t_assert + T_challenge`.
2. **Off-by-One Infinite Loop If Midpoint Bisection Runs on `hi - lo = 1` ([`BisectionProtocolLogSteps.lean`](VerifiedArbitrum/BisectionProtocolLogSteps.lean))**:
   - **Open Problem During Verification**: Integer floor midpoint `(lo + (lo + 1)) / 2 = lo` stalls at `[lo, lo + 1]` if bisection does not terminate at length `1`.
   - **Our Solution**: We prove strict interval shrinkage `hi' - lo' < hi - lo` specifically under `hi - lo ≥ 2` and hand off `hi - lo = 1` directly to `OneStepProofDeterminism`!

## Scope

This repository mechanizes logarithmic bisection convergence, single-step deterministic refereeing, `1-of-m` AnyTrust safety, and censorship/incentive bounds of Arbitrum.

## Axiom Audit

[`VerifiedArbitrum/Audit/Axioms.lean`](VerifiedArbitrum/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedArbitrum/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_arbitrum,
  author       = {Xu, Hao},
  title        = {{Verified Arbitrum}: A {Lean~4} Formalization of Logarithmic Trace Bisection, Single-Step VM Determinism, $1$-of-$m$ AnyTrust Safety, and Censorship Challenge Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-arbitrum}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Arbitrum: Scalable, Private Smart Contracts* by Harry Kalodner, Steven Goldfeder, Xiaoqi Chen, S. Matthew Weinberg, and Edward W. Felten (27th USENIX Security Symposium 2018, pp. 1353–1370). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

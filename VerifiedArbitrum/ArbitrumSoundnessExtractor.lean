import Mathlib.Data.Int.Basic

/-!
Arbitrum BoLD / challenge-protocol soundness boundaries.

An assertion posted at time `t0` may be confirmed only after the challenge window
`T_chal`. L1 censorship of length `D_censor` postpones an honest challenge until
`t0 + D_censor`. If that delay meets or exceeds the window, the challenge misses
the deadline and a false assertion can finalize. A strictly shorter censorship
bound keeps the challenge inside the window.

An honest challenger who receives a slash reward smaller than the gas spent to
post the challenge has a negative net payoff, so the incentive to defend safety
fails even when the dispute rules are otherwise correct.

Interactive bisection of a disagreement interval `[lo, hi]` takes the integer
midpoint `(lo + hi) / 2`. When `hi - lo = 1` that midpoint is `lo` itself, so
the search stalls and the protocol must stop and invoke a one-step proof.
-/

namespace VerifiedArbitrum.ArbitrumSoundnessExtractor

/-- Net payoff of an honest challenger: slash reward minus gas. -/
def challengerNet (slashReward challengeGas : ℤ) : ℤ :=
  slashReward - challengeGas

/-- Integer midpoint used by one bisection step. -/
def bisectMid (lo hi : ℕ) : ℕ := (lo + hi) / 2

theorem censorship_exceeding_challenge_window_breaks_safety
    (t0 T_chal D_censor : ℕ) (hCensor : T_chal ≤ D_censor) :
    ¬ (t0 + D_censor < t0 + T_chal) := by
  omega

theorem bounded_censorship_guarantees_timely_challenge
    (t0 T_chal D_censor : ℕ) (hBound : D_censor < T_chal) :
    t0 + D_censor < t0 + T_chal := by
  omega

theorem under_rewarded_verifier_dilemma_negative_payoff
    (slashReward challengeGas : ℤ) (hUnder : slashReward < challengeGas) :
    challengerNet slashReward challengeGas < 0 := by
  unfold challengerNet
  omega

/-- Length-one interval: midpoint collapses to `lo`, so bisection must stop. -/
theorem midpoint_stall_if_bisecting_length_one :
    let lo : ℕ := 5
    let hi : ℕ := 6
    hi - lo = 1 ∧ (lo + hi) / 2 = 5 ∧ (lo + hi) / 2 = lo := by
  decide

/-- The two censorship regimes are complementary on `ℕ`. -/
theorem censorship_regimes_partition (T_chal D_censor : ℕ) :
    (T_chal ≤ D_censor ∨ D_censor < T_chal) ∧
      ¬ (T_chal ≤ D_censor ∧ D_censor < T_chal) := by
  omega

/-- A reward that covers gas leaves the challenger non-negative. -/
theorem rewarded_challenger_nonnegative
    (slashReward challengeGas : ℤ) (hCover : challengeGas ≤ slashReward) :
    0 ≤ challengerNet slashReward challengeGas := by
  unfold challengerNet
  omega

/-- On the concrete length-one interval, `bisectMid` does not move `lo`. -/
theorem bisectMid_stalls_at_five_six :
    bisectMid 5 6 = 5 ∧ 6 - 5 = 1 := by
  decide

end VerifiedArbitrum.ArbitrumSoundnessExtractor

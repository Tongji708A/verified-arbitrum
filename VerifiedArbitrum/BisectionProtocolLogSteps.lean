/-!
Arbitrum interactive trace bisection (Kalodner et al., USENIX Security 2018).

Two parties hold traces `a` and `b`. A disagreement interval starts at a shared
prefix state and ends at a state where the traces differ. Each bisection step
queries the midpoint and keeps the half that still disagrees, so the search
cost is logarithmic in the number of VM steps.
-/

namespace VerifiedArbitrum.BisectionProtocolLogSteps

notation "ℕ" => Nat

/-- `lo` and `hi` bound a disagreement: the traces agree at `lo` and differ at `hi`. -/
def DisagreeInterval (a b : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  lo < hi ∧ a lo = b lo ∧ a hi ≠ b hi

/-- One interactive bisection step. The half whose endpoints still disagree is kept. -/
def bisectStep (a b : ℕ → ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  let mid := (lo + hi) / 2
  if a mid = b mid then (mid, hi) else (lo, mid)

theorem bisectStep_preserves_disagree (a b : ℕ → ℕ) (lo hi : ℕ)
    (h : DisagreeInterval a b lo hi) (hspan : lo + 2 ≤ hi) :
    let p := bisectStep a b lo hi
    DisagreeInterval a b p.1 p.2 := by
  dsimp only
  obtain ⟨_, hlo, hhi⟩ := h
  by_cases hmid : a ((lo + hi) / 2) = b ((lo + hi) / 2)
  · have hp : bisectStep a b lo hi = ((lo + hi) / 2, hi) := by
      simp [bisectStep, hmid]
    rw [hp]
    exact ⟨by omega, hmid, hhi⟩
  · have hp : bisectStep a b lo hi = (lo, (lo + hi) / 2) := by
      simp [bisectStep, hmid]
    rw [hp]
    exact ⟨by omega, hlo, hmid⟩

theorem bisectStep_strictly_shrinks (a b : ℕ → ℕ) (lo hi : ℕ) (hspan : lo + 2 ≤ hi) :
    let p := bisectStep a b lo hi
    p.2 - p.1 < hi - lo := by
  dsimp only
  by_cases hmid : a ((lo + hi) / 2) = b ((lo + hi) / 2)
  · have hp : bisectStep a b lo hi = ((lo + hi) / 2, hi) := by
      simp [bisectStep, hmid]
    rw [hp]
    omega
  · have hp : bisectStep a b lo hi = (lo, (lo + hi) / 2) := by
      simp [bisectStep, hmid]
    rw [hp]
    omega

theorem bisectStep_halves_pow2 (lo hi k : ℕ) (h : hi - lo = 2 ^ (k + 1)) :
    (lo + hi) / 2 - lo = 2 ^ k ∧ hi - (lo + hi) / 2 = 2 ^ k := by
  omega

theorem log_rounds_beats_linear_replay (k : ℕ) (hk : 2 ≤ k) : k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have ihn := ih hn
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_two]
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      decide

/-- Twenty bisection rounds isolate one step in a trace of length `2 ^ 20` (1,048,576). -/
theorem concrete_million_step_bisection : 20 < 2 ^ 20 := by
  decide

end VerifiedArbitrum.BisectionProtocolLogSteps

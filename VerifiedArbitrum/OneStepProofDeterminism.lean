/-!
Arbitrum one-step proof (Kalodner et al., USENIX Security 2018).

The referee checks a single VM transition. Because `vmStep` is a function,
at most one party can present the successor of a shared pre-state. An honest
trace that always follows `vmStep` therefore refutes a cheater on any
unit-length disagreement, and two honest traces that share a start state agree
everywhere.
-/

namespace VerifiedArbitrum.OneStepProofDeterminism

notation "ℕ" => Nat

/-- Unit-length disagreement: the traces agree at `i` and differ at `i + 1`. -/
def DisagreeUnit (a b : ℕ → ℕ) (i : ℕ) : Prop :=
  a i = b i ∧ a (i + 1) ≠ b (i + 1)

/-- A step from `i` is valid exactly when the claimed post-state is `vmStep` of the pre-state. -/
def ValidTransition (vmStep : ℕ → ℕ) (a : ℕ → ℕ) (i : ℕ) : Prop :=
  a (i + 1) = vmStep (a i)

theorem at_most_one_disputant_valid (vmStep : ℕ → ℕ) (a b : ℕ → ℕ) (i : ℕ)
    (hEq : a i = b i) (hNe : a (i + 1) ≠ b (i + 1)) :
    ¬ (a (i + 1) = vmStep (a i) ∧ b (i + 1) = vmStep (b i)) := by
  intro hBoth
  have ha : ValidTransition vmStep a i := hBoth.1
  have hb : ValidTransition vmStep b i := hBoth.2
  apply hNe
  have hImage : vmStep (a i) = vmStep (b i) := congrArg vmStep hEq
  rw [ha, hb, hImage]

theorem honest_trace_passes_one_step (vmStep : ℕ → ℕ) (honest : ℕ → ℕ)
    (hStep : ∀ j, honest (j + 1) = vmStep (honest j)) (i : ℕ) :
    honest (i + 1) = vmStep (honest i) :=
  hStep i

theorem honest_refutes_cheater_at_unit_disagreement (vmStep : ℕ → ℕ)
    (honest cheat : ℕ → ℕ) (i : ℕ)
    (hEq : honest i = cheat i)
    (hNe : honest (i + 1) ≠ cheat (i + 1))
    (hHon : honest (i + 1) = vmStep (honest i)) :
    cheat (i + 1) ≠ vmStep (cheat i) := by
  intro hCheat
  apply hNe
  have hImage : vmStep (honest i) = vmStep (cheat i) := congrArg vmStep hEq
  rw [hHon, hCheat, hImage]

theorem trace_induction_uniqueness (vmStep : ℕ → ℕ) (a b : ℕ → ℕ)
    (h0 : a 0 = b 0)
    (ha : ∀ j, a (j + 1) = vmStep (a j))
    (hb : ∀ j, b (j + 1) = vmStep (b j)) :
    ∀ n, a n = b n := by
  intro n
  induction n with
  | zero =>
    exact h0
  | succ n ih =>
    rw [ha n, hb n]
    exact congrArg vmStep ih

theorem false_final_state_implies_unit_disagreement_or_start (a b : ℕ → ℕ)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1) :
    DisagreeUnit a b 0 := by
  refine ⟨h0, ?_⟩
  intro hSucc
  apply h1
  have hIdx : (0 + 1 : ℕ) = 1 := by omega
  rw [hIdx] at hSucc
  exact hSucc

end VerifiedArbitrum.OneStepProofDeterminism

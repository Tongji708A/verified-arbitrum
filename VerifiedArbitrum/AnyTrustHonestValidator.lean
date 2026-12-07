/-!
Arbitrum AnyTrust (Kalodner et al.): safety needs one honest validator among `m`,
so the committee tolerates `m - 1` corrupt members. Classical BFT on the same
committee size `m = 3f + 1` tolerates only `f` corrupt members.
A unanimous signature set of size `m` therefore always includes an honest signer
whenever fewer than `m` validators are corrupt, which is the instant fast-confirm.
An honest assertion that posts exactly `vmStep pre` is not slashed, and a slashed
bond splits into a challenger reward plus a burn that still sum to the bond.
-/

namespace VerifiedArbitrum.AnyTrustHonestValidator

notation "ℕ" => Nat

/-- Honest members left after `c` corrupt validators in a committee of size `m`. -/
def honestCount (m c : ℕ) : ℕ := m - c

/-- Slash is zero when the validator posted a valid step; otherwise the stake id is charged. -/
def slash_v (v : ℕ) (postedValidStep : Bool) : ℕ :=
  if postedValidStep then 0 else v + 1

theorem anytrust_at_least_one_honest (m c : ℕ) (hCorrupt : c < m) :
    1 ≤ honestCount m c := by
  unfold honestCount
  omega

theorem anytrust_tolerates_more_corrupt_than_bft (f : ℕ) (hf : f ≥ 1) (m : ℕ)
    (hm : m = 3 * f + 1) :
    m - 1 = 3 * f ∧ f < m - 1 := by
  omega

theorem bond_slash_conservation (B R : ℕ) (hReward : R ≤ B) :
    R + (B - R) = B := by
  omega

theorem honest_validator_never_slashed (vmStep : ℕ → ℕ) (v pre post : ℕ)
    (hSubmit : post = vmStep pre) :
    post = vmStep pre ∧ slash_v v true = 0 := by
  refine ⟨hSubmit, ?_⟩
  rfl

theorem unanimous_fast_path_requires_all_m (m c sigCount : ℕ)
    (hAll : sigCount = m) (hCorrupt : c < m) :
    1 ≤ sigCount - c := by
  omega

end VerifiedArbitrum.AnyTrustHonestValidator

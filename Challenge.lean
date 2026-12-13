module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Abdollahi's Theorem (2007): Class-2 finite $p$-groups have non-inner automorphisms of order $p$

The statement is copied verbatim from `FormalConjectures/Wikipedia/NonInnerAutomorphism.lean`
in `google-deepmind/formal-conjectures` (commit `eef6dee9d889a551dba1d506a43599ff56dd5291`),
where it is tagged `research solved`.

*Reference:* A. Abdollahi, *Finite $p$-groups of class $2$ have noninner automorphisms of order $p$*,
J. Algebra **312** (2007), 876–879. [arXiv:math/0608581](https://arxiv.org/abs/math/0608581)
-/

@[expose] public section

namespace NonInnerAutomorphism

/-- **Abdollahi's Class-$2$ Theorem** (2007): Every non-abelian finite $p$-group $G$ of nilpotency
class $2$ ($[G, G] \le Z(G)$) admits a non-inner automorphism of exact order $p$. -/
theorem abdollahi_class_two_non_inner_order_p
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  sorry

end NonInnerAutomorphism

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

/-!
# Proof of Abdollahi's Theorem (2007)

Every finite non-abelian $p$-group $G$ of nilpotency class $2$ ($[G, G] \le Z(G)$) admits a
non-inner automorphism of exact order $p$.

This proof is completely self-contained and combines:
1. Central automorphisms of order $p$ via $\operatorname{Hom}(G/\Phi, \Omega_1(Z(G)))$ to reduce
   to the case where $Z(G)$ is cyclic (and hence $[G, G]$ is cyclic).
2. Central product decomposition $G = H \cdot C_G(H)$ where $H = \langle a, b \rangle$ with
   $[G, G] = \langle [a, b] \rangle$.
3. Explicit order-$p$ automorphisms on $H$ via the unique normal form $a^s b^t x$ ($x \in Z(H)$),
   covering odd $p$, $p = 2$ with $|H'| \ge 4$, and $p = 2$ with $|H'| = 2$ (including inductive
   gluing of $z \mapsto z^{-1}$ when $H \cong M_{2^{m+2}}$).
-/

@[expose] public section

namespace NonInnerAutomorphism

open scoped commutatorElement

section Helpers

/-- For a prime `p` and any non-inner automorphism `φ`, `φ ^ p = 1` implies `orderOf φ = p`. -/
private lemma orderOf_eq_prime_of_nonInner {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {φ : MulAut G} (hφ : φ ∉ (MulAut.conj (G := G)).range) (hpow : φ ^ p = 1) :
    orderOf φ = p := by
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp'
  · exact False.elim (hφ ⟨1, by rw [orderOf_eq_one_iff.mp h1, map_one]⟩)
  · exact hp'

/-! ### Section 1: Class-2 commutator identities -/

private lemma comm_mem_center {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁆ ∈ Subgroup.center G :=
  hclass2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

private lemma comm_commute_left {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b x : G) :
    x * ⁅a, b⁆ = ⁅a, b⁆ * x :=
  (Subgroup.mem_center_iff.mp (comm_mem_center hclass2 a b) x)

private lemma mul_comm_swap {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (x y : G) :
    y * x = x * y * ⁅y, x⁆ := by
  have h1 : ⁅y, x⁆ * (x * y) = y * x := by
    rw [commutatorElement_def]; group
  rw [← comm_commute_left hclass2 y x (x * y)] at h1
  exact h1.symm

private lemma comm_mul_left {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hbc : b * c = c * b * ⁅b, c⁆ := by
    have := mul_comm_swap hclass2 c b; exact this
  have hcomm := comm_commute_left hclass2 b c
  have hcomm2 := comm_commute_left hclass2 a c
  calc ⁅a * b, c⁆ = a * (b * c) * b⁻¹ * a⁻¹ * c⁻¹ := by
        rw [commutatorElement_def]; group
    _ = a * (c * b * ⁅b, c⁆) * b⁻¹ * a⁻¹ * c⁻¹ := by rw [hbc]
    _ = a * c * b * (⁅b, c⁆ * b⁻¹) * a⁻¹ * c⁻¹ := by group
    _ = a * c * b * (b⁻¹ * ⁅b, c⁆) * a⁻¹ * c⁻¹ := by rw [← hcomm b⁻¹]
    _ = a * c * (⁅b, c⁆ * a⁻¹) * c⁻¹ := by group
    _ = a * c * (a⁻¹ * ⁅b, c⁆) * c⁻¹ := by rw [← hcomm a⁻¹]
    _ = a * c * a⁻¹ * (⁅b, c⁆ * c⁻¹) := by group
    _ = a * c * a⁻¹ * (c⁻¹ * ⁅b, c⁆) := by rw [← hcomm c⁻¹]
    _ = (a * c * a⁻¹ * c⁻¹) * ⁅b, c⁆ := by group
    _ = ⁅a, c⁆ * ⁅b, c⁆ := by rw [← commutatorElement_def]

private lemma comm_inv_swap {G : Type*} [Group G] (a b : G) :
    ⁅a, b⁆⁻¹ = ⁅b, a⁆ := by
  rw [commutatorElement_def, commutatorElement_def]; group

private lemma comm_mul_right {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have h1 : ⁅b * c, a⁆ = ⁅b, a⁆ * ⁅c, a⁆ := comm_mul_left hclass2 b c a
  have h2 := congrArg Inv.inv h1
  simp only [comm_inv_swap, mul_inv_rev] at h2
  rw [h2, comm_commute_left hclass2 a b ⁅a, c⁆]

private lemma comm_pow_left {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ, comm_mul_left hclass2, ih, pow_succ]

private lemma comm_pow_right {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) (n : ℕ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp [commutatorElement_def]
  | succ n ih =>
    rw [pow_succ, comm_mul_right hclass2, ih, pow_succ]

private lemma comm_inv_left {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a⁻¹, b⁆ = ⁅a, b⁆⁻¹ := by
  have h : ⁅a⁻¹ * a, b⁆ = 1 := by simp [commutatorElement_def]
  rw [comm_mul_left hclass2] at h
  exact eq_inv_of_mul_eq_one_left h

private lemma comm_inv_right {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) :
    ⁅a, b⁻¹⁆ = ⁅a, b⁆⁻¹ := by
  have h : ⁅a, b⁻¹ * b⁆ = 1 := by simp [commutatorElement_def]
  rw [comm_mul_right hclass2] at h
  exact eq_inv_of_mul_eq_one_left h

private lemma comm_zpow_left {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a ^ k, b⁆ = ⁅a, b⁆ ^ k := by
  cases k with
  | ofNat n => simpa using comm_pow_left hclass2 a b n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [comm_inv_left hclass2, comm_pow_left hclass2]

private lemma comm_zpow_right {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G) (k : ℤ) :
    ⁅a, b ^ k⁆ = ⁅a, b⁆ ^ k := by
  cases k with
  | ofNat n => simpa using comm_pow_right hclass2 a b n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [comm_inv_right hclass2, comm_pow_right hclass2]

private lemma mul_pow_class2 {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have hswap : y ^ n * x = x * y ^ n * ⁅y, x⁆ ^ n := by
      rw [mul_comm_swap hclass2 x (y ^ n), comm_pow_left hclass2]
    have hcomm : ∀ (m : ℕ) (w : G), w * ⁅y, x⁆ ^ m = ⁅y, x⁆ ^ m * w := fun m w => by
      exact Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (comm_mem_center hclass2 y x) m) w
    have htri : n * (n - 1) / 2 + n = (n + 1) * n / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hmul : (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) := by ring
        rw [← Nat.add_mul_div_left ((m + 1) * m) (m + 1) (by decide : 0 < 2), hmul]
    calc x ^ n * y ^ n * ⁅y, x⁆ ^ (n * (n - 1) / 2) * (x * y)
        = x ^ n * y ^ n * (⁅y, x⁆ ^ (n * (n - 1) / 2) * (x * y)) := by group
      _ = x ^ n * y ^ n * ((x * y) * ⁅y, x⁆ ^ (n * (n - 1) / 2)) := by rw [← hcomm]
      _ = x ^ n * (y ^ n * x) * y * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by group
      _ = x ^ n * (x * y ^ n * ⁅y, x⁆ ^ n) * y * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by rw [hswap]
      _ = x ^ n * x * y ^ n * (⁅y, x⁆ ^ n * y) * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by group
      _ = x ^ n * x * y ^ n * (y * ⁅y, x⁆ ^ n) * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by rw [← hcomm]
      _ = (x ^ n * x) * (y ^ n * y) * (⁅y, x⁆ ^ (n * (n - 1) / 2) * ⁅y, x⁆ ^ n) := by
            rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc, hcomm n (⁅y, x⁆ ^ (n * (n - 1) / 2))]; group
      _ = x ^ (n + 1) * y ^ (n + 1) * ⁅y, x⁆ ^ ((n + 1) * n / 2) := by
            rw [← pow_succ, ← pow_succ, ← pow_add, htri]

private lemma mul_zpow_swap {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (x y : G) (s t : ℤ) :
    y ^ t * x ^ s = x ^ s * y ^ t * ⁅y, x⁆ ^ (t * s) := by
  rw [mul_comm_swap hclass2 (x ^ s) (y ^ t), comm_zpow_left hclass2, comm_zpow_right hclass2,
    ← zpow_mul, mul_comm s t]

private lemma mul_pow_swap {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (x y : G) (s t : ℕ) :
    y ^ t * x ^ s = x ^ s * y ^ t * ⁅y, x⁆ ^ (t * s) := by
  rw [mul_comm_swap hclass2 (x ^ s) (y ^ t), comm_pow_left hclass2, comm_pow_right hclass2,
    ← pow_mul, mul_comm s t]

/-! ### Section 2: Finite p-group & elementary abelian utilities -/

/-- The `p`-th power map on a commutative group. -/
private def powHom (A : Type*) [CommGroup A] (p : ℕ) : A →* A where
  toFun a := a ^ p
  map_one' := one_pow p
  map_mul' a b := mul_pow a b p

/-- In a finite commutative group `A`, `|Ω₁(A)| = |A / A^p|`. -/
private lemma card_ker_powHom_eq_card_quot_range (A : Type*) [CommGroup A] [Finite A] (p : ℕ) :
    Nat.card (powHom A p).ker = Nat.card (A ⧸ (powHom A p).range) := by
  have h1 : Nat.card (A ⧸ (powHom A p).ker) = Nat.card (powHom A p).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (powHom A p)).toEquiv
  have h2 : Nat.card (powHom A p).ker * Nat.card (A ⧸ (powHom A p).ker) = Nat.card A := by
    rw [mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (powHom A p).ker |>.symm
  have h3 : Nat.card (powHom A p).range * Nat.card (A ⧸ (powHom A p).range) = Nat.card A := by
    rw [mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup (powHom A p).range |>.symm
  rw [h1] at h2
  have hpos : 0 < Nat.card (powHom A p).range := Nat.card_pos
  nlinarith

/-- `Φ(G)` surrogate: `[G, G] ⊔ ⟨g^p | g ∈ G⟩`. -/
private def frattiniLike (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  commutator G ⊔ Subgroup.closure {x : G | ∃ g : G, g ^ p = x}

private lemma frattiniLike_normal (G : Type*) [Group G] (p : ℕ) :
    (frattiniLike G p).Normal := by
  constructor
  intro x hx g
  have hc : ⁅g, x⁆ ∈ frattiniLike G p :=
    (le_sup_left : commutator G ≤ frattiniLike G p)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x))
  have heq : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
  rw [heq]
  exact Subgroup.mul_mem _ hc hx

/-- Burnside basis lemma for finite abelian `p`-groups: if `A / A^p` is cyclic, then `A` is cyclic. -/
private lemma isCyclic_of_quot_pow_cyclic {A : Type*} [CommGroup A] [Finite A] {p : ℕ}
    (hp : p.Prime) (hA : IsPGroup p A) (hcyc : IsCyclic (A ⧸ (powHom A p).range)) :
    IsCyclic A := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hcyc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (powHom A p).range q
  have htop : Subgroup.zpowers a = ⊤ := by
    by_contra hne
    let S := Subgroup.zpowers a
    have hQp : IsPGroup p (A ⧸ S) := hA.to_quotient S
    have hsurj : Function.Surjective (powHom (A ⧸ S) p) := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S y
      obtain ⟨k, hk⟩ := hq (QuotientGroup.mk' (powHom A p).range x)
      have hdiv : x * (a ^ k)⁻¹ ∈ (powHom A p).range := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' (powHom A p).range (x * (a ^ k)⁻¹) = 1
        rw [map_mul, map_inv, map_zpow, ← hk, mul_inv_cancel]
      obtain ⟨b, hb⟩ := hdiv
      refine ⟨QuotientGroup.mk' S b, ?_⟩
      change (QuotientGroup.mk' S b) ^ p = QuotientGroup.mk' S x
      rw [← map_pow]
      change QuotientGroup.mk' S (powHom A p b) = QuotientGroup.mk' S x
      rw [hb, map_mul, map_inv, map_zpow]
      have ha1 : QuotientGroup.mk' S a = 1 := (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_zpowers a)
      rw [ha1, one_zpow, inv_one, mul_one]
    have hinj : Function.Injective (powHom (A ⧸ S) p) := Finite.injective_iff_surjective.mpr hsurj
    have hcard_gt : 1 < Nat.card (A ⧸ S) := by
      have hpos : 0 < Nat.card (A ⧸ S) := Nat.card_pos
      by_contra hle
      have h1 : Nat.card (A ⧸ S) = 1 := by omega
      haveI : Subsingleton (A ⧸ S) := (Nat.card_eq_one_iff_unique.mp h1).1
      apply hne
      ext x
      simp only [Subgroup.mem_top, iff_true]
      exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim (QuotientGroup.mk' S x) 1)
    obtain ⟨k, hk⟩ := hQp.exists_card_eq
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this; simp at hk; omega
    have hdvd : p ∣ Nat.card (A ⧸ S) := by
      rw [hk]; exact dvd_pow_self p (by omega)
    haveI : Fintype (A ⧸ S) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p hdvd
    have hyp : powHom (A ⧸ S) p y = 1 := by
      change y ^ p = 1; rw [← hy]; exact pow_orderOf_eq_one y
    have hy1 : y = 1 := hinj (hyp.trans (map_one _).symm)
    rw [hy1, orderOf_one] at hy
    exact hp.ne_one hy.symm
  refine ⟨⟨a, fun x => ?_⟩⟩
  have hx : x ∈ Subgroup.zpowers a := htop ▸ Subgroup.mem_top x
  exact Subgroup.mem_zpowers_iff.mp hx

/-- Module structure of `ZMod p` on `Additive V` when `V` is a `CommGroup` of exponent dividing `p`. -/
private def zmodModuleOfExpPrime {V : Type*} [CommGroup V] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ v : V, v ^ p = 1) : Module (ZMod p) (Additive V) :=
  haveI : Fact p.Prime := ⟨hp⟩
  { smul := fun c v => c.val • v
    one_smul := fun v => by
      change (1 : ZMod p).val • v = v
      rw [ZMod.val_one p, one_nsmul]
    mul_smul := fun a b v => by
      change (a * b).val • v = a.val • (b.val • v)
      rw [← mul_nsmul', ZMod.val_mul]
      have hmod : ∀ n : ℕ, (n % p) • v = n • v := fun n => by
        conv_rhs => rw [← Nat.div_add_mod n p, add_nsmul, mul_nsmul']
        have hpv : p • v = 0 := by
          change Additive.ofMul (Additive.toMul v ^ p) = 0
          rw [hexp]; rfl
        rw [smul_comm, hpv, smul_zero, zero_add]
      exact hmod (a.val * b.val)
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a x y => nsmul_add x y a.val
    add_smul := fun a b v => by
      change (a + b).val • v = a.val • v + b.val • v
      rw [← add_nsmul, ZMod.val_add]
      have hmod : ∀ n : ℕ, (n % p) • v = n • v := fun n => by
        conv_rhs => rw [← Nat.div_add_mod n p, add_nsmul, mul_nsmul']
        have hpv : p • v = 0 := by
          change Additive.ofMul (Additive.toMul v ^ p) = 0
          rw [hexp]; rfl
        rw [smul_comm, hpv, smul_zero, zero_add]
      exact hmod (a.val + b.val)
    zero_smul := fun v => by change (0 : ZMod p).val • v = 0; simp }

/-- Number of group homomorphisms between finite elementary abelian `p`-groups. -/
private lemma card_monoidHom_elemAbelian {V W : Type*} [CommGroup V] [Finite V]
    [CommGroup W] [Finite W] {p : ℕ} (hp : p.Prime)
    (hV : ∀ v : V, v ^ p = 1) (hW : ∀ w : W, w ^ p = 1) :
    ∃ d : ℕ, Nat.card V = p ^ d ∧ Nat.card (V →* W) = (Nat.card W) ^ d := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExpPrime hp hV
  letI : Module (ZMod p) (Additive W) := zmodModuleOfExpPrime hp hW
  haveI : Fintype (Additive V) := Fintype.ofFinite (Additive V)
  haveI : Module.Finite (ZMod p) (Additive V) := Module.Finite.of_finite
  haveI : Module.Free (ZMod p) (Additive V) := Module.Free.of_divisionRing (ZMod p) (Additive V)
  let b := Module.finBasis (ZMod p) (Additive V)
  let d := Module.finrank (ZMod p) (Additive V)
  refine ⟨d, ?_, ?_⟩
  · have heq : Additive V ≃ (Fin d → ZMod p) := b.equivFun.toEquiv
    calc Nat.card V = Nat.card (Additive V) := Nat.card_congr Additive.ofMul
      _ = Nat.card (Fin d → ZMod p) := Nat.card_congr heq
      _ = (Nat.card (ZMod p)) ^ d := by simp [Nat.card_fun]
      _ = p ^ d := by simp [Nat.card_zmod]
  · -- Bijection between (V →* W) and (Fin d → W) via evaluation on basis b
    let toFun : (V →* W) → (Fin d → W) := fun f i => f (Additive.toMul (b i))
    let invFun : (Fin d → W) → (V →* W) := fun g =>
      let lin : Additive V →ₗ[ZMod p] Additive W :=
        b.constr (ZMod p) (fun i => Additive.ofMul (g i))
      { toFun := fun v => Additive.toMul (lin (Additive.ofMul v))
        map_one' := by simp
        map_mul' := fun x y => by simp [ofMul_mul] }
    have hleft : Function.LeftInverse invFun toFun := by
      intro f
      ext v
      -- Any MonoidHom V →* W is ZMod p-linear on Additive
      let flin : Additive V →ₗ[ZMod p] Additive W :=
        { toFun := fun x => Additive.ofMul (f (Additive.toMul x))
          map_add' := fun x y => by simp [toMul_add]
          map_smul' := fun c x => by
            change Additive.ofMul (f (Additive.toMul (c.val • x))) =
              c.val • Additive.ofMul (f (Additive.toMul x))
            change Additive.ofMul (f (Additive.toMul x ^ c.val)) =
              Additive.ofMul (f (Additive.toMul x) ^ c.val)
            rw [map_pow] }
      have hlin_eq : b.constr (ZMod p) (fun i => Additive.ofMul (toFun f i)) = flin := by
        apply b.ext
        intro i
        simp [toFun, flin]
      change Additive.toMul ((b.constr (ZMod p) (fun i => Additive.ofMul (toFun f i))) (Additive.ofMul v)) = f v
      rw [hlin_eq]
      rfl
    have hright : Function.RightInverse invFun toFun := by
      intro g
      funext i
      change Additive.toMul ((b.constr (ZMod p) (fun j => Additive.ofMul (g j))) (b i)) = g i
      rw [Module.Basis.constr_basis]
      rfl
    have heq : (V →* W) ≃ (Fin d → W) := ⟨toFun, invFun, hleft, hright⟩
    rw [Nat.card_congr heq, Nat.card_fun, Nat.card_fin]

/-- In a finite elementary abelian `p`-group `V` of order `≥ p^2`, for any `z : V` there is a
non-trivial homomorphism `V →* Multiplicative (ZMod p)` killing `z`. -/
private lemma exists_hom_killing_one_ne_zero {V : Type*} [CommGroup V] [Finite V] {p : ℕ}
    (hp : p.Prime) (hV : ∀ v : V, v ^ p = 1) (hcard : p < Nat.card V) (z : V) :
    ∃ f : V →* Multiplicative (ZMod p), f z = 1 ∧ ∃ v : V, f v ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExpPrime hp hV
  haveI : Fintype (Additive V) := Fintype.ofFinite (Additive V)
  haveI : Module.Finite (ZMod p) (Additive V) := Module.Finite.of_finite
  haveI : Module.Free (ZMod p) (Additive V) := Module.Free.of_divisionRing (ZMod p) (Additive V)
  let d := Module.finrank (ZMod p) (Additive V)
  let b := Module.finBasis (ZMod p) (Additive V)
  have hd : 2 ≤ d := by
    have hcv : Nat.card V = p ^ d := by
      have heq : Additive V ≃ (Fin d → ZMod p) := b.equivFun.toEquiv
      calc Nat.card V = Nat.card (Additive V) := Nat.card_congr Additive.ofMul
        _ = Nat.card (Fin d → ZMod p) := Nat.card_congr heq
        _ = p ^ d := by simp [Nat.card_fun, Nat.card_zmod]
    rw [hcv] at hcard
    by_contra hdlt
    have hp1 := hp.one_lt
    interval_cases d
    · simp at hcard; omega
    · simp at hcard
  -- Build a non-zero linear functional killing `Additive.ofMul z`.
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let c0 : ZMod p := b.repr (Additive.ofMul z) i0
  let c1 : ZMod p := b.repr (Additive.ofMul z) i1
  -- Linear functional: if c0 = 0, take coord 0; else take c1 * coord 0 - c0 * coord 1.
  let φ : Additive V →ₗ[ZMod p] ZMod p :=
    if c0 = 0 then
      (LinearMap.proj i0).comp b.equivFun.toLinearMap
    else
      c1 • ((LinearMap.proj i0).comp b.equivFun.toLinearMap) -
      c0 • ((LinearMap.proj i1).comp b.equivFun.toLinearMap)
  have hφz : φ (Additive.ofMul z) = 0 := by
    dsimp only [φ]
    split_ifs with h0
    · simp [c0, h0]
    · simp [c0, c1]; ring
  have hφne : ∃ v : Additive V, φ v ≠ 0 := by
    dsimp only [φ]
    split_ifs with h0
    · refine ⟨b i0, ?_⟩
      simp [Module.Basis.equivFun_apply, i0]
    · refine ⟨b i1, ?_⟩
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      simp [Module.Basis.equivFun_apply, hne, hne.symm, h0, Finsupp.single_apply]
  obtain ⟨v0, hv0⟩ := hφne
  refine ⟨{ toFun := fun v => Multiplicative.ofAdd (φ (Additive.ofMul v))
            map_one' := by simp
            map_mul' := fun x y => by simp [ofMul_mul] }, ?_, Additive.toMul v0, ?_⟩
  · simp [hφz]
  · simpa using hv0

/-! ### Section 3: Step 1 — Reduction to cyclic center -/

/-- Central automorphism `x ↦ x * f x` of order dividing `p` when `f : G →* Z(G)` kills `range f`
and has `f(x)^p = 1`. -/
private noncomputable def centralAut {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (f : G →* Subgroup.center G) (hkill : ∀ x : G, f (f x : G) = 1)
    (hexp : ∀ x : G, (f x : G) ^ p = 1) : MulAut G :=
  let φ : G →* G :=
    { toFun := fun x => x * (f x : G)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, Subgroup.coe_mul]
        have hcomm : (f x : G) * y = y * (f x : G) :=
          (Subgroup.mem_center_iff.mp (f x).2 y).symm
        calc x * y * ((f x : G) * (f y : G))
            = x * (y * (f x : G)) * (f y : G) := by group
          _ = x * ((f x : G) * y) * (f y : G) := by rw [← hcomm]
          _ = (x * (f x : G)) * (y * (f y : G)) := by group }
  have hiter : ∀ (k : ℕ) (x : G), (φ^[k]) x = x * (f x : G) ^ k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      change (x * (f x : G) ^ k) * (f (x * (f x : G) ^ k) : G) = x * (f x : G) ^ (k + 1)
      have hfk : f ((f x : G) ^ k) = 1 := by
        rw [map_pow, hkill, one_pow]
      rw [map_mul, hfk, mul_one, mul_assoc, ← pow_succ]
  have hpowp : ∀ x : G, (φ^[p]) x = x := fun x => by
    rw [hiter, hexp, mul_one]
  have hbij : Function.Bijective φ := by
    have hps : (p - 1).succ = p := by have := hp.pos; omega
    have hinv : Function.LeftInverse (φ^[p - 1]) φ := fun x => by
      rw [← Function.iterate_succ_apply φ (p - 1) x, hps, hpowp]
    have hinvR : Function.RightInverse (φ^[p - 1]) φ := fun x => by
      rw [← Function.iterate_succ_apply' φ (p - 1) x, hps, hpowp]
    exact ⟨hinv.injective, hinvR.surjective⟩
  MulEquiv.ofBijective φ hbij

private lemma centralAut_pow_p {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (f : G →* Subgroup.center G) (hkill : ∀ x : G, f (f x : G) = 1)
    (hexp : ∀ x : G, (f x : G) ^ p = 1) :
    centralAut hp f hkill hexp ^ p = 1 := by
  ext x
  have hiter : ∀ (k : ℕ), (centralAut hp f hkill hexp ^ k) x = x * (f x : G) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih]
      change (x * (f x : G) ^ k) * (f (x * (f x : G) ^ k) : G) = x * (f x : G) ^ (k + 1)
      have hfk : f ((f x : G) ^ k) = 1 := by rw [map_pow, hkill, one_pow]
      rw [map_mul, hfk, mul_one, mul_assoc, ← pow_succ]
  rw [hiter, hexp, mul_one, MulAut.one_apply]

/-- Step 1: If `Z(G)` is not cyclic, then `G` has a non-inner automorphism of order `p`. -/
private lemma exists_nonInner_of_not_isCyclic_center {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G)
    (hnotcyc : ¬ IsCyclic (Subgroup.center G)) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (frattiniLike G p).Normal := frattiniLike_normal G p
  let Φ := frattiniLike G p
  let Z := Subgroup.center G
  letI : CommGroup ↥Z := { (inferInstance : Group ↥Z) with mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm }
  let ΩZ := (powHom Z p).ker
  -- First, `G / Φ` is a finite elementary abelian p-group of order ≥ p^2
  have hQ_comm : ∀ x y : G ⧸ Φ, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Φ x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Φ y
    have hc : ⁅a, b⁆ ∈ Φ := (le_sup_left : commutator G ≤ frattiniLike G p)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
    have h1 : QuotientGroup.mk' Φ ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr hc
    have h2 : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
    calc QuotientGroup.mk' Φ a * QuotientGroup.mk' Φ b
        = QuotientGroup.mk' Φ (a * b) := (map_mul _ _ _).symm
      _ = QuotientGroup.mk' Φ (⁅a, b⁆ * (b * a)) := by rw [h2]
      _ = QuotientGroup.mk' Φ ⁅a, b⁆ * (QuotientGroup.mk' Φ b * QuotientGroup.mk' Φ a) := by
            simp [map_mul]
      _ = QuotientGroup.mk' Φ b * QuotientGroup.mk' Φ a := by rw [h1, one_mul]
  letI : CommGroup (G ⧸ Φ) := { (inferInstance : Group (G ⧸ Φ)) with mul_comm := hQ_comm }
  have hQ_exp : ∀ q : G ⧸ Φ, q ^ p = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ q
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g ^ p)).mpr ((le_sup_right : _ ≤ frattiniLike G p) (Subgroup.subset_closure ⟨g, rfl⟩))
  have hQ_notcyc : ¬ IsCyclic (G ⧸ Φ) := by
    intro hcyc
    have hGZ_comm : ∀ x y : G ⧸ Z, x * y = y * x := by
      intro x y
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Z y
      have hc : ⁅a, b⁆ ∈ Z := comm_mem_center hclass2 a b
      have h1 : QuotientGroup.mk' Z ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr hc
      have h2 : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
      calc QuotientGroup.mk' Z a * QuotientGroup.mk' Z b
          = QuotientGroup.mk' Z (a * b) := (map_mul _ _ _).symm
        _ = QuotientGroup.mk' Z (⁅a, b⁆ * (b * a)) := by rw [h2]
        _ = QuotientGroup.mk' Z ⁅a, b⁆ * (QuotientGroup.mk' Z b * QuotientGroup.mk' Z a) := by
              simp [map_mul]
        _ = QuotientGroup.mk' Z b * QuotientGroup.mk' Z a := by rw [h1, one_mul]
    letI : CommGroup (G ⧸ Z) := { (inferInstance : Group (G ⧸ Z)) with mul_comm := hGZ_comm }
    have hGZp : IsPGroup p (G ⧸ Z) := hG.to_quotient Z
    let π : G →* (G ⧸ Z) ⧸ (powHom (G ⧸ Z) p).range :=
      (QuotientGroup.mk' (powHom (G ⧸ Z) p).range).comp (QuotientGroup.mk' Z)
    have hΦker : Φ ≤ π.ker := by
      refine sup_le ?_ ?_
      · rw [commutator_eq_closure]
        rw [Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        change π ⁅a, b⁆ = 1
        simp only [π, MonoidHom.comp_apply]
        have h1 : QuotientGroup.mk' Z ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr (comm_mem_center hclass2 a b)
        rw [h1, map_one]
      · rw [Subgroup.closure_le]
        rintro _ ⟨g, rfl⟩
        change π (g ^ p) = 1
        simp only [π, MonoidHom.comp_apply, map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨QuotientGroup.mk' Z g, rfl⟩
    let ψ : (G ⧸ Φ) →* (G ⧸ Z) ⧸ (powHom (G ⧸ Z) p).range := QuotientGroup.lift Φ π hΦker
    have hψ_surj : Function.Surjective ψ := by
      intro y
      obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective _ y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      exact ⟨QuotientGroup.mk' Φ g, rfl⟩
    have hGZq_cyc : IsCyclic ((G ⧸ Z) ⧸ (powHom (G ⧸ Z) p).range) := by
      obtain ⟨q, hq⟩ := hcyc
      refine ⟨⟨ψ q, fun y => ?_⟩⟩
      obtain ⟨x, rfl⟩ := hψ_surj y
      obtain ⟨k, rfl⟩ := hq x
      exact ⟨k, (map_zpow ψ q k).symm⟩
    have hGZ_cyc : IsCyclic (G ⧸ Z) := isCyclic_of_quot_pow_cyclic hp hGZp hGZq_cyc
    obtain ⟨q, hq⟩ := hGZ_cyc
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
    apply hnonab
    intro a b
    obtain ⟨i, hi⟩ := hq (QuotientGroup.mk' Z a)
    obtain ⟨j, hj⟩ := hq (QuotientGroup.mk' Z b)
    have haZ : (g ^ i)⁻¹ * a ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' Z ((g ^ i)⁻¹ * a) = 1
      rw [map_mul, map_inv, map_zpow, ← hi, inv_mul_cancel]
    have hbZ : (g ^ j)⁻¹ * b ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' Z ((g ^ j)⁻¹ * b) = 1
      rw [map_mul, map_inv, map_zpow, ← hj, inv_mul_cancel]
    set za := (g ^ i)⁻¹ * a
    set zb := (g ^ j)⁻¹ * b
    have ha : a = g ^ i * za := by simp [za]
    have hb : b = g ^ j * zb := by simp [zb]
    have hza := Subgroup.mem_center_iff.mp haZ
    have hzb := Subgroup.mem_center_iff.mp hbZ
    calc a * b = (g ^ i * za) * (g ^ j * zb) := by rw [← ha, ← hb]
      _ = g ^ i * (za * g ^ j) * zb := by group
      _ = g ^ i * (g ^ j * za) * zb := by rw [hza (g ^ j)]
      _ = (g ^ i * g ^ j) * (za * zb) := by group
      _ = (g ^ j * g ^ i) * (zb * za) := by
            rw [← zpow_add, add_comm i j, zpow_add, hza zb]
      _ = g ^ j * (g ^ i * zb) * za := by group
      _ = g ^ j * (zb * g ^ i) * za := by rw [← hzb (g ^ i)]
      _ = (g ^ j * zb) * (g ^ i * za) := by group
      _ = b * a := by rw [← ha, ← hb]
  have hQ_p : IsPGroup p (G ⧸ Φ) := hG.to_quotient Φ
  have hQ_card_gt : p < Nat.card (G ⧸ Φ) := by
    obtain ⟨k, hk⟩ := hQ_p.exists_card_eq
    rw [hk]
    by_contra hle
    push_neg at hle
    have hk1 : k ≤ 1 := by
      by_contra hk2
      push_neg at hk2
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      have : p < p ^ 2 := by nlinarith [hp.one_lt]
      omega
    interval_cases k
    · have : Subsingleton (G ⧸ Φ) := (Nat.card_eq_one_iff_unique.mp (by simpa using hk)).1
      exact hQ_notcyc inferInstance
    · haveI : Fact p.Prime := ⟨hp⟩
      exact hQ_notcyc (isCyclic_of_prime_card (by simpa using hk))
  -- Case 1a: Some z ∈ Ω₁(Z) is not in commutator G
  by_cases hsub : ∀ z : ΩZ, ((z : Z) : G) ∈ commutator G
  · -- Case 1b: Ω₁(Z) ≤ commutator G ≤ Φ
    have hΩZ_card_gt : p < Nat.card ΩZ := by
      have hZp : IsPGroup p Z := hG.to_subgroup Z
      have hΩZp : IsPGroup p ΩZ := hZp.to_subgroup ΩZ
      obtain ⟨r, hr⟩ := hΩZp.exists_card_eq
      rw [hr]
      by_contra hle
      push_neg at hle
      have hr1 : r ≤ 1 := by
        by_contra hr2
        push_neg at hr2
        have : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr2
        have : p < p ^ 2 := by nlinarith [hp.one_lt]
        omega
      have hcard_quot : Nat.card (Z ⧸ (powHom Z p).range) = p ^ r := by
        rw [← card_ker_powHom_eq_card_quot_range, hr]
      have hZquot_cyc : IsCyclic (Z ⧸ (powHom Z p).range) := by
        interval_cases r
        · have : Subsingleton (Z ⧸ (powHom Z p).range) :=
            (Nat.card_eq_one_iff_unique.mp (by simpa using hcard_quot)).1
          infer_instance
        · haveI : Fact p.Prime := ⟨hp⟩
          exact isCyclic_of_prime_card (by simpa using hcard_quot)
      -- Since Z is abelian, frattiniLike Z p = (powHom Z p).range
      exact hnotcyc (isCyclic_of_quot_pow_cyclic hp hZp hZquot_cyc)
    -- Count Hom(G/Φ, ΩZ) vs Ω₁(G/Z)
    have hΩZ_exp : ∀ w : ΩZ, w ^ p = 1 := fun w => by
      apply Subtype.ext; exact w.2
    obtain ⟨d, hQcard, hHomCard⟩ := card_monoidHom_elemAbelian hp hQ_exp hΩZ_exp
    have hd_pos : 0 < d := by
      rw [hQcard] at hQ_card_gt
      by_contra hd0; push_neg at hd0
      have : d = 0 := Nat.le_zero.mp hd0
      subst this; simp at hQ_card_gt; have := hp.one_lt; omega
    -- Every f : G/Φ →* ΩZ induces centralAut of order dividing p
    let mkAut : ((G ⧸ Φ) →* ΩZ) → MulAut G := fun f =>
      let fG : G →* Z := (Subgroup.subtype ΩZ).comp (f.comp (QuotientGroup.mk' Φ))
      centralAut hp fG
        (fun x => by
          change ((f (QuotientGroup.mk' Φ (f (QuotientGroup.mk' Φ x) : G)) : Z)) = 1
          have hmem : ((f (QuotientGroup.mk' Φ x) : Z) : G) ∈ Φ :=
            (le_sup_left : commutator G ≤ frattiniLike G p) (hsub (f (QuotientGroup.mk' Φ x)))
          have hq1 : QuotientGroup.mk' Φ ((f (QuotientGroup.mk' Φ x) : Z) : G) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hmem
          rw [hq1, map_one]; rfl)
        (fun x => by
          have h1 : (f (QuotientGroup.mk' Φ x) : Z) ^ p = 1 := (f (QuotientGroup.mk' Φ x)).2
          exact congrArg Subtype.val h1)
    have hmkAut_inj : Function.Injective mkAut := by
      intro f₁ f₂ hEq
      apply MonoidHom.ext
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ q
      have h1 := MulEquiv.ext_iff.mp hEq g
      change g * ((f₁ (QuotientGroup.mk' Φ g) : Z) : G) =
        g * ((f₂ (QuotientGroup.mk' Φ g) : Z) : G) at h1
      exact Subtype.ext (Subtype.ext (mul_left_cancel h1))
    -- Compare cardinalities: |Hom(G/Φ, ΩZ)| = |ΩZ|^d > p^d = |G/Φ| ≥ |Ω₁(G/Z)|
    have hGZ_comm : ∀ x y : G ⧸ Z, x * y = y * x := by
      intro x y
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Z x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Z y
      have h1 : QuotientGroup.mk' Z ⁅a, b⁆ = 1 :=
        (QuotientGroup.eq_one_iff ⁅a, b⁆).mpr (comm_mem_center hclass2 a b)
      have h2 : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
      calc QuotientGroup.mk' Z a * QuotientGroup.mk' Z b
          = QuotientGroup.mk' Z (a * b) := (map_mul _ _ _).symm
        _ = QuotientGroup.mk' Z (⁅a, b⁆ * (b * a)) := by rw [h2]
        _ = QuotientGroup.mk' Z ⁅a, b⁆ * (QuotientGroup.mk' Z b * QuotientGroup.mk' Z a) := by
              simp [map_mul]
        _ = QuotientGroup.mk' Z b * QuotientGroup.mk' Z a := by rw [h1, one_mul]
    letI : CommGroup (G ⧸ Z) := { (inferInstance : Group (G ⧸ Z)) with mul_comm := hGZ_comm }
    -- Surjection G/Φ ↠ (G/Z) / (G/Z)^p
    have hcard_ΩGZ : Nat.card (powHom (G ⧸ Z) p).ker ≤ Nat.card (G ⧸ Φ) := by
      rw [card_ker_powHom_eq_card_quot_range]
      let π : G →* (G ⧸ Z) ⧸ (powHom (G ⧸ Z) p).range :=
        (QuotientGroup.mk' _).comp (QuotientGroup.mk' Z)
      have hπ_surj : Function.Surjective π :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective Z)
      have hΦle : Φ ≤ π.ker := by
        refine sup_le ?_ ?_
        · intro x hx
          simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply]
          have : QuotientGroup.mk' Z x = 1 := (QuotientGroup.eq_one_iff x).mpr (hclass2 hx)
          rw [this, map_one]
        · rw [Subgroup.closure_le]
          rintro _ ⟨g, rfl⟩
          simp only [MonoidHom.mem_ker, π, MonoidHom.comp_apply, map_pow]
          exact (QuotientGroup.eq_one_iff _).mpr ⟨QuotientGroup.mk' Z g, rfl⟩
      let π' : G ⧸ Φ →* (G ⧸ Z) ⧸ (powHom (G ⧸ Z) p).range := QuotientGroup.lift Φ π hΦle
      have hπ'_surj : Function.Surjective π' := fun y => by
        obtain ⟨g, rfl⟩ := hπ_surj y
        exact ⟨QuotientGroup.mk' Φ g, rfl⟩
      exact Nat.card_le_card_of_surjective π' hπ'_surj
    -- Suppose for contradiction every mkAut f is inner
    by_contra hall
    push_neg at hall
    have hall_inn : ∀ f : (G ⧸ Φ) →* ΩZ, mkAut f ∈ (MulAut.conj (G := G)).range := by
      intro f
      by_contra hni
      have hpow : mkAut f ^ p = 1 := centralAut_pow_p hp _ _ _
      have hord := orderOf_eq_prime_of_nonInner hp hni hpow
      exact hall (mkAut f) hni hord
    -- Map each f to the unique ū ∈ Ω₁(G/Z) such that mkAut f = conj u
    have htoΩ : ∀ f : (G ⧸ Φ) →* ΩZ, ∃ u : (powHom (G ⧸ Z) p).ker,
        ∀ x : G, (mkAut f) x = Quotient.out (u : G ⧸ Z) * x * (Quotient.out (u : G ⧸ Z))⁻¹ := by
      intro f
      obtain ⟨g, hg⟩ := hall_inn f
      have hgp : (QuotientGroup.mk' Z g) ^ p = 1 := by
        rw [← map_pow]
        apply (QuotientGroup.eq_one_iff (g ^ p)).mpr
        rw [Subgroup.mem_center_iff]
        intro x
        have hpowp : mkAut f ^ p = 1 := centralAut_pow_p hp _ _ _
        have h1 : (MulAut.conj g ^ p) x = x := by rw [hg, hpowp, MulAut.one_apply]
        rw [← map_pow, MulAut.conj_apply] at h1
        exact eq_mul_inv_iff_mul_eq.mp h1.symm
      refine ⟨⟨QuotientGroup.mk' Z g, hgp⟩, fun x => ?_⟩
      set u : G := Quotient.out (QuotientGroup.mk' Z g)
      have hsame : u⁻¹ * g ∈ Z := by
        apply (QuotientGroup.eq_one_iff _).mp
        change QuotientGroup.mk' Z (u⁻¹ * g) = 1
        rw [map_mul, map_inv]
        have huq : QuotientGroup.mk' Z u = QuotientGroup.mk' Z g := Quotient.out_eq _
        rw [huq, inv_mul_cancel]
      have hcomm := Subgroup.mem_center_iff.mp hsame x
      have h2 : u * x * u⁻¹ = g * x * g⁻¹ := by
        calc u * x * u⁻¹
            = u * (x * (u⁻¹ * g)) * g⁻¹ := by group
          _ = u * ((u⁻¹ * g) * x) * g⁻¹ := by rw [← hcomm]
          _ = g * x * g⁻¹ := by group
      rw [h2, ← MulAut.conj_apply, hg]
    choose toΩ htoΩ using htoΩ
    have htoΩ_inj : Function.Injective toΩ := by
      intro f₁ f₂ hEq
      apply hmkAut_inj
      ext x
      rw [htoΩ f₁ x, htoΩ f₂ x, hEq]
    have hle_card : Nat.card ((G ⧸ Φ) →* ΩZ) ≤ Nat.card (powHom (G ⧸ Z) p).ker :=
      Nat.card_le_card_of_injective toΩ htoΩ_inj
    have hlt_card : Nat.card (G ⧸ Φ) < Nat.card ((G ⧸ Φ) →* ΩZ) := by
      rw [hQcard, hHomCard]
      exact Nat.pow_lt_pow_left hΩZ_card_gt hd_pos.ne'
    omega
  · -- Case 1a: ∃ z ∈ Ω₁(Z), z ∉ commutator G
    push_neg at hsub
    obtain ⟨z, hz_not_comm⟩ := hsub
    obtain ⟨f, hfz, g0, hg0⟩ := exists_hom_killing_one_ne_zero hp hQ_exp hQ_card_gt
      (QuotientGroup.mk' Φ ((z : Z) : G))
    -- Map ZMod p →* Z sending 1 ↦ z
    have hz_pow : (z : Z) ^ p = 1 := z.2
    let expZ : Multiplicative (ZMod p) →* Z :=
      { toFun := fun c => (z : Z) ^ (Multiplicative.toAdd c).val
        map_one' := by
          change (z : Z) ^ (0 : ZMod p).val = 1
          simp
        map_mul' := fun a b => by
          have hmod : ∀ n : ℕ, (z : Z) ^ (n % p) = (z : Z) ^ n := fun n => by
            conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hz_pow, one_pow, one_mul]
          change (z : Z) ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b : ZMod p).val) =
            (z : Z) ^ (Multiplicative.toAdd a).val * (z : Z) ^ (Multiplicative.toAdd b).val
          rw [ZMod.val_add, hmod, pow_add] }
    let fG : G →* Z := expZ.comp (f.comp (QuotientGroup.mk' Φ))
    have hfG_kill : ∀ x : G, fG (fG x : G) = 1 := by
      intro x
      simp only [fG, MonoidHom.comp_apply, expZ, MonoidHom.coe_mk, OneHom.coe_mk]
      have hval_pow : (((z : Z) ^ (Multiplicative.toAdd (f (QuotientGroup.mk' Φ x))).val : Z) : G) =
          ((z : Z) : G) ^ (Multiplicative.toAdd (f (QuotientGroup.mk' Φ x))).val := rfl
      rw [hval_pow, map_pow, map_pow, hfz, one_pow]
      change (z : Z) ^ (0 : ZMod p).val = 1
      simp
    have hfG_exp : ∀ x : G, (fG x : G) ^ p = 1 := by
      intro x
      have : (fG x) ^ p = 1 := by
        simp only [fG, MonoidHom.comp_apply, expZ, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [← pow_mul, mul_comm, pow_mul, hz_pow, one_pow]
      exact congrArg Subtype.val this
    let φ := centralAut hp fG hfG_kill hfG_exp
    have hφ_ni : φ ∉ (MulAut.conj (G := G)).range := by
      intro h_inn
      obtain ⟨u, hu⟩ := h_inn
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ g0
      have h1 := MulEquiv.ext_iff.mp hu g
      rw [MulAut.conj_apply] at h1
      change u * g * u⁻¹ = g * (fG g : G) at h1
      have hcomm_eq : ⁅u, g⁆ = (fG g : G) := by
        rw [commutatorElement_def, h1, mul_assoc, ← Subgroup.mem_center_iff.mp (fG g).2 g⁻¹]
        group
      have hval_ne : (Multiplicative.toAdd (f (QuotientGroup.mk' Φ g))).val ≠ 0 := by
        intro hv0
        apply hg0
        have h0 : Multiplicative.toAdd (f (QuotientGroup.mk' Φ g)) = 0 := by
          haveI : NeZero p := ⟨hp.ne_zero⟩
          exact (ZMod.val_eq_zero _).mp hv0
        exact Multiplicative.toAdd.injective (by simpa using h0)
      have hfG_mem : (fG g : G) ∈ commutator G := hcomm_eq ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top g)
      have hfg_eq : (fG g : G) = ((z : Z) : G) ^ (Multiplicative.toAdd (f (QuotientGroup.mk' Φ g))).val := by
        simp [fG, expZ]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m * (Multiplicative.toAdd (f (QuotientGroup.mk' Φ g))).val) % p = 1 := by
        let c : ZMod p := Multiplicative.toAdd (f (QuotientGroup.mk' Φ g))
        have hc : c ≠ 0 := fun h => hval_ne (by change c.val = 0; rw [h]; exact ZMod.val_zero)
        refine ⟨(c⁻¹).val, ?_⟩
        have hmul := ZMod.val_mul c⁻¹ c
        rw [inv_mul_cancel₀ hc, ZMod.val_one p] at hmul
        exact hmul.symm
      have hz_eq : ((z : Z) : G) = (fG g : G) ^ m := by
        rw [hfg_eq, ← pow_mul, mul_comm _ m]
        have hzpG : ((z : Z) : G) ^ p = 1 := congrArg Subtype.val hz_pow
        conv_rhs => rw [← Nat.div_add_mod (m * _) p, pow_add, pow_mul, hzpG, one_pow, one_mul, hm, pow_one]
      exact hz_not_comm (hz_eq ▸ Subgroup.pow_mem _ hfG_mem m)
    exact ⟨φ, hφ_ni, orderOf_eq_prime_of_nonInner hp hφ_ni (centralAut_pow_p hp fG hfG_kill hfG_exp)⟩

/-! ### Section 4: Step 2 — Central product decomposition `G = H * C_G(H)` & gluing -/

/-- Remark 2.1: If `[G, G]` is a finite cyclic `p`-group, then `[G, G] = ⟨[a, b]⟩` for some `a, b`. -/
private lemma exists_commutator_gen {p : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hcyc : IsCyclic (commutator G)) :
    ∃ a b : G, Subgroup.zpowers ⁅a, b⁆ = commutator G := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hCp : IsPGroup p (commutator G) := hG.to_subgroup (commutator G)
  obtain ⟨n, hn⟩ := hCp.exists_card_eq
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, 1, ?_⟩
    have hsub : Subsingleton (commutator G) := (Nat.card_eq_one_iff_unique.mp (by simpa using hn)).1
    ext x
    simp only [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩; simp [commutatorElement_def]
    · intro hx
      have : (⟨x, hx⟩ : commutator G) = 1 := Subsingleton.elim _ _
      have hx1 : x = 1 := congrArg Subtype.val this
      exact ⟨0, by simp [hx1]⟩
  · -- If every commutator had order < p^n, then every commutator would satisfy c^(p^(n-1)) = 1
    by_contra hnone
    push_neg at hnone
    have hpow_all : ∀ a b : G, ⁅a, b⁆ ^ (p ^ (n - 1)) = 1 := by
      intro a b
      have hmem : ⁅a, b⁆ ∈ commutator G :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      have hdvd : orderOf ⁅a, b⁆ ∣ p ^ n := by
        have h1 : orderOf (⟨⁅a, b⁆, hmem⟩ : commutator G) ∣ Nat.card (commutator G) :=
          orderOf_dvd_natCard _
        rwa [hn, Subgroup.orderOf_mk] at h1
      obtain ⟨j, hjle, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hjlt : j < n := by
        by_contra hjge
        have hj_eq : j = n := le_antisymm hjle (le_of_not_gt hjge)
        apply hnone a b
        apply Subgroup.eq_of_le_of_card_ge
        · exact Subgroup.zpowers_le.mpr hmem
        · rw [Nat.card_zpowers, hj, hj_eq, hn]
      have hdvd2 : orderOf ⁅a, b⁆ ∣ p ^ (n - 1) := by
        rw [hj]; exact Nat.pow_dvd_pow p (by omega)
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
    -- Since commutator G is cyclic (hence abelian), every element in commutator G satisfies x^(p^(n-1)) = 1
    obtain ⟨g0, hg0⟩ := hcyc
    have hab : ∀ x y : commutator G, x * y = y * x := fun x y => by
      obtain ⟨i, rfl⟩ := hg0 x; obtain ⟨j, rfl⟩ := hg0 y; rw [← zpow_add, add_comm, zpow_add]
    have hcomm_all : ∀ x ∈ commutator G, x ^ (p ^ (n - 1)) = 1 := by
      intro x hx
      have hx' : x ∈ Subgroup.closure (commutatorSet G) := by
        change x ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ at hx
        rw [Subgroup.commutator_def] at hx
        refine Subgroup.closure_mono ?_ hx
        rintro _ ⟨a, -, b, -, rfl⟩
        exact ⟨a, b, rfl⟩
      refine Subgroup.closure_induction
        (p := fun w (hw : w ∈ Subgroup.closure (commutatorSet G)) => w ^ (p ^ (n - 1)) = 1)
        ?_ ?_ ?_ ?_ hx'
      · rintro _ ⟨a, b, rfl⟩; exact hpow_all a b
      · exact one_pow _
      · intro w₁ w₂ hw₁ hw₂ ih₁ ih₂
        have hw1' : w₁ ∈ commutator G := by
          change w₁ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
          rw [Subgroup.commutator_def]
          exact Subgroup.closure_mono (by rintro _ ⟨a, b, rfl⟩; exact ⟨a, trivial, b, trivial, rfl⟩) hw₁
        have hw2' : w₂ ∈ commutator G := by
          change w₂ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆
          rw [Subgroup.commutator_def]
          exact Subgroup.closure_mono (by rintro _ ⟨a, b, rfl⟩; exact ⟨a, trivial, b, trivial, rfl⟩) hw₂
        have hc : Commute w₁ w₂ := congrArg Subtype.val (hab ⟨w₁, hw1'⟩ ⟨w₂, hw2'⟩)
        rw [hc.mul_pow, ih₁, ih₂, one_mul]
      · intro w _ ih; rw [inv_pow, ih, inv_one]
    have hg0_pow : g0 ^ (p ^ (n - 1)) = 1 := by
      apply Subtype.ext
      simpa using hcomm_all g0.1 g0.2
    have hord_g0 : orderOf g0 = p ^ n := by
      have h1 : Subgroup.zpowers g0 = ⊤ := by
        ext y; simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]; exact hg0 y
      rw [← Nat.card_zpowers, h1, Subgroup.card_top, hn]
    have hdvd_g0 : orderOf g0 ∣ p ^ (n - 1) := orderOf_dvd_iff_pow_eq_one.mpr hg0_pow
    rw [hord_g0] at hdvd_g0
    have hle : p ^ n ≤ p ^ (n - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd_g0
    have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega


/-- Central product decomposition: if `[G, G] = ⟨[a, b]⟩ ≤ Z(G)` and `H = ⟨a, b⟩`, `K = C_G(H)`,
then `G = H * K`. -/
private lemma central_product_decomp {G : Type*} [Group G]
    (hclass2 : commutator G ≤ Subgroup.center G) (a b : G)
    (hgen : Subgroup.zpowers ⁅a, b⁆ = commutator G) :
    ∀ g : G, ∃ h ∈ Subgroup.closure ({a, b} : Set G),
      ∃ k ∈ Subgroup.centralizer (Subgroup.closure ({a, b} : Set G) : Set G), g = h * k := by
  intro g
  have hga_mem : ⁅g, a⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := by
    rw [hgen]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top a)
  have hgb_mem : ⁅g, b⁆ ∈ Subgroup.zpowers ⁅a, b⁆ := by
    rw [hgen]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top b)
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hga_mem
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hgb_mem
  let H := Subgroup.closure ({a, b} : Set G)
  let h : G := a ^ s * b ^ (-r)
  have hh : h ∈ H := H.mul_mem
    (H.zpow_mem (Subgroup.subset_closure (Set.mem_insert a {b})) s)
    (H.zpow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)) (-r))
  let k : G := h⁻¹ * g
  have hha : ⁅h, a⁆ = ⁅g, a⁆ := by
    dsimp only [h]
    rw [comm_mul_left hclass2, comm_zpow_left hclass2, comm_zpow_left hclass2]
    have haa : ⁅a, a⁆ = 1 := by rw [commutatorElement_def]; group
    rw [haa, one_zpow, one_mul, ← comm_inv_swap a b, inv_zpow', neg_neg, hr]
  have hhb : ⁅h, b⁆ = ⁅g, b⁆ := by
    dsimp only [h]
    rw [comm_mul_left hclass2, comm_zpow_left hclass2, comm_zpow_left hclass2]
    have hbb : ⁅b, b⁆ = 1 := by rw [commutatorElement_def]; group
    rw [hbb, one_zpow, mul_one, hs]
  have hka : ⁅k, a⁆ = 1 := by
    dsimp only [k]
    rw [comm_mul_left hclass2, comm_inv_left hclass2, hha, inv_mul_cancel]
  have hkb : ⁅k, b⁆ = 1 := by
    dsimp only [k]
    rw [comm_mul_left hclass2, comm_inv_left hclass2, hhb, inv_mul_cancel]
  have hka_comm : a * k = k * a := by
    have := mul_comm_swap hclass2 a k
    rw [hka, mul_one] at this; exact this.symm
  have hkb_comm : b * k = k * b := by
    have := mul_comm_swap hclass2 b k
    rw [hkb, mul_one] at this; exact this.symm
  have hk : k ∈ Subgroup.centralizer (H : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    refine Subgroup.closure_induction
      (p := fun w (_ : w ∈ H) => w * k = k * w) ?_ ?_ ?_ ?_ hx
    · rintro w (rfl | rfl)
      · exact hka_comm
      · exact hkb_comm
    · simp
    · intro w₁ w₂ _ _ ih₁ ih₂
      rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    · intro w _ ih
      have h1 : w⁻¹ * (w * k) * w⁻¹ = w⁻¹ * (k * w) * w⁻¹ := by rw [ih]
      simpa [mul_assoc] using h1.symm
  exact ⟨h, hh, k, hk, by simp [k]⟩

/-- In a central product `G = H * K` (`[H, K] = 1`), any element of `H ∩ K` is central in `G`. -/
private lemma mem_center_of_mem_inter {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    {x : G} (hxH : x ∈ H) (hxK : x ∈ K) : x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
  calc h * k * x = h * (k * x) := mul_assoc _ _ _
    _ = h * (x * k) := by rw [← hcomm x hxH k hk]
    _ = (h * x) * k := (mul_assoc _ _ _).symm
    _ = (x * h) * k := by rw [hcomm h hh x hxK]
    _ = x * (h * k) := mul_assoc _ _ _

/-- Gluing two automorphisms `φH : MulAut H` and `φK : MulAut K` on a central product `G = H * K`
when they agree on `H ∩ K` and `Z(H) ≤ K`. -/
private noncomputable def glue_aut {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    (hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K)
    (φH : MulAut H) (φK : MulAut K)
    (hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G)) :
    MulAut G :=
  let hwelldef : ∀ h₁ (hh₁ : h₁ ∈ H) k₁ (hk₁ : k₁ ∈ K) h₂ (hh₂ : h₂ ∈ H) k₂ (hk₂ : k₂ ∈ K),
      h₁ * k₁ = h₂ * k₂ →
      (φH ⟨h₁, hh₁⟩ : G) * (φK ⟨k₁, hk₁⟩ : G) = (φH ⟨h₂, hh₂⟩ : G) * (φK ⟨k₂, hk₂⟩ : G) := by
    intro h₁ hh₁ k₁ hk₁ h₂ hh₂ k₂ hk₂ heq
    have hx : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
      calc h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by group
        _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by rw [heq]
        _ = k₂ * k₁⁻¹ := by group
    have hxH : h₂⁻¹ * h₁ ∈ H := H.mul_mem (H.inv_mem hh₂) hh₁
    have hxK : h₂⁻¹ * h₁ ∈ K := hx ▸ K.mul_mem hk₂ (K.inv_mem hk₁)
    have hag := hagree (h₂⁻¹ * h₁) hxH hxK
    have hL : (φH ⟨h₂⁻¹ * h₁, hxH⟩ : G) = (φH ⟨h₂, hh₂⟩ : G)⁻¹ * (φH ⟨h₁, hh₁⟩ : G) := by
      have h1 : (⟨h₂⁻¹ * h₁, hxH⟩ : H) = (⟨h₂, hh₂⟩ : H)⁻¹ * ⟨h₁, hh₁⟩ := rfl
      rw [h1, map_mul, map_inv]; rfl
    have hR : (φK ⟨h₂⁻¹ * h₁, hxK⟩ : G) = (φK ⟨k₂, hk₂⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)⁻¹ := by
      have h1 : (⟨h₂⁻¹ * h₁, hxK⟩ : K) = ⟨k₂, hk₂⟩ * (⟨k₁, hk₁⟩ : K)⁻¹ := Subtype.ext hx
      rw [h1, map_mul, map_inv]; rfl
    rw [hL, hR] at hag
    have hc1 := hcomm (φH ⟨h₂, hh₂⟩ : G) (φH ⟨h₂, hh₂⟩).2 (φK ⟨k₂, hk₂⟩ : G) (φK ⟨k₂, hk₂⟩).2
    calc (φH ⟨h₁, hh₁⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)
        = (φH ⟨h₂, hh₂⟩ : G) * ((φH ⟨h₂, hh₂⟩ : G)⁻¹ * (φH ⟨h₁, hh₁⟩ : G)) * (φK ⟨k₁, hk₁⟩ : G) := by group
      _ = (φH ⟨h₂, hh₂⟩ : G) * ((φK ⟨k₂, hk₂⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)⁻¹) * (φK ⟨k₁, hk₁⟩ : G) := by rw [hag]
      _ = (φH ⟨h₂, hh₂⟩ : G) * (φK ⟨k₂, hk₂⟩ : G) := by group
  let f : G → G := fun g =>
    let h := Classical.choose (hprod g)
    let hh := (Classical.choose_spec (hprod g)).1
    let k := Classical.choose (Classical.choose_spec (hprod g)).2
    let hk := (Classical.choose_spec (Classical.choose_spec (hprod g)).2).1
    (φH ⟨h, hh⟩ : G) * (φK ⟨k, hk⟩ : G)
  have hf_mul : ∀ h (hh : h ∈ H) k (hk : k ∈ K), f (h * k) = (φH ⟨h, hh⟩ : G) * (φK ⟨k, hk⟩ : G) := by
    intro h hh k hk
    dsimp only [f]
    exact hwelldef _ _ _ _ h hh k hk (Classical.choose_spec (Classical.choose_spec (hprod (h * k))).2).2.symm
  let hom : G →* G :=
    { toFun := f
      map_one' := by
        have h1 := hf_mul 1 H.one_mem 1 K.one_mem
        rw [mul_one] at h1
        rw [h1]
        change (φH 1 : G) * (φK 1 : G) = 1
        rw [map_one, map_one]; simp
      map_mul' := fun g₁ g₂ => by
        obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := hprod g₁
        obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := hprod g₂
        have heq : (h₁ * k₁) * (h₂ * k₂) = (h₁ * h₂) * (k₁ * k₂) := by
          calc (h₁ * k₁) * (h₂ * k₂) = h₁ * (k₁ * h₂) * k₂ := by group
            _ = h₁ * (h₂ * k₁) * k₂ := by rw [← hcomm h₂ hh₂ k₁ hk₁]
            _ = (h₁ * h₂) * (k₁ * k₂) := by group
        rw [heq, hf_mul (h₁ * h₂) (H.mul_mem hh₁ hh₂) (k₁ * k₂) (K.mul_mem hk₁ hk₂),
            hf_mul h₁ hh₁ k₁ hk₁, hf_mul h₂ hh₂ k₂ hk₂]
        have hHmul : (φH ⟨h₁ * h₂, H.mul_mem hh₁ hh₂⟩ : G) = (φH ⟨h₁, hh₁⟩ : G) * (φH ⟨h₂, hh₂⟩ : G) := by
          have : (⟨h₁ * h₂, H.mul_mem hh₁ hh₂⟩ : H) = ⟨h₁, hh₁⟩ * ⟨h₂, hh₂⟩ := rfl
          rw [this, map_mul]; rfl
        have hKmul : (φK ⟨k₁ * k₂, K.mul_mem hk₁ hk₂⟩ : G) = (φK ⟨k₁, hk₁⟩ : G) * (φK ⟨k₂, hk₂⟩ : G) := by
          have : (⟨k₁ * k₂, K.mul_mem hk₁ hk₂⟩ : K) = ⟨k₁, hk₁⟩ * ⟨k₂, hk₂⟩ := rfl
          rw [this, map_mul]; rfl
        rw [hHmul, hKmul]
        have hc := hcomm (φH ⟨h₂, hh₂⟩ : G) (φH ⟨h₂, hh₂⟩).2 (φK ⟨k₁, hk₁⟩ : G) (φK ⟨k₁, hk₁⟩).2
        calc (φH ⟨h₁, hh₁⟩ : G) * (φH ⟨h₂, hh₂⟩ : G) * ((φK ⟨k₁, hk₁⟩ : G) * (φK ⟨k₂, hk₂⟩ : G))
            = (φH ⟨h₁, hh₁⟩ : G) * ((φH ⟨h₂, hh₂⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)) * (φK ⟨k₂, hk₂⟩ : G) := by group
          _ = (φH ⟨h₁, hh₁⟩ : G) * ((φK ⟨k₁, hk₁⟩ : G) * (φH ⟨h₂, hh₂⟩ : G)) * (φK ⟨k₂, hk₂⟩ : G) := by rw [hc]
          _ = (φH ⟨h₁, hh₁⟩ : G) * (φK ⟨k₁, hk₁⟩ : G) * ((φH ⟨h₂, hh₂⟩ : G) * (φK ⟨k₂, hk₂⟩ : G)) := by group }
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
    change f (h * k) = 1 at hg
    rw [hf_mul h hh k hk] at hg
    have hEq : (φH ⟨h, hh⟩ : G) = (φK ⟨k, hk⟩ : G)⁻¹ := eq_inv_of_mul_eq_one_left hg
    have hφhK : (φH ⟨h, hh⟩ : G) ∈ K := hEq ▸ K.inv_mem (φK ⟨k, hk⟩).2
    have hφhZ : (φH ⟨h, hh⟩ : G) ∈ Subgroup.center G :=
      mem_center_of_mem_inter hprod hcomm (φH ⟨h, hh⟩).2 hφhK
    have hφhZH : φH ⟨h, hh⟩ ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact Subtype.ext (Subgroup.mem_center_iff.mp hφhZ x.1)
    have hhZH : (⟨h, hh⟩ : H) ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro x
      apply φH.injective
      rw [map_mul, map_mul]
      exact Subgroup.mem_center_iff.mp hφhZH (φH x)
    have hhK : h ∈ K := hZHK ⟨h, hh⟩ hhZH
    have hag := hagree h hh hhK
    have hKeq : φK ⟨h, hhK⟩ = φK (⟨k, hk⟩ : K)⁻¹ := by
      apply Subtype.ext
      rw [← hag, hEq, map_inv]; rfl
    have hk_eq : (⟨h, hhK⟩ : K) = (⟨k, hk⟩ : K)⁻¹ := φK.injective hKeq
    have hval : h = k⁻¹ := congrArg Subtype.val hk_eq
    rw [hval, inv_mul_cancel]
  MulEquiv.ofBijective hom ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma glue_aut_apply_mul {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    (hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K)
    (φH : MulAut H) (φK : MulAut K)
    (hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G))
    {h k : G} (hh : h ∈ H) (hk : k ∈ K) :
    glue_aut hprod hcomm hZHK φH φK hagree (h * k) =
      (φH ⟨h, hh⟩ : G) * (φK ⟨k, hk⟩ : G) := by
  change (φH ⟨_, _⟩ : G) * (φK ⟨_, _⟩ : G) = (φH ⟨h, hh⟩ : G) * (φK ⟨k, hk⟩ : G)
  have heq := (Classical.choose_spec (Classical.choose_spec (hprod (h * k))).2).2.symm
  set h₁ := Classical.choose (hprod (h * k))
  set hh₁ := (Classical.choose_spec (hprod (h * k))).1
  set k₁ := Classical.choose (Classical.choose_spec (hprod (h * k))).2
  set hk₁ := (Classical.choose_spec (Classical.choose_spec (hprod (h * k))).2).1
  have hx : h⁻¹ * h₁ = k * k₁⁻¹ := by
    calc h⁻¹ * h₁ = h⁻¹ * (h₁ * k₁) * k₁⁻¹ := by group
      _ = h⁻¹ * (h * k) * k₁⁻¹ := by rw [heq]
      _ = k * k₁⁻¹ := by group
  have hxH : h⁻¹ * h₁ ∈ H := H.mul_mem (H.inv_mem hh) hh₁
  have hxK : h⁻¹ * h₁ ∈ K := hx ▸ K.mul_mem hk (K.inv_mem hk₁)
  have hag := hagree (h⁻¹ * h₁) hxH hxK
  have hL : (φH ⟨h⁻¹ * h₁, hxH⟩ : G) = (φH ⟨h, hh⟩ : G)⁻¹ * (φH ⟨h₁, hh₁⟩ : G) := by
    have h1 : (⟨h⁻¹ * h₁, hxH⟩ : H) = (⟨h, hh⟩ : H)⁻¹ * ⟨h₁, hh₁⟩ := rfl
    rw [h1, map_mul, map_inv]; rfl
  have hR : (φK ⟨h⁻¹ * h₁, hxK⟩ : G) = (φK ⟨k, hk⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)⁻¹ := by
    have h1 : (⟨h⁻¹ * h₁, hxK⟩ : K) = ⟨k, hk⟩ * (⟨k₁, hk₁⟩ : K)⁻¹ := Subtype.ext hx
    rw [h1, map_mul, map_inv]; rfl
  rw [hL, hR] at hag
  calc (φH ⟨h₁, hh₁⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)
      = (φH ⟨h, hh⟩ : G) * ((φH ⟨h, hh⟩ : G)⁻¹ * (φH ⟨h₁, hh₁⟩ : G)) * (φK ⟨k₁, hk₁⟩ : G) := by group
    _ = (φH ⟨h, hh⟩ : G) * ((φK ⟨k, hk⟩ : G) * (φK ⟨k₁, hk₁⟩ : G)⁻¹) * (φK ⟨k₁, hk₁⟩ : G) := by rw [hag]
    _ = (φH ⟨h, hh⟩ : G) * (φK ⟨k, hk⟩ : G) := by group

private lemma glue_aut_pow_eq_one {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    (hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K)
    (φH : MulAut H) (φK : MulAut K)
    (hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G))
    {m : ℕ} (hHpow : φH ^ m = 1) (hKpow : φK ^ m = 1) :
    glue_aut hprod hcomm hZHK φH φK hagree ^ m = 1 := by
  let ψ := glue_aut hprod hcomm hZHK φH φK hagree
  have hiter : ∀ (r : ℕ) (h : H) (k : K),
      (ψ ^ r) (h.1 * k.1) = ((φH ^ r) h : G) * ((φK ^ r) k : G) := by
    intro r
    induction r with
    | zero => intro h k; simp
    | succ r ih =>
      intro h k
      rw [pow_succ', MulAut.mul_apply, ih]
      rw [glue_aut_apply_mul hprod hcomm hZHK φH φK hagree ((φH ^ r) h).2 ((φK ^ r) k).2]
      simp [pow_succ', MulAut.mul_apply]
  ext g
  obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
  rw [hiter m ⟨h, hh⟩ ⟨k, hk⟩, hHpow, hKpow]
  simp

/-- Extending a non-inner order-`p` automorphism of `H` that fixes `Z(H)` pointwise to `G = H * K`. -/
private lemma extend_nonInner_left {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hprod : ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k)
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h)
    (hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K)
    {p : ℕ} (φH : MulAut H)
    (hfix : ∀ z : Subgroup.center H, (φH z.1 : G) = z.1.1)
    (hpow : φH ^ p = 1) (hni : φH ∉ (MulAut.conj (G := H)).range) :
    ∃ ψ : MulAut G, ψ ∉ (MulAut.conj (G := G)).range ∧ ψ ^ p = 1 ∧
      ∀ z : Subgroup.center G, ψ z.1 = z.1 := by
  have hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = ((1 : MulAut K) ⟨x, hxK⟩ : G) := by
    intro x hxH hxK
    have hxZ : x ∈ Subgroup.center G := mem_center_of_mem_inter hprod hcomm hxH hxK
    have hxZH : (⟨x, hxH⟩ : H) ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y.1)
    simpa using hfix ⟨⟨x, hxH⟩, hxZH⟩
  let ψ := glue_aut hprod hcomm hZHK φH 1 hagree
  refine ⟨ψ, ?_, glue_aut_pow_eq_one hprod hcomm hZHK φH 1 hagree hpow (one_pow p), ?_⟩
  · rintro ⟨g, hg⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
    apply hni
    refine ⟨⟨h, hh⟩, ?_⟩
    ext x
    have h1 : ψ x.1 = (φH x : G) := by
      have := glue_aut_apply_mul hprod hcomm hZHK φH 1 hagree x.2 K.one_mem
      simpa using this
    have h2 : ψ x.1 = (h * k) * x.1 * (h * k)⁻¹ := by
      rw [← hg]; rfl
    have h3 : (h * k) * x.1 * (h * k)⁻¹ = h * x.1 * h⁻¹ := by
      calc (h * k) * x.1 * (h * k)⁻¹ = h * (k * x.1) * k⁻¹ * h⁻¹ := by group
        _ = h * (x.1 * k) * k⁻¹ * h⁻¹ := by rw [← hcomm x.1 x.2 k hk]
        _ = h * x.1 * h⁻¹ := by group
    change (h * x.1 * h⁻¹ : G) = (φH x : G)
    rw [← h3, ← h2, h1]
  · intro z
    obtain ⟨h, hh, k, hk, hzk⟩ := hprod z.1
    have h1 : ψ z.1 = (φH ⟨h, hh⟩ : G) * k := by
      rw [hzk]; simpa using glue_aut_apply_mul hprod hcomm hZHK φH 1 hagree hh hk
    have hhZ : (⟨h, hh⟩ : H) ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro x
      apply Subtype.ext
      have hzcomm : x.1 * (h * k) = (h * k) * x.1 := hzk ▸ Subgroup.mem_center_iff.mp z.2 x.1
      have hkcomm : x.1 * k = k * x.1 := hcomm x.1 x.2 k hk
      have : (x.1 * h) * k = (h * x.1) * k := by
        calc (x.1 * h) * k = x.1 * (h * k) := mul_assoc _ _ _
          _ = (h * k) * x.1 := hzcomm
          _ = h * (k * x.1) := mul_assoc _ _ _
          _ = h * (x.1 * k) := by rw [← hkcomm]
          _ = (h * x.1) * k := (mul_assoc _ _ _).symm
      exact mul_right_cancel this
    rw [h1, hfix ⟨⟨h, hh⟩, hhZ⟩, ← hzk]

/-! ### Section 6: Normal form & explicit automorphisms on `H = ⟨a, b⟩` -/

private lemma mem_center_of_comm_gens {H : Type*} [Group H] {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) {x : H}
    (ha : a * x = x * a) (hb : b * x = x * b) : x ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro y
  have hy : y ∈ Subgroup.closure ({a, b} : Set H) := hgen ▸ Subgroup.mem_top y
  refine Subgroup.closure_induction
    (p := fun w (_ : w ∈ Subgroup.closure ({a, b} : Set H)) => w * x = x * w)
    ?_ ?_ ?_ ?_ hy
  · rintro w (rfl | rfl)
    · exact ha
    · exact hb
  · simp
  · intro w₁ w₂ _ _ ih₁ ih₂
    rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
  · intro w _ ih
    have h1 : w⁻¹ * (w * x) * w⁻¹ = w⁻¹ * (x * w) * w⁻¹ := by rw [ih]
    simpa [mul_assoc] using h1.symm

private lemma pow_orderOf_comm_mem_center_left {H : Type*} [Group H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) :
    a ^ orderOf ⁅a, b⁆ ∈ Subgroup.center H := by
  apply mem_center_of_comm_gens hgen
  · rw [← pow_succ', ← pow_succ]
  · have h1 : ⁅a ^ orderOf ⁅a, b⁆, b⁆ = 1 := by
      rw [comm_pow_left hclass2, pow_orderOf_eq_one]
    have h2 := mul_comm_swap hclass2 b (a ^ orderOf ⁅a, b⁆)
    rw [h1, mul_one] at h2; exact h2.symm

private lemma pow_orderOf_comm_mem_center_right {H : Type*} [Group H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) :
    b ^ orderOf ⁅a, b⁆ ∈ Subgroup.center H := by
  apply mem_center_of_comm_gens hgen
  · have h1 : ⁅b ^ orderOf ⁅a, b⁆, a⁆ = 1 := by
      rw [comm_pow_left hclass2, ← comm_inv_swap a b, inv_pow, pow_orderOf_eq_one, inv_one]
    have h2 := mul_comm_swap hclass2 a (b ^ orderOf ⁅a, b⁆)
    rw [h1, mul_one] at h2; exact h2.symm
  · rw [← pow_succ', ← pow_succ]

/-- Every element of `H = ⟨a, b⟩` (class 2, `q = orderOf ⁅a, b⁆ > 1`) has normal form
`a^s * b^t * z` with `s, t < q` and `z ∈ Z(H)`. -/
private lemma exists_normal_form_H {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤)
    (hq : 1 < orderOf ⁅a, b⁆) :
    ∀ x : H, ∃ s < orderOf ⁅a, b⁆, ∃ t < orderOf ⁅a, b⁆, ∃ z : Subgroup.center H,
      x = a ^ s * b ^ t * z.1 := by
  set q := orderOf ⁅a, b⁆
  have hqpos : 0 < q := by omega
  have haq : a ^ q ∈ Subgroup.center H := pow_orderOf_comm_mem_center_left hclass2 hgen
  have hbq : b ^ q ∈ Subgroup.center H := pow_orderOf_comm_mem_center_right hclass2 hgen
  let S : Set H := {x | ∃ s < q, ∃ t < q, ∃ z : Subgroup.center H, x = a ^ s * b ^ t * z.1}
  have h1S : (1 : H) ∈ S := ⟨0, hqpos, 0, hqpos, 1, by simp⟩
  have hmulS : ∀ x y : H, x ∈ S → y ∈ S → x * y ∈ S := by
    rintro _ _ ⟨s₁, hs₁, t₁, ht₁, z₁, rfl⟩ ⟨s₂, hs₂, t₂, ht₂, z₂, rfl⟩
    let qs := (s₁ + s₂) / q
    let rs := (s₁ + s₂) % q
    let qt := (t₁ + t₂) / q
    let rt := (t₁ + t₂) % q
    have hrs : rs < q := Nat.mod_lt _ hqpos
    have hrt : rt < q := Nat.mod_lt _ hqpos
    have hdiv_s : s₁ + s₂ = rs + q * qs := by
      dsimp only [rs, qs]; linarith [Nat.div_add_mod (s₁ + s₂) q]
    have hdiv_t : t₁ + t₂ = rt + q * qt := by
      dsimp only [rt, qt]; linarith [Nat.div_add_mod (t₁ + t₂) q]
    let z3 : Subgroup.center H :=
      ⟨(a ^ q) ^ qs * (b ^ q) ^ qt * ⁅b, a⁆ ^ (t₁ * s₂) * z₁.1 * z₂.1,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.pow_mem _ haq qs) (Subgroup.pow_mem _ hbq qt))
          (Subgroup.pow_mem _ (comm_mem_center hclass2 b a) _)) z₁.2) z₂.2⟩
    refine ⟨rs, hrs, rt, hrt, z3, ?_⟩
    have hz1 := Subgroup.mem_center_iff.mp z₁.2
    have hba := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (comm_mem_center hclass2 b a) (t₁ * s₂))
    have haq_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ haq qs)
    have hbq_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hbq qt)
    have hswap : b ^ t₁ * a ^ s₂ = a ^ s₂ * b ^ t₁ * ⁅b, a⁆ ^ (t₁ * s₂) :=
      mul_pow_swap hclass2 a b s₂ t₁
    calc a ^ s₁ * b ^ t₁ * z₁.1 * (a ^ s₂ * b ^ t₂ * z₂.1)
        = a ^ s₁ * b ^ t₁ * (z₁.1 * (a ^ s₂ * b ^ t₂)) * z₂.1 := by group
      _ = a ^ s₁ * b ^ t₁ * ((a ^ s₂ * b ^ t₂) * z₁.1) * z₂.1 := by rw [← hz1]
      _ = a ^ s₁ * (b ^ t₁ * a ^ s₂) * b ^ t₂ * z₁.1 * z₂.1 := by group
      _ = a ^ s₁ * (a ^ s₂ * b ^ t₁ * ⁅b, a⁆ ^ (t₁ * s₂)) * b ^ t₂ * z₁.1 * z₂.1 := by rw [hswap]
      _ = a ^ s₁ * a ^ s₂ * b ^ t₁ * (⁅b, a⁆ ^ (t₁ * s₂) * b ^ t₂) * z₁.1 * z₂.1 := by group
      _ = a ^ s₁ * a ^ s₂ * b ^ t₁ * (b ^ t₂ * ⁅b, a⁆ ^ (t₁ * s₂)) * z₁.1 * z₂.1 := by rw [← hba]
      _ = a ^ (s₁ + s₂) * b ^ (t₁ + t₂) * ⁅b, a⁆ ^ (t₁ * s₂) * z₁.1 * z₂.1 := by
            rw [pow_add, pow_add]; group
      _ = a ^ rs * (a ^ q) ^ qs * (b ^ rt * (b ^ q) ^ qt) * ⁅b, a⁆ ^ (t₁ * s₂) * z₁.1 * z₂.1 := by
            rw [hdiv_s, hdiv_t, pow_add, pow_mul, pow_add, pow_mul]
      _ = a ^ rs * ((a ^ q) ^ qs * b ^ rt) * (b ^ q) ^ qt * ⁅b, a⁆ ^ (t₁ * s₂) * z₁.1 * z₂.1 := by group
      _ = a ^ rs * (b ^ rt * (a ^ q) ^ qs) * (b ^ q) ^ qt * ⁅b, a⁆ ^ (t₁ * s₂) * z₁.1 * z₂.1 := by
            rw [← haq_c]
      _ = a ^ rs * b ^ rt * z3.1 := by dsimp only [z3]; group
  have hpowS : ∀ x ∈ S, ∀ k : ℕ, x ^ k ∈ S := by
    intro x hx k
    induction k with
    | zero => simpa using h1S
    | succ k ih => rw [pow_succ]; exact hmulS _ _ ih hx
  have hinvS : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have hpos : 0 < orderOf x := orderOf_pos x
    have hEq : x⁻¹ = x ^ (orderOf x - 1) := by
      apply mul_left_cancel (a := x)
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    rw [hEq]
    exact hpowS x hx (orderOf x - 1)
  let Sub : Subgroup H :=
    { carrier := S
      mul_mem' := fun hx hy => hmulS _ _ hx hy
      one_mem' := h1S
      inv_mem' := fun hx => hinvS _ hx }
  have htop : Sub = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨1, hq, 0, hqpos, 1, by simp⟩
    · exact ⟨0, hqpos, 1, hq, 1, by simp⟩
  intro x
  have : x ∈ Sub := htop ▸ Subgroup.mem_top x
  exact this

/-- Uniqueness of the normal form `a^s * b^t * z` (`s, t < orderOf ⁅a, b⁆`, `z ∈ Z(H)`). -/
private lemma normal_form_H_unique {H : Type*} [Group H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    {s₁ s₂ t₁ t₂ : ℕ} {z₁ z₂ : Subgroup.center H}
    (hs₁ : s₁ < orderOf ⁅a, b⁆) (hs₂ : s₂ < orderOf ⁅a, b⁆)
    (ht₁ : t₁ < orderOf ⁅a, b⁆) (ht₂ : t₂ < orderOf ⁅a, b⁆)
    (heq : a ^ s₁ * b ^ t₁ * z₁.1 = a ^ s₂ * b ^ t₂ * z₂.1) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ z₁ = z₂ := by
  have hcomm_z : ∀ (z : Subgroup.center H) (w : H), ⁅z.1, w⁆ = 1 := fun z w => by
    rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp z.2 w]; group
  have hcomm_zr : ∀ (z : Subgroup.center H) (w : H), ⁅w, z.1⁆ = 1 := fun z w => by
    rw [commutatorElement_def, Subgroup.mem_center_iff.mp z.2 w]; group
  have hcb : ∀ (s t : ℕ) (z : Subgroup.center H), ⁅a ^ s * b ^ t * z.1, b⁆ = ⁅a, b⁆ ^ s := by
    intro s t z
    rw [comm_mul_left hclass2, comm_mul_left hclass2, comm_pow_left hclass2, comm_pow_left hclass2,
        hcomm_z z b]
    have hbb : ⁅b, b⁆ = 1 := by rw [commutatorElement_def]; group
    rw [hbb, one_pow, mul_one, mul_one]
  have hca : ∀ (s t : ℕ) (z : Subgroup.center H), ⁅a, a ^ s * b ^ t * z.1⁆ = ⁅a, b⁆ ^ t := by
    intro s t z
    rw [comm_mul_right hclass2, comm_mul_right hclass2, comm_pow_right hclass2,
        comm_pow_right hclass2, hcomm_zr z a]
    have haa : ⁅a, a⁆ = 1 := by rw [commutatorElement_def]; group
    rw [haa, one_pow, one_mul, mul_one]
  have hs_eq : ⁅a, b⁆ ^ s₁ = ⁅a, b⁆ ^ s₂ := by
    rw [← hcb s₁ t₁ z₁, ← hcb s₂ t₂ z₂, heq]
  have ht_eq : ⁅a, b⁆ ^ t₁ = ⁅a, b⁆ ^ t₂ := by
    rw [← hca s₁ t₁ z₁, ← hca s₂ t₂ z₂, heq]
  have hs : s₁ = s₂ := by
    rcases le_total s₁ s₂ with hle | hle
    · have hpow : ⁅a, b⁆ ^ (s₂ - s₁) = 1 := by
        apply mul_left_cancel (a := ⁅a, b⁆ ^ s₁)
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hs_eq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      by_contra hne
      have hpos : 0 < s₂ - s₁ := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · have hpow : ⁅a, b⁆ ^ (s₁ - s₂) = 1 := by
        apply mul_left_cancel (a := ⁅a, b⁆ ^ s₂)
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, ← hs_eq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      by_contra hne
      have hpos : 0 < s₁ - s₂ := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
  have ht : t₁ = t₂ := by
    rcases le_total t₁ t₂ with hle | hle
    · have hpow : ⁅a, b⁆ ^ (t₂ - t₁) = 1 := by
        apply mul_left_cancel (a := ⁅a, b⁆ ^ t₁)
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, ht_eq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      by_contra hne
      have hpos : 0 < t₂ - t₁ := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · have hpow : ⁅a, b⁆ ^ (t₁ - t₂) = 1 := by
        apply mul_left_cancel (a := ⁅a, b⁆ ^ t₂)
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, ← ht_eq]
      have hdvd := orderOf_dvd_of_pow_eq_one hpow
      by_contra hne
      have hpos : 0 < t₁ - t₂ := by omega
      have := Nat.le_of_dvd hpos hdvd
      omega
  subst hs; subst ht
  refine ⟨rfl, rfl, Subtype.ext ?_⟩
  exact mul_left_cancel heq

/-- Automorphism constructor on `H = ⟨a, b⟩` from images `a', b'` and `φZ : MulAut Z(H)`
preserving `⁅a, b⁆`, `a^q`, and `b^q`. -/
private noncomputable def mk_H_aut {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤)
    (hq : 1 < orderOf ⁅a, b⁆)
    (a' b' : H) (φZ : MulAut (Subgroup.center H))
    (hcomm' : ⁅a', b'⁆ = (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H))
    (haq' : a' ^ orderOf ⁅a, b⁆ = (φZ ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H))
    (hbq' : b' ^ orderOf ⁅a, b⁆ = (φZ ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H)) :
    MulAut H :=
  let q := orderOf ⁅a, b⁆
  let hnf := exists_normal_form_H hclass2 hgen hq
  let f : H → H := fun x =>
    let s := Classical.choose (hnf x)
    let t := Classical.choose (Classical.choose_spec (hnf x)).2
    let z := Classical.choose (Classical.choose_spec (Classical.choose_spec (hnf x)).2).2
    a' ^ s * b' ^ t * (φZ z : H)
  have hf_nf : ∀ s < q, ∀ t < q, ∀ z : Subgroup.center H,
      f (a ^ s * b ^ t * z.1) = a' ^ s * b' ^ t * (φZ z : H) := by
    intro s hs t ht z
    dsimp only [f]
    set s0 := Classical.choose (hnf (a ^ s * b ^ t * z.1))
    have hs0 := (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).1
    set t0 := Classical.choose (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2
    have ht0 := (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).1
    set z0 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).2
    have hz0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).2
    obtain ⟨hs_eq, ht_eq, hz_eq⟩ := normal_form_H_unique hclass2 hs0 hs ht0 ht hz0.symm
    have h1 : a' ^ s0 = a' ^ s := congrArg (a' ^ ·) hs_eq
    have h2 : b' ^ t0 = b' ^ t := congrArg (b' ^ ·) ht_eq
    have h3 : (φZ z0 : H) = (φZ z : H) := congrArg (fun u => (φZ u : H)) hz_eq
    change a' ^ s0 * b' ^ t0 * (φZ z0 : H) = a' ^ s * b' ^ t * (φZ z : H)
    rw [h1, h2, h3]
  have hqpos : 0 < q := by omega
  have haq : a ^ q ∈ Subgroup.center H := pow_orderOf_comm_mem_center_left hclass2 hgen
  have hbq : b ^ q ∈ Subgroup.center H := pow_orderOf_comm_mem_center_right hclass2 hgen
  have hf_any : ∀ (s t : ℕ) (z : Subgroup.center H),
      f (a ^ s * b ^ t * z.1) = a' ^ s * b' ^ t * (φZ z : H) := by
    intro s t z
    let qs := s / q; let rs := s % q
    let qt := t / q; let rt := t % q
    have hrs : rs < q := Nat.mod_lt _ hqpos
    have hrt : rt < q := Nat.mod_lt _ hqpos
    have hds : s = rs + q * qs := by dsimp only [rs, qs]; linarith [Nat.div_add_mod s q]
    have hdt : t = rt + q * qt := by dsimp only [rt, qt]; linarith [Nat.div_add_mod t q]
    let z1 : Subgroup.center H := ⟨a ^ q, haq⟩ ^ qs * ⟨b ^ q, hbq⟩ ^ qt * z
    have hL : a ^ s * b ^ t * z.1 = a ^ rs * b ^ rt * z1.1 := by
      have haqc := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ haq qs)
      calc a ^ s * b ^ t * z.1
          = a ^ rs * (a ^ q) ^ qs * (b ^ rt * (b ^ q) ^ qt) * z.1 := by
              rw [hds, hdt, pow_add, pow_mul, pow_add, pow_mul]
        _ = a ^ rs * ((a ^ q) ^ qs * b ^ rt) * (b ^ q) ^ qt * z.1 := by group
        _ = a ^ rs * (b ^ rt * (a ^ q) ^ qs) * (b ^ q) ^ qt * z.1 := by rw [← haqc]
        _ = a ^ rs * b ^ rt * z1.1 := by dsimp only [z1]; simp [mul_assoc]
    rw [hL, hf_nf rs hrs rt hrt z1]
    have hφz1 : (φZ z1 : H) = (a' ^ q) ^ qs * (b' ^ q) ^ qt * (φZ z : H) := by
      dsimp only [z1]
      rw [map_mul, map_mul, map_pow, map_pow]
      change ((φZ ⟨a ^ q, haq⟩ : H) ^ qs) * ((φZ ⟨b ^ q, hbq⟩ : H) ^ qt) * (φZ z : H) = _
      rw [← haq', ← hbq']
    rw [hφz1]
    have haq'c : ∀ w : H, w * (a' ^ q) ^ qs = (a' ^ q) ^ qs * w := by
      have hmem : (a' ^ q) ^ qs ∈ Subgroup.center H := by
        rw [haq']; exact Subgroup.pow_mem _ (φZ ⟨a ^ q, haq⟩).2 qs
      exact Subgroup.mem_center_iff.mp hmem
    calc a' ^ rs * b' ^ rt * ((a' ^ q) ^ qs * (b' ^ q) ^ qt * (φZ z : H))
        = a' ^ rs * (b' ^ rt * (a' ^ q) ^ qs) * (b' ^ q) ^ qt * (φZ z : H) := by group
      _ = a' ^ rs * ((a' ^ q) ^ qs * b' ^ rt) * (b' ^ q) ^ qt * (φZ z : H) := by rw [haq'c]
      _ = (a' ^ rs * (a' ^ q) ^ qs) * (b' ^ rt * (b' ^ q) ^ qt) * (φZ z : H) := by group
      _ = a' ^ s * b' ^ t * (φZ z : H) := by rw [hds, hdt, pow_add, pow_mul, pow_add, pow_mul]
  let hom : H →* H :=
    { toFun := f
      map_one' := by
        have := hf_nf 0 hqpos 0 hqpos 1
        simpa using this
      map_mul' := fun x₁ x₂ => by
        obtain ⟨s₁, hs₁, t₁, ht₁, z₁, rfl⟩ := hnf x₁
        obtain ⟨s₂, hs₂, t₂, ht₂, z₂, rfl⟩ := hnf x₂
        have hz1 := Subgroup.mem_center_iff.mp z₁.2
        have hba_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (comm_mem_center hclass2 b a) (t₁ * s₂))
        have hswap := mul_pow_swap hclass2 a b s₂ t₁
        let zc : Subgroup.center H := ⟨⁅b, a⁆, comm_mem_center hclass2 b a⟩ ^ (t₁ * s₂) * z₁ * z₂
        have hmul : (a ^ s₁ * b ^ t₁ * z₁.1) * (a ^ s₂ * b ^ t₂ * z₂.1) = a ^ (s₁ + s₂) * b ^ (t₁ + t₂) * zc.1 := by
          calc a ^ s₁ * b ^ t₁ * z₁.1 * (a ^ s₂ * b ^ t₂ * z₂.1)
              = a ^ s₁ * b ^ t₁ * (z₁.1 * (a ^ s₂ * b ^ t₂)) * z₂.1 := by group
            _ = a ^ s₁ * b ^ t₁ * ((a ^ s₂ * b ^ t₂) * z₁.1) * z₂.1 := by rw [← hz1]
            _ = a ^ s₁ * (b ^ t₁ * a ^ s₂) * b ^ t₂ * z₁.1 * z₂.1 := by group
            _ = a ^ s₁ * (a ^ s₂ * b ^ t₁ * ⁅b, a⁆ ^ (t₁ * s₂)) * b ^ t₂ * z₁.1 * z₂.1 := by rw [hswap]
            _ = a ^ s₁ * a ^ s₂ * b ^ t₁ * (⁅b, a⁆ ^ (t₁ * s₂) * b ^ t₂) * z₁.1 * z₂.1 := by group
            _ = a ^ s₁ * a ^ s₂ * b ^ t₁ * (b ^ t₂ * ⁅b, a⁆ ^ (t₁ * s₂)) * z₁.1 * z₂.1 := by rw [← hba_c]
            _ = a ^ (s₁ + s₂) * b ^ (t₁ + t₂) * zc.1 := by
                  dsimp only [zc]; rw [pow_add, pow_add]; simp [mul_assoc]
        rw [hmul, hf_any (s₁ + s₂) (t₁ + t₂) zc, hf_nf s₁ hs₁ t₁ ht₁ z₁, hf_nf s₂ hs₂ t₂ ht₂ z₂]
        have hφba : (φZ ⟨⁅b, a⁆, comm_mem_center hclass2 b a⟩ : H) = ⁅b', a'⁆ := by
          have hinv : (⟨⁅b, a⁆, comm_mem_center hclass2 b a⟩ : Subgroup.center H) =
              (⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : Subgroup.center H)⁻¹ := by
            apply Subtype.ext; exact (comm_inv_swap a b).symm
          rw [hinv, map_inv]
          change (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H)⁻¹ = ⁅b', a'⁆
          rw [← hcomm', comm_inv_swap]
        have hφzc : (φZ zc : H) = ⁅b', a'⁆ ^ (t₁ * s₂) * (φZ z₁ : H) * (φZ z₂ : H) := by
          dsimp only [zc]
          rw [map_mul, map_mul, map_pow]
          change ((φZ ⟨⁅b, a⁆, comm_mem_center hclass2 b a⟩ : H) ^ (t₁ * s₂)) * (φZ z₁ : H) * (φZ z₂ : H) = _
          rw [hφba]
        rw [hφzc]
        have hφz1_c := Subgroup.mem_center_iff.mp (φZ z₁).2
        have hba'_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (comm_mem_center hclass2 b' a') (t₁ * s₂))
        have hswap' := mul_pow_swap hclass2 a' b' s₂ t₁
        calc a' ^ (s₁ + s₂) * b' ^ (t₁ + t₂) * (⁅b', a'⁆ ^ (t₁ * s₂) * (φZ z₁ : H) * (φZ z₂ : H))
            = a' ^ s₁ * a' ^ s₂ * b' ^ t₁ * (b' ^ t₂ * ⁅b', a'⁆ ^ (t₁ * s₂)) * (φZ z₁ : H) * (φZ z₂ : H) := by
                rw [pow_add, pow_add]; group
          _ = a' ^ s₁ * a' ^ s₂ * b' ^ t₁ * (⁅b', a'⁆ ^ (t₁ * s₂) * b' ^ t₂) * (φZ z₁ : H) * (φZ z₂ : H) := by
                rw [hba'_c]
          _ = a' ^ s₁ * (a' ^ s₂ * b' ^ t₁ * ⁅b', a'⁆ ^ (t₁ * s₂)) * b' ^ t₂ * (φZ z₁ : H) * (φZ z₂ : H) := by group
          _ = a' ^ s₁ * (b' ^ t₁ * a' ^ s₂) * b' ^ t₂ * (φZ z₁ : H) * (φZ z₂ : H) := by rw [← hswap']
          _ = a' ^ s₁ * b' ^ t₁ * ((a' ^ s₂ * b' ^ t₂) * (φZ z₁ : H)) * (φZ z₂ : H) := by group
          _ = a' ^ s₁ * b' ^ t₁ * ((φZ z₁ : H) * (a' ^ s₂ * b' ^ t₂)) * (φZ z₂ : H) := by rw [hφz1_c]
          _ = a' ^ s₁ * b' ^ t₁ * (φZ z₁ : H) * (a' ^ s₂ * b' ^ t₂ * (φZ z₂ : H)) := by group }
  have hinj : Function.Injective hom := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨s, hs, t, ht, z, rfl⟩ := hnf x
    change f (a ^ s * b ^ t * z.1) = 1 at hx
    rw [hf_nf s hs t ht z] at hx
    have hord' : orderOf ⁅a', b'⁆ = q := by
      rw [hcomm']
      have h1 : orderOf (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H) =
          orderOf (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩) := orderOf_submonoid _
      rw [h1, MulEquiv.orderOf_eq]
      exact (orderOf_submonoid (⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : Subgroup.center H)).symm
    have hcomm_z : ∀ (w : Subgroup.center H) (u : H), ⁅w.1, u⁆ = 1 := fun w u => by
      rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp w.2 u]; group
    have hcomm_zr : ∀ (w : Subgroup.center H) (u : H), ⁅u, w.1⁆ = 1 := fun w u => by
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp w.2 u]; group
    have hs1 : ⁅a', b'⁆ ^ s = 1 := by
      have h1 : ⁅a' ^ s * b' ^ t * (φZ z : H), b'⁆ = 1 := by rw [hx, commutatorElement_def]; group
      rw [comm_mul_left hclass2, comm_mul_left hclass2, comm_pow_left hclass2, comm_pow_left hclass2,
          hcomm_z (φZ z) b'] at h1
      have hbb : ⁅b', b'⁆ = 1 := by rw [commutatorElement_def]; group
      simpa [hbb] using h1
    have ht1 : ⁅a', b'⁆ ^ t = 1 := by
      have h1 : ⁅a', a' ^ s * b' ^ t * (φZ z : H)⁆ = 1 := by rw [hx, commutatorElement_def]; group
      rw [comm_mul_right hclass2, comm_mul_right hclass2, comm_pow_right hclass2,
          comm_pow_right hclass2, hcomm_zr (φZ z) a'] at h1
      have haa : ⁅a', a'⁆ = 1 := by rw [commutatorElement_def]; group
      simpa [haa] using h1
    have hs0 : s = 0 := by
      by_contra hne
      have hdvd := orderOf_dvd_of_pow_eq_one hs1
      rw [hord'] at hdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
    have ht0 : t = 0 := by
      by_contra hne
      have hdvd := orderOf_dvd_of_pow_eq_one ht1
      rw [hord'] at hdvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd; omega
    subst hs0; subst ht0
    simp only [pow_zero, one_mul] at hx ⊢
    have hz1 : φZ z = 1 := Subtype.ext hx
    have hz : z = 1 := φZ.injective (hz1.trans (map_one φZ).symm)
    rw [hz]; rfl
  MulEquiv.ofBijective hom ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma mk_H_aut_apply_nf {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (hq : 1 < orderOf ⁅a, b⁆)
    (a' b' : H) (φZ : MulAut (Subgroup.center H))
    (hcomm' : ⁅a', b'⁆ = (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H))
    (haq' : a' ^ orderOf ⁅a, b⁆ = (φZ ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H))
    (hbq' : b' ^ orderOf ⁅a, b⁆ = (φZ ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H))
    (s : ℕ) (hs : s < orderOf ⁅a, b⁆) (t : ℕ) (ht : t < orderOf ⁅a, b⁆) (z : Subgroup.center H) :
    mk_H_aut hclass2 hgen hq a' b' φZ hcomm' haq' hbq' (a ^ s * b ^ t * z.1) =
      a' ^ s * b' ^ t * (φZ z : H) := by
  change a' ^ _ * b' ^ _ * (φZ _ : H) = a' ^ s * b' ^ t * (φZ z : H)
  set hnf := exists_normal_form_H hclass2 hgen hq
  set s0 := Classical.choose (hnf (a ^ s * b ^ t * z.1))
  have hs0 := (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).1
  set t0 := Classical.choose (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2
  have ht0 := (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).1
  set z0 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).2
  have hz0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hnf (a ^ s * b ^ t * z.1))).2).2
  obtain ⟨hs_eq, ht_eq, hz_eq⟩ := normal_form_H_unique hclass2 hs0 hs ht0 ht hz0.symm
  have h1 : a' ^ s0 = a' ^ s := congrArg (a' ^ ·) hs_eq
  have h2 : b' ^ t0 = b' ^ t := congrArg (b' ^ ·) ht_eq
  have h3 : (φZ z0 : H) = (φZ z : H) := congrArg (fun u => (φZ u : H)) hz_eq
  change a' ^ s0 * b' ^ t0 * (φZ z0 : H) = a' ^ s * b' ^ t * (φZ z : H)
  rw [h1, h2, h3]

private lemma mk_H_aut_a {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (hq : 1 < orderOf ⁅a, b⁆)
    (a' b' : H) (φZ : MulAut (Subgroup.center H))
    (hcomm' : ⁅a', b'⁆ = (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H))
    (haq' : a' ^ orderOf ⁅a, b⁆ = (φZ ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H))
    (hbq' : b' ^ orderOf ⁅a, b⁆ = (φZ ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H)) :
    mk_H_aut hclass2 hgen hq a' b' φZ hcomm' haq' hbq' a = a' := by
  have := mk_H_aut_apply_nf hclass2 hgen hq a' b' φZ hcomm' haq' hbq' 1 hq 0 (by omega) 1
  simpa using this

private lemma mk_H_aut_b {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (hq : 1 < orderOf ⁅a, b⁆)
    (a' b' : H) (φZ : MulAut (Subgroup.center H))
    (hcomm' : ⁅a', b'⁆ = (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H))
    (haq' : a' ^ orderOf ⁅a, b⁆ = (φZ ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H))
    (hbq' : b' ^ orderOf ⁅a, b⁆ = (φZ ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H)) :
    mk_H_aut hclass2 hgen hq a' b' φZ hcomm' haq' hbq' b = b' := by
  have := mk_H_aut_apply_nf hclass2 hgen hq a' b' φZ hcomm' haq' hbq' 0 (by omega) 1 hq 1
  simpa using this

private lemma mk_H_aut_center {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (hq : 1 < orderOf ⁅a, b⁆)
    (a' b' : H) (φZ : MulAut (Subgroup.center H))
    (hcomm' : ⁅a', b'⁆ = (φZ ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H))
    (haq' : a' ^ orderOf ⁅a, b⁆ = (φZ ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H))
    (hbq' : b' ^ orderOf ⁅a, b⁆ = (φZ ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H))
    (z : Subgroup.center H) :
    mk_H_aut hclass2 hgen hq a' b' φZ hcomm' haq' hbq' z.1 = (φZ z : H) := by
  have := mk_H_aut_apply_nf hclass2 hgen hq a' b' φZ hcomm' haq' hbq' 0 (by omega) 0 (by omega) z
  simpa using this

/-- Two automorphisms of `H = ⟨a, b⟩` that agree on `a` and `b` are equal. -/
private lemma aut_eq_of_eq_on_gens {H : Type*} [Group H] {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) {φ ψ : MulAut H}
    (ha : φ a = ψ a) (hb : φ b = ψ b) : φ = ψ := by
  ext x
  have hx : x ∈ Subgroup.closure ({a, b} : Set H) := hgen ▸ Subgroup.mem_top x
  refine Subgroup.closure_induction
    (p := fun w (_ : w ∈ Subgroup.closure ({a, b} : Set H)) => φ w = ψ w) ?_ ?_ ?_ ?_ hx
  · rintro w (rfl | rfl)
    · exact ha
    · exact hb
  · simp
  · intro w₁ w₂ _ _ ih₁ ih₂; rw [map_mul, map_mul, ih₁, ih₂]
  · intro w _ ih; rw [map_inv, map_inv, ih]

/-- Shear automorphism `a ↦ a * c^(p^(n-1)), c ↦ c` when `c^(p^n) = 1`, `orderOf ⁅a, c⁆ = p^n`,
and either `p ≠ 2` or `2 ≤ n`. -/
private lemma shear_aut_of_pow_eq_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcond : p ≠ 2 ∨ 2 ≤ n) {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a c : H}
    (hgen : Subgroup.closure ({a, c} : Set H) = ⊤)
    (hord : orderOf ⁅a, c⁆ = p ^ n) (hcq : c ^ (p ^ n) = 1) :
    ∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ p = 1 ∧
      ∀ z : Subgroup.center H, φ z.1 = z.1 := by
  set q := p ^ n
  have hq : 1 < orderOf ⁅a, c⁆ := by
    rw [hord]; exact one_lt_pow₀ hp.one_lt (by omega)
  let s := p ^ (n - 1)
  have hsp : s * p = q := by
    dsimp only [s, q]; rw [← pow_succ, Nat.sub_add_cancel hn]
  have hcomm' : ⁅a * c ^ s, c⁆ = ((1 : MulAut (Subgroup.center H)) ⟨⁅a, c⁆, comm_mem_center hclass2 a c⟩ : H) := by
    rw [comm_mul_left hclass2, comm_pow_left hclass2]
    have hcc : ⁅c, c⁆ = 1 := by rw [commutatorElement_def]; group
    simp [hcc]
  have haq' : (a * c ^ s) ^ orderOf ⁅a, c⁆ =
      ((1 : MulAut (Subgroup.center H)) ⟨a ^ orderOf ⁅a, c⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H) := by
    change (a * c ^ s) ^ orderOf ⁅a, c⁆ = a ^ orderOf ⁅a, c⁆
    rw [mul_pow_class2 hclass2, hord]
    have hcsq : (c ^ s) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hcq, one_pow]
    have hcomm_pow : ⁅c ^ s, a⁆ ^ (q * (q - 1) / 2) = 1 := by
      rw [comm_pow_left hclass2, ← pow_mul]
      have hdvd : q ∣ s * (q * (q - 1) / 2) := by
        rcases hcond with hp2 | hn2
        · have hodd : Odd q := (hp.odd_of_ne_two hp2).pow
          obtain ⟨k, hk⟩ := hodd
          have hdiv : q * (q - 1) / 2 = q * k := by
            have h1 : q - 1 = 2 * k := by omega
            rw [h1, ← mul_assoc, mul_comm q 2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
          rw [hdiv]; exact ⟨s * k, by ring⟩
        · rcases eq_or_ne p 2 with rfl | hp2
          · have h2s : 2 ∣ s := by
              dsimp only [s]; exact dvd_pow_self 2 (by omega)
            obtain ⟨k, hk⟩ := h2s
            have h2q : 2 ∣ q := dvd_pow_self 2 (by omega)
            obtain ⟨m, hm⟩ := h2q
            have hdiv : q * (q - 1) / 2 = m * (q - 1) := by
              rw [hm, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
            rw [hdiv, hk]
            exact ⟨k * (q - 1), by rw [hm]; ring⟩
          · have hodd : Odd q := (hp.odd_of_ne_two hp2).pow
            obtain ⟨k, hk⟩ := hodd
            have hdiv : q * (q - 1) / 2 = q * k := by
              have h1 : q - 1 = 2 * k := by omega
              rw [h1, ← mul_assoc, mul_comm q 2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
            rw [hdiv]; exact ⟨s * k, by ring⟩
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, pow_mul, ← comm_inv_swap a c, inv_pow, ← hord, pow_orderOf_eq_one, inv_one, one_pow]
    rw [hcsq, mul_one, hcomm_pow, mul_one]
  have hcq' : c ^ orderOf ⁅a, c⁆ =
      ((1 : MulAut (Subgroup.center H)) ⟨c ^ orderOf ⁅a, c⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H) := rfl
  let φ := mk_H_aut hclass2 hgen hq (a * c ^ s) c 1 hcomm' haq' hcq'
  have hφa : φ a = a * c ^ s := mk_H_aut_a hclass2 hgen hq (a * c ^ s) c 1 hcomm' haq' hcq'
  have hφc : φ c = c := mk_H_aut_b hclass2 hgen hq (a * c ^ s) c 1 hcomm' haq' hcq'
  have hφz : ∀ z : Subgroup.center H, φ z.1 = z.1 := fun z =>
    mk_H_aut_center hclass2 hgen hq (a * c ^ s) c 1 hcomm' haq' hcq' z
  have hpow : φ ^ p = 1 := by
    apply aut_eq_of_eq_on_gens hgen
    · have hiter : ∀ k : ℕ, (φ ^ k) a = a * c ^ (s * k) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', MulAut.mul_apply, ih, map_mul, hφa, map_pow, hφc, mul_assoc,
              ← pow_add, add_comm s (s * k), mul_add, mul_one]
      rw [hiter p, hsp, hcq, mul_one]; rfl
    · have hiter : ∀ k : ℕ, (φ ^ k) c = c := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, hφc]
      exact hiter p
  have hni : φ ∉ (MulAut.conj (G := H)).range := by
    rintro ⟨h, hh⟩
    have hha : h * a * h⁻¹ = a * c ^ s := by
      have : MulAut.conj h a = φ a := by rw [hh]
      simpa [hφa] using this
    have hcs_comm : c ^ s = ⁅h, a⁆ := by
      have h1 : a⁻¹ * (h * a * h⁻¹) = c ^ s := by rw [hha]; group
      have h2 : h * a * h⁻¹ = a * ⁅h, a⁆ := by
        have := mul_comm_swap hclass2 a h
        calc h * a * h⁻¹ = (a * h * ⁅h, a⁆) * h⁻¹ := by rw [this]
          _ = a * (h * ⁅h, a⁆) * h⁻¹ := by group
          _ = a * (⁅h, a⁆ * h) * h⁻¹ := by rw [comm_commute_left hclass2 h a h]
          _ = a * ⁅h, a⁆ := by group
      rw [h2] at h1; simpa [mul_assoc] using h1.symm
    have hcsZ : c ^ s ∈ Subgroup.center H := hcs_comm ▸ comm_mem_center hclass2 h a
    have hcomm1 : ⁅a, c ^ s⁆ = 1 := by
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp hcsZ a]; group
    rw [comm_pow_right hclass2] at hcomm1
    have hdvd := orderOf_dvd_of_pow_eq_one hcomm1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : s < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  exact ⟨φ, hni, hpow, hφz⟩

/-- In a finite cyclic `p`-group `Z`, for any two elements `u, v`, one is a natural power of the other. -/
private lemma isPGroup_orderOf_eq_pow {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    (hG : IsPGroup p G) (x : G) : ∃ m : ℕ, orderOf x = p ^ m := by
  obtain ⟨k, hk⟩ := hG x
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk)
  exact ⟨m, hm⟩

private lemma isCyclic_of_injective_hom {A B : Type*} [Group A] [Group B] [IsCyclic B]
    (f : A →* B) (hf : Function.Injective f) : IsCyclic A := by
  haveI : IsCyclic f.range := Subgroup.isCyclic _
  obtain ⟨⟨b, ⟨a0, ha0⟩⟩, hb⟩ := ‹IsCyclic f.range›
  refine ⟨a0, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hb ⟨f a, ⟨a, rfl⟩⟩
  refine ⟨k, hf ?_⟩
  have h1 : (⟨b, ⟨a0, ha0⟩⟩ : f.range) ^ k = ⟨f a, ⟨a, rfl⟩⟩ := hk
  have h2 : b ^ k = f a := congrArg Subtype.val h1
  rw [map_zpow, ha0, h2]

private lemma exists_pow_eq_or_swap_of_cyclic_pgroup {p : ℕ} (hp : p.Prime)
    {Z : Type*} [CommGroup Z] [Finite Z] (hZp : IsPGroup p Z) (hcyc : IsCyclic Z)
    (u v : Z) : (∃ i : ℕ, v = u ^ i) ∨ (∃ i : ℕ, u = v ^ i) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmem : ∀ x y : Z, orderOf y ≤ orderOf x → ∃ i : ℕ, y = x ^ i := by
    intro x y hle
    obtain ⟨g, hg⟩ := hcyc
    obtain ⟨rx, hrx⟩ := isPGroup_orderOf_eq_pow hp hZp x
    obtain ⟨ry, hry⟩ := isPGroup_orderOf_eq_pow hp hZp y
    have hry_le : ry ≤ rx := by
      rw [hrx, hry] at hle
      by_contra hgt; push Not at hgt
      exact (Nat.pow_lt_pow_right hp.one_lt hgt).not_ge hle
    have hy_pow : y ^ (p ^ rx) = 1 := by
      have hdvd : orderOf y ∣ p ^ rx := by rw [hry]; exact pow_dvd_pow p hry_le
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    -- S = {z : Z | z ^ (p^rx) = 1} has card ≤ p^rx since Z = ⟨g⟩
    let S : Subgroup Z :=
      { carrier := {z | z ^ (p ^ rx) = 1}
        mul_mem' := fun {a b} ha hb => by
          change a ^ (p ^ rx) = 1 at ha; change b ^ (p ^ rx) = 1 at hb
          change (a * b) ^ (p ^ rx) = 1; rw [mul_pow, ha, hb, one_mul]
        one_mem' := one_pow _
        inv_mem' := fun {a} ha => by
          change a ^ (p ^ rx) = 1 at ha
          change a⁻¹ ^ (p ^ rx) = 1; rw [inv_pow, ha, inv_one] }
    have hsub : Subgroup.zpowers x ≤ S := by
      rintro _ ⟨k, rfl⟩
      change (x ^ k) ^ (p ^ rx) = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hrx,
          pow_orderOf_eq_one, one_zpow]
    have hcard_x : Nat.card (Subgroup.zpowers x) = p ^ rx := by
      rw [Nat.card_zpowers, hrx]
    -- Every z ∈ S is a power of g, and in ⟨g⟩ of order p^m, S ≤ zpowers (g ^ p^(m - rx))
    obtain ⟨m, hm⟩ := isPGroup_orderOf_eq_pow hp hZp g
    have hrx_le_m : rx ≤ m := by
      have h1 : orderOf x ∣ orderOf g := by
        have htop : Subgroup.zpowers g = ⊤ := by
          ext z; simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]; exact hg z
        have hcardG : Nat.card Z = orderOf g := by
          rw [← Subgroup.card_top, ← htop, Nat.card_zpowers]
        rw [← hcardG]; exact orderOf_dvd_natCard x
      rw [hrx, hm] at h1
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
    let T := Subgroup.zpowers (g ^ (p ^ (m - rx)))
    have hST : S ≤ T := by
      intro z hz
      obtain ⟨k, rfl⟩ := hg z
      change (g ^ k) ^ (p ^ rx) = 1 at hz
      have h1 : g ^ (k * (p ^ rx : ℤ)) = 1 := by
        rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]; exact hz
      have hdvd : (orderOf g : ℤ) ∣ k * (p ^ rx : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [hm, Nat.cast_pow] at hdvd
      have hsplit : ((p : ℤ) ^ m) = ((p : ℤ) ^ (m - rx)) * ((p : ℤ) ^ rx) := by
        rw [← pow_add, Nat.sub_add_cancel hrx_le_m]
      rw [hsplit] at hdvd
      have hdvd' : (p ^ (m - rx) : ℤ) ∣ k := by
        have hpos : (0 : ℤ) < (p : ℤ) ^ rx := pow_pos (Int.natCast_pos.mpr hp.pos) rx
        exact (mul_dvd_mul_iff_right hpos.ne').mp hdvd
      obtain ⟨q, hq⟩ := hdvd'
      refine ⟨q, ?_⟩
      change (g ^ (p ^ (m - rx))) ^ q = g ^ k
      rw [← zpow_natCast, ← zpow_mul, Nat.cast_pow, ← hq]
    have hcardT : Nat.card T ≤ p ^ rx := by
      rw [Nat.card_zpowers]
      have hpowT : (g ^ (p ^ (m - rx))) ^ (p ^ rx) = 1 := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrx_le_m, ← hm, pow_orderOf_eq_one]
      exact Nat.le_of_dvd (pow_pos hp.pos _) (orderOf_dvd_of_pow_eq_one hpowT)
    have hcardS : Nat.card S ≤ p ^ rx := (Subgroup.card_le_of_le hST).trans hcardT
    have hEqSub : Subgroup.zpowers x = S := by
      apply Subgroup.eq_of_le_of_card_ge hsub
      omega
    have hy_mem : y ∈ Subgroup.zpowers x := hEqSub ▸ hy_pow
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
    have hpos : 0 < orderOf x := orderOf_pos x
    let r : ℤ := k % (orderOf x : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by positivity)
    refine ⟨r.toNat, ?_⟩
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    rw [← zpow_natCast, hr_eq, ← hk]
    exact (zpow_mod_orderOf x k).symm
  rcases le_total (orderOf v) (orderOf u) with hle | hle
  · exact Or.inl (hmem u v hle)
  · exact Or.inr (hmem v u hle)

/-! ### Section 7: The three cases (odd `p`, `p = 2` with `n ≥ 2`, `p = 2` with `n = 1`) & main theorem -/

private lemma closure_pair_replace {H : Type*} [Group H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (i : ℤ) :
    Subgroup.closure ({a, a ^ (-i) * b} : Set H) = ⊤ ∧ ⁅a, a ^ (-i) * b⁆ = ⁅a, b⁆ := by
  constructor
  · refine le_antisymm le_top ?_
    rw [← hgen, Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [hx]; exact Subgroup.subset_closure (Set.mem_insert a _)
    · rw [Set.mem_singleton_iff] at hx; rw [hx]
      have hmem : a ^ i * (a ^ (-i) * b) ∈ Subgroup.closure ({a, a ^ (-i) * b} : Set H) :=
        Subgroup.mul_mem _
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert a _)) i)
          (Subgroup.subset_closure (Set.mem_insert_of_mem a (Set.mem_singleton (a ^ (-i) * b))))
      have hb : a ^ i * (a ^ (-i) * b) = b := by group
      exact Eq.subst (motive := fun w => w ∈ Subgroup.closure ({a, a ^ (-i) * b} : Set H)) hb hmem
  · rw [comm_mul_right hclass2, comm_zpow_right hclass2]
    have haa : ⁅a, a⁆ = 1 := by rw [commutatorElement_def]; group
    rw [haa, one_zpow, one_mul]

private lemma unique_involution_cyclic_two {Z : Type*} [CommGroup Z] [Finite Z]
    (hZ2 : IsPGroup 2 Z) (hcyc : IsCyclic Z) {x y : Z}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  have hpow : ∀ u v : Z, orderOf u = 2 → orderOf v = 2 → (∃ i : ℕ, v = u ^ i) → u = v := by
    rintro u v hu hv ⟨i, rfl⟩
    have hu2 : u ^ 2 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
    have hmod : u ^ i = u ^ (i % 2) := by
      conv_lhs => rw [← Nat.div_add_mod i 2, pow_add, pow_mul, hu2, one_pow, one_mul]
    have hlt : i % 2 < 2 := Nat.mod_lt i (by decide)
    interval_cases h : i % 2
    · simp only [pow_zero] at hmod; rw [hmod, orderOf_one] at hv; omega
    · simp only [pow_one] at hmod; exact hmod.symm
  rcases exists_pow_eq_or_swap_of_cyclic_pgroup Nat.prime_two hZ2 hcyc x y with h | h
  · exact hpow x y hx hy h
  · exact (hpow y x hy hx h).symm

/-- Swap automorphism `a ↦ b, b ↦ a` when `orderOf ⁅a, b⁆ = 2` and `a^2 = b^2`. -/
private lemma swap_aut_two {H : Type*} [Group H] [Finite H]
    (hclass2 : commutator H ≤ Subgroup.center H) {a b : H}
    (hgen : Subgroup.closure ({a, b} : Set H) = ⊤)
    (hord : orderOf ⁅a, b⁆ = 2) (hsq : a ^ 2 = b ^ 2) :
    ∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ 2 = 1 ∧
      ∀ z : Subgroup.center H, φ z.1 = z.1 := by
  have hq : 1 < orderOf ⁅a, b⁆ := by omega
  have hcomm_inv : ⁅b, a⁆ = ⁅a, b⁆ := by
    rw [← comm_inv_swap]
    apply mul_left_cancel (a := ⁅a, b⁆)
    rw [mul_inv_cancel, ← sq, ← hord, pow_orderOf_eq_one]
  have hcomm' : ⁅b, a⁆ = ((1 : MulAut (Subgroup.center H)) ⟨⁅a, b⁆, comm_mem_center hclass2 a b⟩ : H) :=
    hcomm_inv
  have haq' : b ^ orderOf ⁅a, b⁆ =
      ((1 : MulAut (Subgroup.center H)) ⟨a ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_left hclass2 hgen⟩ : H) := by
    change b ^ orderOf ⁅a, b⁆ = a ^ orderOf ⁅a, b⁆; rw [hord, hsq]
  have hbq' : a ^ orderOf ⁅a, b⁆ =
      ((1 : MulAut (Subgroup.center H)) ⟨b ^ orderOf ⁅a, b⁆, pow_orderOf_comm_mem_center_right hclass2 hgen⟩ : H) := by
    change a ^ orderOf ⁅a, b⁆ = b ^ orderOf ⁅a, b⁆; rw [hord, hsq]
  let φ := mk_H_aut hclass2 hgen hq b a 1 hcomm' haq' hbq'
  have hφa : φ a = b := mk_H_aut_a hclass2 hgen hq b a 1 hcomm' haq' hbq'
  have hφb : φ b = a := mk_H_aut_b hclass2 hgen hq b a 1 hcomm' haq' hbq'
  have hφz : ∀ z : Subgroup.center H, φ z.1 = z.1 := fun z =>
    mk_H_aut_center hclass2 hgen hq b a 1 hcomm' haq' hbq' z
  have hpow : φ ^ 2 = 1 := by
    apply aut_eq_of_eq_on_gens hgen
    · rw [sq, MulAut.mul_apply, hφa, hφb]; rfl
    · rw [sq, MulAut.mul_apply, hφb, hφa]; rfl
  have hni : φ ∉ (MulAut.conj (G := H)).range := by
    rintro ⟨h, hh⟩
    have hha : h * a * h⁻¹ = b := by
      have : MulAut.conj h a = φ a := by rw [hh]
      simpa [hφa] using this
    have hab : a⁻¹ * b = ⁅h, a⁆ := by
      have h1 : a⁻¹ * (h * a * h⁻¹) = a⁻¹ * b := by rw [hha]
      have h2 : h * a * h⁻¹ = a * ⁅h, a⁆ := by
        have := mul_comm_swap hclass2 a h
        calc h * a * h⁻¹ = (a * h * ⁅h, a⁆) * h⁻¹ := by rw [this]
          _ = a * (h * ⁅h, a⁆) * h⁻¹ := by group
          _ = a * (⁅h, a⁆ * h) * h⁻¹ := by rw [comm_commute_left hclass2 h a h]
          _ = a * ⁅h, a⁆ := by group
      rw [h2] at h1; simpa [mul_assoc] using h1.symm
    have hZ : a⁻¹ * b ∈ Subgroup.center H := hab ▸ comm_mem_center hclass2 h a
    have h1 : ⁅a, a⁻¹ * b⁆ = 1 := by
      rw [commutatorElement_def, Subgroup.mem_center_iff.mp hZ a]; group
    rw [comm_mul_right hclass2, comm_inv_right hclass2] at h1
    have haa : ⁅a, a⁆ = 1 := by rw [commutatorElement_def]; group
    rw [haa, inv_one, one_mul] at h1
    rw [h1, orderOf_one] at hord; omega
  exact ⟨φ, hni, hpow, hφz⟩

/-- Cases A and B on `H = ⟨a, b⟩`: odd `p`, or `p = 2` with `n ≥ 2`. -/
private lemma abdollahi_H_odd_or_ge_two {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hcond : p ≠ 2 ∨ 2 ≤ n) {H : Type*} [Group H] [Finite H] (hHp : IsPGroup p H)
    (hclass2 : commutator H ≤ Subgroup.center H) (hZcyc : IsCyclic (Subgroup.center H))
    {a b : H} (hgen : Subgroup.closure ({a, b} : Set H) = ⊤)
    (hord : orderOf ⁅a, b⁆ = p ^ n) :
    ∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ p = 1 ∧
      ∀ z : Subgroup.center H, φ z.1 = z.1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : CommGroup ↥(Subgroup.center H) :=
    { (inferInstance : Group ↥(Subgroup.center H)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp x.2 y.1).symm }
  have hmain : ∀ (x y : H), Subgroup.closure ({x, y} : Set H) = ⊤ → orderOf ⁅x, y⁆ = p ^ n →
      ∀ i : ℕ, y ^ (p ^ n) = (x ^ (p ^ n)) ^ i →
      ∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ p = 1 ∧
        ∀ z : Subgroup.center H, φ z.1 = z.1 := by
    intro x y hxy hord_xy i hi
    set q := p ^ n
    let c : H := x ^ (-(i : ℤ)) * y
    obtain ⟨hxc, hcomm_xc⟩ := closure_pair_replace hclass2 hxy (i : ℤ)
    have hord_xc : orderOf ⁅x, c⁆ = q := by rw [hcomm_xc, hord_xy]
    have hcq_calc : c ^ q = ⁅x, y⁆ ^ (i * (q * (q - 1) / 2)) := by
      dsimp only [c]
      rw [mul_pow_class2 hclass2]
      have h1 : (x ^ (-(i : ℤ))) ^ q * y ^ q = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hi,
            ← zpow_natCast (x ^ q) i, ← zpow_add, neg_add_cancel, zpow_zero]
      have h2 : ⁅y, x ^ (-(i : ℤ))⁆ = ⁅x, y⁆ ^ i := by
        rw [comm_zpow_right hclass2, ← comm_inv_swap x y, inv_zpow', neg_neg, zpow_natCast]
      rw [h1, one_mul, h2, ← pow_mul]
    by_cases hdvd_q : q ∣ i * (q * (q - 1) / 2)
    · have hcq1 : c ^ q = 1 := by
        obtain ⟨m, hm⟩ := hdvd_q
        rw [hcq_calc, hm, pow_mul, ← hord_xy, pow_orderOf_eq_one, one_pow]
      exact shear_aut_of_pow_eq_one hp hn hcond hclass2 hxc hord_xc hcq1
    · have hp2 : p = 2 := by
        by_contra hne2
        apply hdvd_q
        have hodd : Odd q := (hp.odd_of_ne_two hne2).pow
        obtain ⟨k, hk⟩ := hodd
        have hdiv : q * (q - 1) / 2 = q * k := by
          have h1 : q - 1 = 2 * k := by omega
          rw [h1, ← mul_assoc, mul_comm q 2, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
        rw [hdiv]; exact ⟨i * k, by ring⟩
      subst hp2
      have hn2 : 2 ≤ n := hcond.resolve_left (by decide)
      have h2q : q = 2 * 2 ^ (n - 1) := by
        dsimp only [q]; rw [← pow_succ', Nat.sub_add_cancel hn]
      have hdiv_q : q * (q - 1) / 2 = 2 ^ (n - 1) * (q - 1) := by
        rw [h2q, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hi_odd : ¬ 2 ∣ i := by
        intro ⟨k, hk⟩
        apply hdvd_q
        rw [hdiv_q, hk]
        exact ⟨k * (q - 1), by rw [h2q]; ring⟩
      have hcq_eq : c ^ q = ⁅x, c⁆ ^ (2 ^ (n - 1)) := by
        rw [hcq_calc, hcomm_xc, hdiv_q]
        have hodd_prod : Odd (i * (q - 1)) := by
          have hi_o : Odd i := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hi_odd ⟨k, by omega⟩)
          have hq1_o : Odd (q - 1) := by
            refine ⟨2 ^ (n - 1) - 1, ?_⟩
            have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          exact hi_o.mul hq1_o
        obtain ⟨t, ht⟩ := hodd_prod
        have hexp : i * (2 ^ (n - 1) * (q - 1)) = q * t + 2 ^ (n - 1) := by
          calc i * (2 ^ (n - 1) * (q - 1)) = (i * (q - 1)) * 2 ^ (n - 1) := by ring
            _ = (2 * t + 1) * 2 ^ (n - 1) := by rw [ht]
            _ = (2 * 2 ^ (n - 1)) * t + 2 ^ (n - 1) := by ring
            _ = q * t + 2 ^ (n - 1) := by rw [← h2q]
        rw [hexp, pow_add, pow_mul, ← hord_xy, pow_orderOf_eq_one, one_pow, one_mul]
      have hxqZ : x ^ q ∈ Subgroup.center H := by
        rw [← hord_xc]; exact pow_orderOf_comm_mem_center_left hclass2 hxc
      have hcqZ : c ^ q ∈ Subgroup.center H := by
        rw [← hord_xc]; exact pow_orderOf_comm_mem_center_right hclass2 hxc
      let uZ : Subgroup.center H := ⟨x ^ q, hxqZ⟩
      let vZ : Subgroup.center H := ⟨c ^ q, hcqZ⟩
      have hZp : IsPGroup 2 (Subgroup.center H) := hHp.to_subgroup (Subgroup.center H)
      have hvZ_ord : orderOf vZ = 2 := by
        have h1 : orderOf vZ = orderOf (c ^ q) := (orderOf_submonoid vZ).symm
        rw [h1, hcq_eq, orderOf_pow, hord_xc]
        have hdvd : 2 ^ (n - 1) ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
        rw [Nat.gcd_eq_right hdvd, h2q, Nat.mul_div_cancel 2 (pow_pos (by decide : 0 < 2) (n - 1))]
      obtain ⟨m, hm⟩ := isPGroup_orderOf_eq_pow Nat.prime_two hZp uZ
      rcases eq_or_ne m 0 with rfl | hm0
      · have hxq1 : x ^ q = 1 := by
          have hu1 : uZ = 1 := orderOf_eq_one_iff.mp (by simpa using hm)
          exact congrArg Subtype.val hu1
        have hcx : Subgroup.closure ({c, x} : Set H) = ⊤ := by
          rw [Set.pair_comm]; exact hxc
        have hord_cx : orderOf ⁅c, x⁆ = 2 ^ n := by
          rw [← comm_inv_swap x c, orderOf_inv, hord_xc]
        exact shear_aut_of_pow_eq_one Nat.prime_two hn (Or.inr hn2) hclass2 hcx hord_cx hxq1
      · rcases eq_or_ne m 1 with rfl | hm1
        · have huv : uZ = vZ := unique_involution_cyclic_two hZp hZcyc (by simpa using hm) hvZ_ord
          have hxq_eq : x ^ q = c ^ q := congrArg Subtype.val huv
          set s := 2 ^ (n - 1)
          have hs_even : 2 ∣ s := dvd_pow_self 2 (by omega)
          let e : H := x ^ s * c ^ s
          have hcomm_s_sq : ⁅c, x⁆ ^ (s * s) = 1 := by
            have hdvd : q ∣ s * s := by
              obtain ⟨k, hk⟩ := hs_even
              exact ⟨k, by rw [h2q, hk]; ring⟩
            obtain ⟨k, hk⟩ := hdvd
            rw [hk, pow_mul, ← comm_inv_swap x c, inv_pow, ← hord_xc, pow_orderOf_eq_one, inv_one, one_pow]
          have he2 : e ^ 2 = 1 := by
            dsimp only [e]
            rw [mul_pow_class2 hclass2]
            have h1 : (x ^ s) ^ 2 = x ^ q := by rw [← pow_mul, mul_comm s 2, ← h2q]
            have h2 : (c ^ s) ^ 2 = c ^ q := by rw [← pow_mul, mul_comm s 2, ← h2q]
            have h3 : x ^ q * c ^ q = 1 := by
              rw [hxq_eq, ← sq]
              have : vZ ^ 2 = 1 := by rw [← hvZ_ord, pow_orderOf_eq_one]
              exact congrArg Subtype.val this
            have h4 : ⁅c ^ s, x ^ s⁆ ^ (2 * (2 - 1) / 2) = 1 := by
              simp only [Nat.reduceSub, mul_one, Nat.reduceDiv, pow_one]
              rw [comm_pow_left hclass2, comm_pow_right hclass2, ← pow_mul, hcomm_s_sq]
            rw [h1, h2, h3, h4, one_mul]
          have he_inv_comm : ⁅x, c⁆ ^ s = ⁅c, x⁆ ^ s := by
            rw [← comm_inv_swap x c, inv_pow]
            apply mul_left_cancel (a := ⁅x, c⁆ ^ s)
            rw [mul_inv_cancel, ← pow_add, ← two_mul, ← h2q, ← hord_xc, pow_orderOf_eq_one]
          have hxe : ⁅x, e⁆ = ⁅x, c⁆ ^ s := by
            dsimp only [e]
            rw [comm_mul_right hclass2, comm_pow_right hclass2, comm_pow_right hclass2]
            have hxx : ⁅x, x⁆ = 1 := by rw [commutatorElement_def]; group
            rw [hxx, one_pow, one_mul]
          have hce : ⁅c, e⁆ = ⁅x, c⁆ ^ s := by
            dsimp only [e]
            rw [comm_mul_right hclass2, comm_pow_right hclass2, comm_pow_right hclass2]
            have hcc : ⁅c, c⁆ = 1 := by rw [commutatorElement_def]; group
            rw [hcc, one_pow, mul_one, ← he_inv_comm]
          have he_x : ⁅e, x⁆ = ⁅x, c⁆ ^ s := by
            rw [← comm_inv_swap x e, hxe]
            apply mul_left_cancel (a := ⁅x, c⁆ ^ s)
            rw [mul_inv_cancel, ← pow_add, ← two_mul, ← h2q, ← hord_xc, pow_orderOf_eq_one]
          have he_c : ⁅e, c⁆ = ⁅x, c⁆ ^ s := by
            rw [← comm_inv_swap c e, hce]
            apply mul_left_cancel (a := ⁅x, c⁆ ^ s)
            rw [mul_inv_cancel, ← pow_add, ← two_mul, ← h2q, ← hord_xc, pow_orderOf_eq_one]
          have hq_lt : 1 < orderOf ⁅x, c⁆ := by rw [hord_xc]; exact one_lt_pow₀ (by decide) (by omega)
          have hcomm' : ⁅x * e, c * e⁆ = ((1 : MulAut (Subgroup.center H)) ⟨⁅x, c⁆, comm_mem_center hclass2 x c⟩ : H) := by
            change ⁅x * e, c * e⁆ = ⁅x, c⁆
            rw [comm_mul_left hclass2 x e (c * e), comm_mul_right hclass2 x c e,
                comm_mul_right hclass2 e c e, hxe, he_c]
            have hee : ⁅e, e⁆ = 1 := by rw [commutatorElement_def]; group
            rw [hee, mul_one, mul_assoc, ← pow_add, ← two_mul, ← h2q, ← hord_xc, pow_orderOf_eq_one, mul_one]
          have hpow_q_e : ∀ w : H, ⁅e, w⁆ = ⁅x, c⁆ ^ s → (w * e) ^ orderOf ⁅x, c⁆ = w ^ orderOf ⁅x, c⁆ := by
            intro w hw
            rw [mul_pow_class2 hclass2, hord_xc, hw, ← pow_mul]
            have heq1 : e ^ q = 1 := by rw [h2q, pow_mul, he2, one_pow]
            have hq_dvd : q ∣ s * (q * (q - 1) / 2) := by
              rw [hdiv_q]
              obtain ⟨k, hk⟩ := hs_even
              exact ⟨k * (q - 1), by rw [h2q, hk]; ring⟩
            obtain ⟨t, ht⟩ := hq_dvd
            rw [heq1, mul_one, ht, pow_mul, ← hord_xc, pow_orderOf_eq_one, one_pow, mul_one]
          have hxq' : (x * e) ^ orderOf ⁅x, c⁆ =
              ((1 : MulAut (Subgroup.center H)) ⟨x ^ orderOf ⁅x, c⁆, pow_orderOf_comm_mem_center_left hclass2 hxc⟩ : H) :=
            hpow_q_e x he_x
          have hcq' : (c * e) ^ orderOf ⁅x, c⁆ =
              ((1 : MulAut (Subgroup.center H)) ⟨c ^ orderOf ⁅x, c⁆, pow_orderOf_comm_mem_center_right hclass2 hxc⟩ : H) :=
            hpow_q_e c he_c
          let φ := mk_H_aut hclass2 hxc hq_lt (x * e) (c * e) 1 hcomm' hxq' hcq'
          have hφx : φ x = x * e := mk_H_aut_a hclass2 hxc hq_lt (x * e) (c * e) 1 hcomm' hxq' hcq'
          have hφc : φ c = c * e := mk_H_aut_b hclass2 hxc hq_lt (x * e) (c * e) 1 hcomm' hxq' hcq'
          have hφz : ∀ z : Subgroup.center H, φ z.1 = z.1 := fun z =>
            mk_H_aut_center hclass2 hxc hq_lt (x * e) (c * e) 1 hcomm' hxq' hcq' z
          have hφe : φ e = e := by
            have hxe_pow : (x * e) ^ s = x ^ s * e ^ s * ⁅e, x⁆ ^ (s * (s - 1) / 2) :=
              mul_pow_class2 hclass2 x e s
            have hce_pow : (c * e) ^ s = c ^ s * e ^ s * ⁅e, c⁆ ^ (s * (s - 1) / 2) :=
              mul_pow_class2 hclass2 c e s
            change φ (x ^ s * c ^ s) = x ^ s * c ^ s
            rw [map_mul, map_pow, map_pow, hφx, hφc, hxe_pow, hce_pow, he_x, he_c]
            have hes : e ^ s = 1 := by
              obtain ⟨k, hk⟩ := hs_even; rw [hk, pow_mul, he2, one_pow]
            rw [hes, mul_one, mul_one]
            set z0 := (⁅x, c⁆ ^ s) ^ (s * (s - 1) / 2)
            have hz0_c : ∀ w : H, w * z0 = z0 * w := Subgroup.mem_center_iff.mp
              (Subgroup.pow_mem _ (Subgroup.pow_mem _ (comm_mem_center hclass2 x c) s) _)
            have hz0_sq : z0 * z0 = 1 := by
              dsimp only [z0]
              rw [← pow_add, ← two_mul, ← pow_mul]
              have hexp : s * (2 * (s * (s - 1) / 2)) = q * (s * (s - 1) / 2) := by
                rw [← mul_assoc, mul_comm s 2, ← h2q]
              rw [hexp, pow_mul, ← hord_xc, pow_orderOf_eq_one, one_pow]
            calc x ^ s * z0 * (c ^ s * z0) = x ^ s * (z0 * c ^ s) * z0 := by group
              _ = x ^ s * (c ^ s * z0) * z0 := by rw [← hz0_c]
              _ = x ^ s * c ^ s * (z0 * z0) := by group
              _ = x ^ s * c ^ s := by rw [hz0_sq, mul_one]
          have hpow : φ ^ 2 = 1 := by
            apply aut_eq_of_eq_on_gens hxc
            · rw [sq, MulAut.mul_apply, hφx, map_mul, hφx, hφe, mul_assoc, ← sq, he2, mul_one]; rfl
            · rw [sq, MulAut.mul_apply, hφc, map_mul, hφc, hφe, mul_assoc, ← sq, he2, mul_one]; rfl
          have hni : φ ∉ (MulAut.conj (G := H)).range := by
            rintro ⟨h, hh⟩
            have hhx : h * x * h⁻¹ = x * e := by
              have : MulAut.conj h x = φ x := by rw [hh]
              simpa [hφx] using this
            have he_comm : e = ⁅h, x⁆ := by
              have h1 : x⁻¹ * (h * x * h⁻¹) = e := by rw [hhx]; group
              have h2 : h * x * h⁻¹ = x * ⁅h, x⁆ := by
                have := mul_comm_swap hclass2 x h
                calc h * x * h⁻¹ = (x * h * ⁅h, x⁆) * h⁻¹ := by rw [this]
                  _ = x * (h * ⁅h, x⁆) * h⁻¹ := by group
                  _ = x * (⁅h, x⁆ * h) * h⁻¹ := by rw [comm_commute_left hclass2 h x h]
                  _ = x * ⁅h, x⁆ := by group
              rw [h2] at h1; simpa [mul_assoc] using h1.symm
            have heZ : e ∈ Subgroup.center H := he_comm ▸ comm_mem_center hclass2 h x
            have h1 : ⁅x, e⁆ = 1 := by
              rw [commutatorElement_def, Subgroup.mem_center_iff.mp heZ x]; group
            rw [hxe] at h1
            have hdvd := orderOf_dvd_of_pow_eq_one h1
            rw [hord_xc] at hdvd
            have hle := Nat.le_of_dvd (pow_pos (by decide) _) hdvd
            have hlt : s < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
            omega
          exact ⟨φ, hni, hpow, hφz⟩
        · have hm2 : 2 ≤ m := by omega
          set j := 2 ^ (m - 1)
          have hj_even : 2 ∣ j := dvd_pow_self 2 (by omega)
          have huj_ord : orderOf (uZ ^ j) = 2 := by
            rw [orderOf_pow, hm]
            have hdvd : j ∣ 2 ^ m := pow_dvd_pow 2 (by omega)
            rw [Nat.gcd_eq_right hdvd]
            have hm_eq : 2 ^ m = j * 2 := by dsimp only [j]; rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hm_eq, Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
          have huv : uZ ^ j = vZ := unique_involution_cyclic_two hZp hZcyc huj_ord hvZ_ord
          have hcq_pow : c ^ q = (x ^ q) ^ j := (congrArg Subtype.val huv).symm
          let d : H := x ^ (-(j : ℤ)) * c
          obtain ⟨hxd, hcomm_xd⟩ := closure_pair_replace hclass2 hxc (j : ℤ)
          have hord_xd : orderOf ⁅x, d⁆ = q := by rw [hcomm_xd, hord_xc]
          have hdq1 : d ^ q = 1 := by
            dsimp only [d]
            rw [mul_pow_class2 hclass2]
            have h1 : (x ^ (-(j : ℤ))) ^ q * c ^ q = 1 := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hcq_pow,
                  ← zpow_natCast (x ^ q) j, ← zpow_add, neg_add_cancel, zpow_zero]
            have h2 : ⁅c, x ^ (-(j : ℤ))⁆ ^ (q * (q - 1) / 2) = 1 := by
              rw [comm_zpow_right hclass2, ← comm_inv_swap x c, inv_zpow', neg_neg, zpow_natCast,
                  ← pow_mul, hdiv_q]
              obtain ⟨k, hk⟩ := hj_even
              have hdvd : q ∣ j * (2 ^ (n - 1) * (q - 1)) := ⟨k * (q - 1), by rw [h2q, hk]; ring⟩
              obtain ⟨t, ht⟩ := hdvd
              rw [ht, pow_mul, ← hord_xc, pow_orderOf_eq_one, one_pow]
            rw [h1, one_mul, h2]
          exact shear_aut_of_pow_eq_one Nat.prime_two hn (Or.inr hn2) hclass2 hxd hord_xd hdq1
  have haq : a ^ (p ^ n) ∈ Subgroup.center H := by
    rw [← hord]; exact pow_orderOf_comm_mem_center_left hclass2 hgen
  have hbq : b ^ (p ^ n) ∈ Subgroup.center H := by
    rw [← hord]; exact pow_orderOf_comm_mem_center_right hclass2 hgen
  have hZp : IsPGroup p (Subgroup.center H) := hHp.to_subgroup (Subgroup.center H)
  rcases exists_pow_eq_or_swap_of_cyclic_pgroup hp hZp hZcyc ⟨a ^ (p ^ n), haq⟩ ⟨b ^ (p ^ n), hbq⟩ with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hmain a b hgen hord i (congrArg Subtype.val hi)
  · have hgen' : Subgroup.closure ({b, a} : Set H) = ⊤ := by rw [Set.pair_comm]; exact hgen
    have hord' : orderOf ⁅b, a⁆ = p ^ n := by rw [← comm_inv_swap a b, orderOf_inv, hord]
    exact hmain b a hgen' hord' i (congrArg Subtype.val hi)

/-- Case C on `H = ⟨a, b⟩`: `p = 2` and `orderOf ⁅a, b⁆ = 2`. -/
private lemma abdollahi_H_two_n_one {H : Type*} [Group H] [Finite H] (hH2 : IsPGroup 2 H)
    (hclass2 : commutator H ≤ Subgroup.center H) (hZcyc : IsCyclic (Subgroup.center H))
    {a b : H} (hgen : Subgroup.closure ({a, b} : Set H) = ⊤) (hord : orderOf ⁅a, b⁆ = 2) :
    (∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ 2 = 1 ∧
        ∀ z : Subgroup.center H, φ z.1 = z.1) ∨
    (4 ≤ Nat.card (Subgroup.center H) ∧
        ∃ φ : MulAut H, φ ^ 2 = 1 ∧ ∀ z : Subgroup.center H, φ z.1 = (z.1)⁻¹) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : CommGroup ↥(Subgroup.center H) :=
    { (inferInstance : Group ↥(Subgroup.center H)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp x.2 y.1).symm }
  have hZp : IsPGroup 2 (Subgroup.center H) := hH2.to_subgroup (Subgroup.center H)
  have hmain : ∀ (x y : H), Subgroup.closure ({x, y} : Set H) = ⊤ → orderOf ⁅x, y⁆ = 2 →
      ∀ i : ℕ, y ^ 2 = (x ^ 2) ^ i →
      (∃ φ : MulAut H, φ ∉ (MulAut.conj (G := H)).range ∧ φ ^ 2 = 1 ∧
          ∀ z : Subgroup.center H, φ z.1 = z.1) ∨
      (4 ≤ Nat.card (Subgroup.center H) ∧
          ∃ φ : MulAut H, φ ^ 2 = 1 ∧ ∀ z : Subgroup.center H, φ z.1 = (z.1)⁻¹) := by
    intro x y hxy hord_xy i hi
    have hx2Z : x ^ 2 ∈ Subgroup.center H := by
      rw [← hord_xy]; exact pow_orderOf_comm_mem_center_left hclass2 hxy
    let uZ : Subgroup.center H := ⟨x ^ 2, hx2Z⟩
    obtain ⟨m, hm⟩ := isPGroup_orderOf_eq_pow Nat.prime_two hZp uZ
    rcases eq_or_ne m 0 with rfl | hm0
    · have huZ1 : uZ = 1 := orderOf_eq_one_iff.mp (by simpa using hm)
      have hx2 : x ^ 2 = 1 := congrArg (Subtype.val : Subgroup.center H → H) huZ1
      have hy2 : y ^ 2 = 1 := by rw [hi, hx2, one_pow]
      exact Or.inl (swap_aut_two hclass2 hxy hord_xy (hx2.trans hy2.symm))
    · rcases eq_or_ne m 1 with rfl | hm1
      · have hcommZ : orderOf (⟨⁅x, y⁆, comm_mem_center hclass2 x y⟩ : Subgroup.center H) = 2 := by
          rw [← orderOf_submonoid, hord_xy]
        have hx2_comm : x ^ 2 = ⁅x, y⁆ :=
          congrArg Subtype.val (unique_involution_cyclic_two hZp hZcyc (by simpa using hm) hcommZ)
        rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hy2 : y ^ 2 = 1 := by
            rw [hi, ← two_mul, pow_mul, hx2_comm, ← hord_xy, pow_orderOf_eq_one, one_pow]
          have hq : 1 < orderOf ⁅x, y⁆ := by omega
          have hcomm_inv : ⁅x, y⁆⁻¹ = ⁅x, y⁆ := by
            apply mul_left_cancel (a := ⁅x, y⁆)
            rw [mul_inv_cancel, ← sq, ← hord_xy, pow_orderOf_eq_one]
          have hcomm' : ⁅x⁻¹, x * y⁆ = ((1 : MulAut (Subgroup.center H)) ⟨⁅x, y⁆, comm_mem_center hclass2 x y⟩ : H) := by
            rw [comm_mul_right hclass2, comm_inv_left hclass2, comm_inv_left hclass2]
            have hxx : ⁅x, x⁆ = 1 := by rw [commutatorElement_def]; group
            rw [hxx, inv_one, one_mul, hcomm_inv]; rfl
          have hxq' : (x⁻¹) ^ orderOf ⁅x, y⁆ =
              ((1 : MulAut (Subgroup.center H)) ⟨x ^ orderOf ⁅x, y⁆, pow_orderOf_comm_mem_center_left hclass2 hxy⟩ : H) := by
            change (x⁻¹) ^ orderOf ⁅x, y⁆ = x ^ orderOf ⁅x, y⁆
            rw [hord_xy, inv_pow, hx2_comm, hcomm_inv]
          have hyq' : (x * y) ^ orderOf ⁅x, y⁆ =
              ((1 : MulAut (Subgroup.center H)) ⟨y ^ orderOf ⁅x, y⁆, pow_orderOf_comm_mem_center_right hclass2 hxy⟩ : H) := by
            change (x * y) ^ orderOf ⁅x, y⁆ = y ^ orderOf ⁅x, y⁆
            rw [hord_xy, mul_pow_class2 hclass2]
            simp only [Nat.reduceSub, mul_one, Nat.reduceDiv, pow_one]
            rw [hx2_comm, hy2, mul_one, ← comm_inv_swap x y, mul_inv_cancel]
          let φ := mk_H_aut hclass2 hxy hq x⁻¹ (x * y) 1 hcomm' hxq' hyq'
          have hφx : φ x = x⁻¹ := mk_H_aut_a hclass2 hxy hq x⁻¹ (x * y) 1 hcomm' hxq' hyq'
          have hφy : φ y = x * y := mk_H_aut_b hclass2 hxy hq x⁻¹ (x * y) 1 hcomm' hxq' hyq'
          have hφz : ∀ z : Subgroup.center H, φ z.1 = z.1 := fun z =>
            mk_H_aut_center hclass2 hxy hq x⁻¹ (x * y) 1 hcomm' hxq' hyq' z
          have hpow : φ ^ 2 = 1 := by
            apply aut_eq_of_eq_on_gens hxy
            · rw [sq, MulAut.mul_apply, hφx, map_inv, hφx, inv_inv]; rfl
            · rw [sq, MulAut.mul_apply, hφy, map_mul, hφx, hφy]; group; rfl
          have hni : φ ∉ (MulAut.conj (G := H)).range := by
            rintro ⟨h, hh⟩
            have hhy : h * y * h⁻¹ = x * y := by
              have : MulAut.conj h y = φ y := by rw [hh]
              simpa [hφy] using this
            have hx_comm : y⁻¹ * (x * y) = ⁅h, y⁆ := by
              have h1 : y⁻¹ * (h * y * h⁻¹) = y⁻¹ * (x * y) := by rw [hhy]
              have h2 : h * y * h⁻¹ = y * ⁅h, y⁆ := by
                have := mul_comm_swap hclass2 y h
                calc h * y * h⁻¹ = (y * h * ⁅h, y⁆) * h⁻¹ := by rw [this]
                  _ = y * (h * ⁅h, y⁆) * h⁻¹ := by group
                  _ = y * (⁅h, y⁆ * h) * h⁻¹ := by rw [comm_commute_left hclass2 h y h]
                  _ = y * ⁅h, y⁆ := by group
              rw [h2] at h1; simpa [mul_assoc] using h1.symm
            have hZ : y⁻¹ * (x * y) ∈ Subgroup.center H := hx_comm ▸ comm_mem_center hclass2 h y
            have h1 : ⁅y⁻¹ * (x * y), y⁆ = 1 := by
              rw [commutatorElement_def, ← Subgroup.mem_center_iff.mp hZ y]; group
            rw [comm_mul_left hclass2, comm_inv_left hclass2, comm_mul_left hclass2] at h1
            have hyy : ⁅y, y⁆ = 1 := by rw [commutatorElement_def]; group
            rw [hyy, inv_one, one_mul, mul_one] at h1
            rw [h1, orderOf_one] at hord_xy; omega
          exact Or.inl ⟨φ, hni, hpow, hφz⟩
        · have hy2 : y ^ 2 = x ^ 2 := by
            rw [hi, pow_add, pow_mul, pow_one, hx2_comm, ← hord_xy, pow_orderOf_eq_one, one_pow, one_mul]
          exact Or.inl (swap_aut_two hclass2 hxy hord_xy hy2.symm)
      · have hm2 : 2 ≤ m := by omega
        have hcard4 : 4 ≤ Nat.card (Subgroup.center H) := by
          have hdvd := orderOf_dvd_natCard uZ
          rw [hm] at hdvd
          have hle := Nat.le_of_dvd Nat.card_pos hdvd
          have h4 : 4 ≤ 2 ^ m := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
          omega
        rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · let c : H := x ^ (-(2 * k : ℤ)) * y
          obtain ⟨hxc, hcomm_xc⟩ := closure_pair_replace hclass2 hxy (2 * k : ℤ)
          have hord_xc : orderOf ⁅x, c⁆ = 2 := by rw [hcomm_xc, hord_xy]
          have hc2 : c ^ 2 = 1 := by
            dsimp only [c]
            rw [mul_pow_class2 hclass2]
            simp only [Nat.reduceSub, mul_one, Nat.reduceDiv, pow_one]
            have h1 : (x ^ (-(2 * k : ℤ))) ^ 2 * y ^ 2 = 1 := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hi, ← two_mul,
                  ← zpow_natCast (x ^ 2) (2 * k), ← zpow_add, Nat.cast_mul, Nat.cast_ofNat,
                  neg_add_cancel, zpow_zero]
            have h2 : ⁅y, x ^ (-(2 * k : ℤ))⁆ = 1 := by
              rw [comm_zpow_right hclass2, ← comm_inv_swap x y, inv_zpow', neg_neg,
                  show (2 * k : ℤ) = (2 : ℤ) * (k : ℤ) by ring, zpow_mul, zpow_ofNat,
                  ← hord_xy, pow_orderOf_eq_one, one_zpow]
            rw [h1, one_mul, h2]
          let invAut : MulAut (Subgroup.center H) :=
            { toFun := fun z => z⁻¹
              invFun := fun z => z⁻¹
              left_inv := inv_inv
              right_inv := inv_inv
              map_mul' := fun z₁ z₂ => by rw [mul_inv, mul_comm] }
          have hq : 1 < orderOf ⁅x, c⁆ := by omega
          have hcomm' : ⁅x⁻¹, c⁆ = (invAut ⟨⁅x, c⁆, comm_mem_center hclass2 x c⟩ : H) := by
            rw [comm_inv_left hclass2]; rfl
          have hxq' : (x⁻¹) ^ orderOf ⁅x, c⁆ =
              (invAut ⟨x ^ orderOf ⁅x, c⁆, pow_orderOf_comm_mem_center_left hclass2 hxc⟩ : H) := by
            change (x⁻¹) ^ orderOf ⁅x, c⁆ = (x ^ orderOf ⁅x, c⁆)⁻¹; rw [inv_pow]
          have hcq' : c ^ orderOf ⁅x, c⁆ =
              (invAut ⟨c ^ orderOf ⁅x, c⁆, pow_orderOf_comm_mem_center_right hclass2 hxc⟩ : H) := by
            change c ^ orderOf ⁅x, c⁆ = (c ^ orderOf ⁅x, c⁆)⁻¹
            rw [hord_xc, hc2, inv_one]
          let φ := mk_H_aut hclass2 hxc hq x⁻¹ c invAut hcomm' hxq' hcq'
          have hφx : φ x = x⁻¹ := mk_H_aut_a hclass2 hxc hq x⁻¹ c invAut hcomm' hxq' hcq'
          have hφc : φ c = c := mk_H_aut_b hclass2 hxc hq x⁻¹ c invAut hcomm' hxq' hcq'
          have hφz : ∀ z : Subgroup.center H, φ z.1 = (z.1)⁻¹ := fun z =>
            mk_H_aut_center hclass2 hxc hq x⁻¹ c invAut hcomm' hxq' hcq' z
          have hpow : φ ^ 2 = 1 := by
            apply aut_eq_of_eq_on_gens hxc
            · rw [sq, MulAut.mul_apply, hφx, map_inv, hφx, inv_inv]; rfl
            · rw [sq, MulAut.mul_apply, hφc, hφc]; rfl
          exact Or.inr ⟨hcard4, φ, hpow, hφz⟩
        · let y' : H := x ^ (-(2 * k : ℤ)) * y
          obtain ⟨hxy', hcomm_xy'⟩ := closure_pair_replace hclass2 hxy (2 * k : ℤ)
          have hord_xy' : orderOf ⁅x, y'⁆ = 2 := by rw [hcomm_xy', hord_xy]
          have hy'2 : y' ^ 2 = x ^ 2 := by
            dsimp only [y']
            rw [mul_pow_class2 hclass2]
            simp only [Nat.reduceSub, mul_one, Nat.reduceDiv, pow_one]
            have h1 : (x ^ (-(2 * k : ℤ))) ^ 2 * y ^ 2 = x ^ 2 := by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hi,
                  pow_add, pow_one, ← zpow_natCast (x ^ 2) (2 * k), ← mul_assoc, ← zpow_add,
                  Nat.cast_mul, Nat.cast_ofNat, neg_add_cancel, zpow_zero, one_mul]
            have h2 : ⁅y, x ^ (-(2 * k : ℤ))⁆ = 1 := by
              rw [comm_zpow_right hclass2, ← comm_inv_swap x y, inv_zpow', neg_neg,
                  show (2 * k : ℤ) = (2 : ℤ) * (k : ℤ) by ring, zpow_mul, zpow_ofNat,
                  ← hord_xy, pow_orderOf_eq_one, one_zpow]
            rw [h1, h2, mul_one]
          exact Or.inl (swap_aut_two hclass2 hxy' hord_xy' hy'2.symm)
  have ha2 : a ^ 2 ∈ Subgroup.center H := by
    rw [← hord]; exact pow_orderOf_comm_mem_center_left hclass2 hgen
  have hb2 : b ^ 2 ∈ Subgroup.center H := by
    rw [← hord]; exact pow_orderOf_comm_mem_center_right hclass2 hgen
  rcases exists_pow_eq_or_swap_of_cyclic_pgroup Nat.prime_two hZp hZcyc ⟨a ^ 2, ha2⟩ ⟨b ^ 2, hb2⟩ with
    ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hmain a b hgen hord i (congrArg Subtype.val hi)
  · have hgen' : Subgroup.closure ({b, a} : Set H) = ⊤ := by rw [Set.pair_comm]; exact hgen
    have hord' : orderOf ⁅b, a⁆ = 2 := by rw [← comm_inv_swap a b, orderOf_inv, hord]
    exact hmain b a hgen' hord' i (congrArg Subtype.val hi)

/-- Strong induction for `p = 2` and `|[G, G]| = 2` with cyclic `Z(G)`. -/
private lemma abdollahi_two_comm_two : ∀ (N : ℕ) {G : Type*} [Group G] [Finite G],
    Nat.card G ≤ N → IsPGroup 2 G → (¬ ∀ a b : G, a * b = b * a) →
    commutator G ≤ Subgroup.center G → IsCyclic (Subgroup.center G) →
    Nat.card (commutator G) = 2 →
    (∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ φ ^ 2 = 1 ∧
        ∀ z : Subgroup.center G, φ z.1 = z.1) ∨
    (4 ≤ Nat.card (Subgroup.center G) ∧
        ∃ φ : MulAut G, φ ^ 2 = 1 ∧ ∀ z : Subgroup.center G, φ z.1 = (z.1)⁻¹) := by
  intro N
  induction N with
  | zero =>
    intro G _ _ hle; have := Nat.card_pos (α := G); omega
  | succ N ih =>
    intro G _ _ hle hG2 hnonab hclass2 hZcyc hC2
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hCcyc : IsCyclic (commutator G) := isCyclic_of_prime_card hC2
    obtain ⟨a, b, hgenC⟩ := exists_commutator_gen Nat.prime_two hG2 hCcyc
    let H := Subgroup.closure ({a, b} : Set G)
    let K := Subgroup.centralizer (H : Set G)
    have hprod := central_product_decomp hclass2 a b hgenC
    have hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := fun h hh k hk =>
      Subgroup.mem_centralizer_iff.mp hk h hh
    have hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K := fun h hh => by
      rw [Subgroup.mem_centralizer_iff]
      intro x hx; exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hh ⟨x, hx⟩)
    have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a _)
    have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
    have hHgen : Subgroup.closure ({⟨a, haH⟩, ⟨b, hbH⟩} : Set H) = ⊤ := by
      refine le_antisymm le_top ?_
      have hmap : H ≤ (Subgroup.closure ({⟨a, haH⟩, ⟨b, hbH⟩} : Set H)).map H.subtype := by
        change Subgroup.closure ({a, b} : Set G) ≤ _
        rw [Subgroup.closure_le]
        rintro x (hx | hx)
        · rw [hx]; exact ⟨⟨a, haH⟩, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
        · rw [Set.mem_singleton_iff] at hx; rw [hx]
          exact ⟨⟨b, hbH⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
      rintro ⟨x, hx⟩ -
      obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hmap hx
      have hxy : (⟨y, hy⟩ : H) = ⟨x, hx⟩ := Subtype.ext hy_eq
      exact hxy ▸ hy_mem
    have hHclass2 : commutator H ≤ Subgroup.center H := by
      change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Subgroup.center H
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      change ⁅x, y⁆ ∈ Subgroup.center H
      rw [Subgroup.mem_center_iff]
      intro z
      exact Subtype.ext (Subgroup.mem_center_iff.mp (comm_mem_center hclass2 x.1 y.1) z.1)
    have hHZ_le : ∀ z : Subgroup.center H, z.1.1 ∈ Subgroup.center G := fun z =>
      mem_center_of_mem_inter hprod hcomm z.1.2 (hZHK z.1 z.2)
    have hHZcyc : IsCyclic (Subgroup.center H) := by
      let emb : Subgroup.center H →* Subgroup.center G :=
        { toFun := fun z => ⟨z.1.1, hHZ_le z⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective_hom emb (fun z₁ z₂ h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) h)))
    have hord_ab : orderOf ⁅(⟨a, haH⟩ : H), (⟨b, hbH⟩ : H)⁆ = 2 := by
      have h1 : orderOf ⁅(⟨a, haH⟩ : H), (⟨b, hbH⟩ : H)⁆ = orderOf ⁅a, b⁆ := (orderOf_submonoid _).symm
      rw [h1, ← Nat.card_zpowers, hgenC, hC2]
    rcases abdollahi_H_two_n_one (hG2.to_subgroup H) hHclass2 hHZcyc hHgen hord_ab with
      ⟨φH, hφHni, hφHpow, hφHfix⟩ | ⟨hHcard4, φH, hφHpow, hφHinv⟩
    · exact Or.inl (extend_nonInner_left hprod hcomm hZHK φH (fun z => congrArg Subtype.val (hφHfix z)) hφHpow hφHni)
    · have hGcard4 : 4 ≤ Nat.card (Subgroup.center G) := by
        let emb : Subgroup.center H → Subgroup.center G := fun z => ⟨z.1.1, hHZ_le z⟩
        have hemb_inj : Function.Injective emb := fun z₁ z₂ h =>
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) h))
        exact hHcard4.trans (Nat.card_le_card_of_injective emb hemb_inj)
      have hZK : ∀ z : Subgroup.center G, z.1 ∈ K := fun z => by
        rw [Subgroup.mem_centralizer_iff]
        intro x _; exact Subgroup.mem_center_iff.mp z.2 x
      by_cases hKab : ∀ x y : K, x * y = y * x
      · let φK : MulAut K :=
          { toFun := fun k => k⁻¹
            invFun := fun k => k⁻¹
            left_inv := inv_inv
            right_inv := inv_inv
            map_mul' := fun x y => by rw [mul_inv_rev, hKab] }
        have hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G) := by
          intro x hxH hxK
          have hxZ : x ∈ Subgroup.center G := mem_center_of_mem_inter hprod hcomm hxH hxK
          have hxZH : (⟨x, hxH⟩ : H) ∈ Subgroup.center H := by
            rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y.1)
          exact congrArg Subtype.val (hφHinv ⟨⟨x, hxH⟩, hxZH⟩)
        let ψ := glue_aut hprod hcomm hZHK φH φK hagree
        have hφKpow : φK ^ 2 = 1 := by ext k; simp [sq, φK]
        refine Or.inr ⟨hGcard4, ψ, glue_aut_pow_eq_one hprod hcomm hZHK φH φK hagree hφHpow hφKpow, ?_⟩
        intro z
        have h0 := glue_aut_apply_mul hprod hcomm hZHK φH φK hagree H.one_mem (hZK z)
        rw [one_mul] at h0; rw [h0]; change (φH 1 : G) * (φK ⟨z.1, hZK z⟩ : G) = (z.1)⁻¹
        rw [map_one]; exact one_mul _
      · have ha_notK : a ∉ K := by
          intro haK
          have hcomm_ab : b * a = a * b := Subgroup.mem_centralizer_iff.mp haK b hbH
          have h1 : ⁅a, b⁆ = 1 := by rw [commutatorElement_def, ← hcomm_ab]; group
          have : orderOf ⁅a, b⁆ = 2 := by rw [← Nat.card_zpowers, hgenC, hC2]
          rw [h1, orderOf_one] at this; omega
        have hKlt : Nat.card K < Nat.card G := by
          have hne : K ≠ ⊤ := fun h => ha_notK (h ▸ Subgroup.mem_top a)
          have hleK : Nat.card K ≤ Nat.card G := (Subgroup.card_le_of_le (le_top : K ≤ ⊤)).trans_eq Subgroup.card_top
          by_contra hge
          have hEq : Nat.card K = Nat.card G := by omega
          have htopK : K = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top]; exact hEq.ge)
          exact hne htopK
        have hKleN : Nat.card K ≤ N := by omega
        have hKclass2 : commutator K ≤ Subgroup.center K := by
          change ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ ≤ Subgroup.center K
          rw [Subgroup.commutator_def, Subgroup.closure_le]
          rintro _ ⟨x, -, y, -, rfl⟩
          change ⁅x, y⁆ ∈ Subgroup.center K
          rw [Subgroup.mem_center_iff]; intro z
          exact Subtype.ext (Subgroup.mem_center_iff.mp (comm_mem_center hclass2 x.1 y.1) z.1)
        have hKZ_le : ∀ z : Subgroup.center K, z.1.1 ∈ Subgroup.center G := fun z => by
          rw [Subgroup.mem_center_iff]; intro g
          obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
          have h1 : h * z.1.1 = z.1.1 * h := hcomm h hh z.1.1 z.1.2
          have h2 : k * z.1.1 = z.1.1 * k := congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨k, hk⟩)
          calc h * k * z.1.1 = h * (k * z.1.1) := mul_assoc _ _ _
            _ = h * (z.1.1 * k) := by rw [h2]
            _ = (h * z.1.1) * k := (mul_assoc _ _ _).symm
            _ = (z.1.1 * h) * k := by rw [h1]
            _ = z.1.1 * (h * k) := mul_assoc _ _ _
        have hKZcyc : IsCyclic (Subgroup.center K) := by
          let emb : Subgroup.center K →* Subgroup.center G :=
            { toFun := fun z => ⟨z.1.1, hKZ_le z⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
          exact isCyclic_of_injective_hom emb (fun z₁ z₂ h =>
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) h)))
        have hKC2 : Nat.card (commutator K) = 2 := by
          let emb : commutator K →* commutator G :=
            { toFun := fun c => ⟨c.1.1, by
                have hc : c.1 ∈ Subgroup.closure (commutatorSet K) := by
                  rw [← commutator_eq_closure]; exact c.2
                refine Subgroup.closure_induction
                  (p := fun w (_ : w ∈ Subgroup.closure (commutatorSet K)) => (w : G) ∈ commutator G)
                  ?_ ?_ ?_ ?_ hc
                · rintro _ ⟨x, y, rfl⟩
                  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x.1) (Subgroup.mem_top y.1)
                · exact Subgroup.one_mem _
                · intro _ _ _ _ ih₁ ih₂; exact Subgroup.mul_mem _ ih₁ ih₂
                · intro _ _ ih; exact Subgroup.inv_mem _ ih⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl }
          have hemb_inj : Function.Injective emb := fun c₁ c₂ h =>
            Subtype.ext (Subtype.ext (congrArg (Subtype.val : commutator G → G) h))
          have hle2 : Nat.card (commutator K) ≤ 2 := hC2 ▸ Nat.card_le_card_of_injective emb hemb_inj
          have hgt1 : 1 < Nat.card (commutator K) := by
            by_contra hle1
            have h1 : Nat.card (commutator K) = 1 := by have := Nat.card_pos (α := commutator K); omega
            haveI : Subsingleton (commutator K) := (Nat.card_eq_one_iff_unique.mp h1).1
            apply hKab; intro x y
            have hc : (⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : commutator K) = 1 :=
              Subsingleton.elim _ _
            have hxy1 : ⁅x, y⁆ = 1 := congrArg Subtype.val hc
            have := mul_comm_swap hKclass2 y x; rw [hxy1, mul_one] at this; exact this
          omega
        rcases ih hKleN (hG2.to_subgroup K) hKab hKclass2 hKZcyc hKC2 with
          ⟨φK, hφKni, hφKpow, hφKfix⟩ | ⟨_, φK, hφKpow, hφKinv⟩
        · have hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), ((1 : MulAut H) ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G) := by
            intro x hxH hxK
            have hxZ : x ∈ Subgroup.center G := mem_center_of_mem_inter hprod hcomm hxH hxK
            have hxZK : (⟨x, hxK⟩ : K) ∈ Subgroup.center K := by
              rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y.1)
            exact (congrArg Subtype.val (hφKfix ⟨⟨x, hxK⟩, hxZK⟩)).symm
          let ψ := glue_aut hprod hcomm hZHK 1 φK hagree
          refine Or.inl ⟨ψ, ?_, glue_aut_pow_eq_one hprod hcomm hZHK 1 φK hagree (one_pow 2) hφKpow, ?_⟩
          · rintro ⟨g, hg⟩
            obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
            apply hφKni; refine ⟨⟨k, hk⟩, ?_⟩; ext x
            have h1 : ψ x.1 = (φK x : G) := by
              simpa using glue_aut_apply_mul hprod hcomm hZHK 1 φK hagree H.one_mem x.2
            have h2 : ψ x.1 = (h * k) * x.1 * (h * k)⁻¹ := by rw [← hg]; rfl
            have h3 : (h * k) * x.1 * (h * k)⁻¹ = k * x.1 * k⁻¹ := by
              calc (h * k) * x.1 * (h * k)⁻¹ = h * (k * x.1 * k⁻¹) * h⁻¹ := by group
                _ = (k * x.1 * k⁻¹) * h * h⁻¹ := by
                      rw [← hcomm h hh (k * x.1 * k⁻¹) (K.mul_mem (K.mul_mem hk x.2) (K.inv_mem hk))]
                _ = k * x.1 * k⁻¹ := by group
            change (k * x.1 * k⁻¹ : G) = (φK x : G)
            rw [← h3, ← h2, h1]
          · intro z
            have hzZK : (⟨z.1, hZK z⟩ : K) ∈ Subgroup.center K := by
              rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp z.2 y.1)
            have h1 : ψ z.1 = (φK ⟨z.1, hZK z⟩ : G) := by
              have h0 := glue_aut_apply_mul hprod hcomm hZHK 1 φK hagree H.one_mem (hZK z)
              rw [one_mul] at h0; rw [h0]; change ((1 : MulAut H) 1 : G) * (φK ⟨z.1, hZK z⟩ : G) = _
              rw [map_one]; exact one_mul _
            rw [h1]; exact congrArg Subtype.val (hφKfix ⟨⟨z.1, hZK z⟩, hzZK⟩)
        · have hagree : ∀ x (hxH : x ∈ H) (hxK : x ∈ K), (φH ⟨x, hxH⟩ : G) = (φK ⟨x, hxK⟩ : G) := by
            intro x hxH hxK
            have hxZ : x ∈ Subgroup.center G := mem_center_of_mem_inter hprod hcomm hxH hxK
            have hxZH : (⟨x, hxH⟩ : H) ∈ Subgroup.center H := by
              rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y.1)
            have hxZK : (⟨x, hxK⟩ : K) ∈ Subgroup.center K := by
              rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp hxZ y.1)
            exact (congrArg Subtype.val (hφHinv ⟨⟨x, hxH⟩, hxZH⟩)).trans
              (congrArg Subtype.val (hφKinv ⟨⟨x, hxK⟩, hxZK⟩)).symm
          let ψ := glue_aut hprod hcomm hZHK φH φK hagree
          refine Or.inr ⟨hGcard4, ψ, glue_aut_pow_eq_one hprod hcomm hZHK φH φK hagree hφHpow hφKpow, ?_⟩
          intro z
          have hzZK : (⟨z.1, hZK z⟩ : K) ∈ Subgroup.center K := by
            rw [Subgroup.mem_center_iff]; intro y; exact Subtype.ext (Subgroup.mem_center_iff.mp z.2 y.1)
          have h1 : ψ z.1 = (φK ⟨z.1, hZK z⟩ : G) := by
            have h0 := glue_aut_apply_mul hprod hcomm hZHK φH φK hagree H.one_mem (hZK z)
            rw [one_mul] at h0; rw [h0]; change (φH 1 : G) * (φK ⟨z.1, hZK z⟩ : G) = _
            rw [map_one]; exact one_mul _
          rw [h1]; exact congrArg Subtype.val (hφKinv ⟨⟨z.1, hZK z⟩, hzZK⟩)

end Helpers

/-- **Abdollahi's Class-$2$ Theorem** (2007): Every non-abelian finite $p$-group $G$ of nilpotency
class $2$ ($[G, G] \le Z(G)$) admits a non-inner automorphism of exact order $p$. -/
theorem abdollahi_class_two_non_inner_order_p
    (p : ℕ) (hp : p.Prime) (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) (hnonab : ¬ ∀ a b : G, a * b = b * a)
    (hclass2 : commutator G ≤ Subgroup.center G) :
    ∃ φ : MulAut G, φ ∉ (MulAut.conj (G := G)).range ∧ orderOf φ = p := by
  by_cases hZcyc : IsCyclic (Subgroup.center G)
  · haveI : Fact p.Prime := ⟨hp⟩
    have hCcyc : IsCyclic (commutator G) := by
      let emb : commutator G →* Subgroup.center G :=
        { toFun := fun c => ⟨c.1, hclass2 c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective_hom emb (fun c₁ c₂ h =>
        Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) h))
    have hCp : IsPGroup p (commutator G) := hG.to_subgroup (commutator G)
    obtain ⟨n, hn⟩ := hCp.exists_card_eq
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0; rw [pow_zero] at hn
      haveI : Subsingleton (commutator G) := (Nat.card_eq_one_iff_unique.mp hn).1
      apply hnonab; intro a b
      have hc : (⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩ : commutator G) = 1 :=
        Subsingleton.elim _ _
      have hab1 : ⁅a, b⁆ = 1 := congrArg (Subtype.val : commutator G → G) hc
      have := mul_comm_swap hclass2 b a; rw [hab1, mul_one] at this; exact this
    by_cases hcond : p ≠ 2 ∨ 2 ≤ n
    · obtain ⟨a, b, hgenC⟩ := exists_commutator_gen hp hG hCcyc
      let H := Subgroup.closure ({a, b} : Set G)
      let K := Subgroup.centralizer (H : Set G)
      have hprod := central_product_decomp hclass2 a b hgenC
      have hcomm : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := fun h hh k hk =>
        Subgroup.mem_centralizer_iff.mp hk h hh
      have hZHK : ∀ h : H, h ∈ Subgroup.center H → (h : G) ∈ K := fun h hh => by
        rw [Subgroup.mem_centralizer_iff]
        intro x hx; exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hh ⟨x, hx⟩)
      have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a _)
      have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
      have hHgen : Subgroup.closure ({⟨a, haH⟩, ⟨b, hbH⟩} : Set H) = ⊤ := by
        refine le_antisymm le_top ?_
        have hmap : H ≤ (Subgroup.closure ({⟨a, haH⟩, ⟨b, hbH⟩} : Set H)).map H.subtype := by
          change Subgroup.closure ({a, b} : Set G) ≤ _
          rw [Subgroup.closure_le]
          rintro x (hx | hx)
          · rw [hx]; exact ⟨⟨a, haH⟩, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
          · rw [Set.mem_singleton_iff] at hx; rw [hx]
            exact ⟨⟨b, hbH⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
        rintro ⟨x, hx⟩ -
        obtain ⟨⟨y, hy⟩, hy_mem, hy_eq⟩ := hmap hx
        have hxy : (⟨y, hy⟩ : H) = ⟨x, hx⟩ := Subtype.ext hy_eq
        exact hxy ▸ hy_mem
      have hHclass2 : commutator H ≤ Subgroup.center H := by
        change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ Subgroup.center H
        rw [Subgroup.commutator_def, Subgroup.closure_le]
        rintro _ ⟨x, -, y, -, rfl⟩
        change ⁅x, y⁆ ∈ Subgroup.center H
        rw [Subgroup.mem_center_iff]; intro z
        exact Subtype.ext (Subgroup.mem_center_iff.mp (comm_mem_center hclass2 x.1 y.1) z.1)
      have hHZcyc : IsCyclic (Subgroup.center H) := by
        let emb : Subgroup.center H →* Subgroup.center G :=
          { toFun := fun z => ⟨z.1.1, mem_center_of_mem_inter hprod hcomm z.1.2 (hZHK z.1 z.2)⟩
            map_one' := rfl, map_mul' := fun _ _ => rfl }
        exact isCyclic_of_injective_hom emb (fun z₁ z₂ h =>
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : Subgroup.center G → G) h)))
      have hord_ab : orderOf ⁅(⟨a, haH⟩ : H), (⟨b, hbH⟩ : H)⁆ = p ^ n := by
        have h1 : orderOf ⁅(⟨a, haH⟩ : H), (⟨b, hbH⟩ : H)⁆ = orderOf ⁅a, b⁆ := (orderOf_submonoid _).symm
        rw [h1, ← Nat.card_zpowers, hgenC, hn]
      obtain ⟨φH, hφHni, hφHpow, hφHfix⟩ :=
        abdollahi_H_odd_or_ge_two hp hn1 hcond (hG.to_subgroup H) hHclass2 hHZcyc hHgen hord_ab
      obtain ⟨ψ, hψni, hψpow, _⟩ :=
        extend_nonInner_left hprod hcomm hZHK φH (fun z => congrArg Subtype.val (hφHfix z)) hφHpow hφHni
      exact ⟨ψ, hψni, orderOf_eq_prime_of_nonInner hp hψni hψpow⟩
    · have hp2 : p = 2 := by push Not at hcond; exact hcond.1
      have hn_eq : n = 1 := by push Not at hcond; omega
      subst hp2; subst hn_eq; simp only [pow_one] at hn
      rcases abdollahi_two_comm_two (Nat.card G) le_rfl hG hnonab hclass2 hZcyc hn with
        ⟨φ, hni, hpow, _⟩ | ⟨hcard4, φ, hpow, hinv⟩
      · exact ⟨φ, hni, orderOf_eq_prime_of_nonInner Nat.prime_two hni hpow⟩
      · have hni : φ ∉ (MulAut.conj (G := G)).range := by
          rintro ⟨g, hg⟩
          obtain ⟨z0, hz0⟩ := hZcyc
          have hord_z0 : orderOf z0 = Nat.card (Subgroup.center G) := by
            have htop : Subgroup.zpowers z0 = ⊤ := by
              ext y; simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_top, iff_true]; exact hz0 y
            rw [← Nat.card_zpowers, htop, Subgroup.card_top]
          have hfix_z0 : φ z0.1 = z0.1 := by
            rw [← hg]; change g * z0.1 * g⁻¹ = z0.1
            rw [Subgroup.mem_center_iff.mp z0.2 g]; group
          have hinv_z0 : (z0.1)⁻¹ = z0.1 := (hinv z0).symm.trans hfix_z0
          have hsq : z0 ^ 2 = 1 := by
            apply Subtype.ext; change z0.1 ^ 2 = 1
            rw [sq]; nth_rw 1 [← hinv_z0]; rw [inv_mul_cancel]
          have hdvd := orderOf_dvd_of_pow_eq_one hsq
          rw [hord_z0] at hdvd
          have := Nat.le_of_dvd (by decide) hdvd; omega
        exact ⟨φ, hni, orderOf_eq_prime_of_nonInner Nat.prime_two hni hpow⟩
  · exact exists_nonInner_of_not_isCyclic_center hp hG hnonab hclass2 hZcyc

end NonInnerAutomorphism

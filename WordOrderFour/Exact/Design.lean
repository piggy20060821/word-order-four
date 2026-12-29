/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
import WordOrderFour.Exact.Bridge
import WordOrderFour.Exact.Charge

namespace Exact
open Finset LayerStability
variable {m : ℕ}

def fastTest (U V : Finset (Fin m)) (p q : ℕ) (F K : Fin m → Fin m → ℕ) : Bool :=
  let f := Vector.ofFn fun i => Vector.ofFn (F i)
  let k := Vector.ofFn fun i => Vector.ofFn (K i)
  decide (passes U V p q (fun i j => (f[i.val])[j.val]) (fun i j => (k[i.val])[j.val]))

theorem fast_ok (U V : Finset (Fin m)) (p q : ℕ) (F K : Fin m → Fin m → ℕ) :
    fastTest U V p q F K = true → passes U V p q F K := by
  unfold fastTest
  dsimp only
  intro h
  have g := of_decide_eq_true h
  simpa only [Vector.getElem_ofFn,Fin.eta] using g

/-- An upper table for nested sets, a reference placement, the two endpoint
blocks, and the integers defining the mean, endpoint and stability factors. -/
structure Design (m : ℕ) where
  d : Table m
  M : Table m
  f : Rank m → Rank m
  x : Rank m
  y : Rank m
  z : Rank m
  w : Rank m
  U : Bool → Finset (Fin m)
  V : Bool → Finset (Fin m)
  r : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  a : ℕ
  q : ℕ

namespace Design
variable (P : Design m)

def upper (h l : Bool) : Table m := cap P.x P.y P.z P.w P.M h l P.r P.b
def left : Table m := prefixSum P.d P.f
def right : Table m := prefixSum P.d (fun i => P.f i.rev)
def off (m : ℕ) : Table m := prefixSum disc id

def price (h l : Bool) (i j : Fin m) : ℕ :=
  let x := i.castSucc
  let y := j.castSucc
  (P.A+P.B)*2*P.r*off m x y -
    (2*m*P.A*P.upper h l x y + m*P.B*(P.left x y+P.right x y))

def den (i j : Fin m) : ℕ :=
  let x := i.castSucc
  let y := j.castSucc
  2*P.r*off m x y - m*(P.left x y+P.right x y)

def valid : Prop :=
  (∀ h l, Disjoint (P.U h) (P.V l) ∧
   fastTest (P.U h) (P.V l) P.a P.q (P.price h l) P.den = true ∧
   fastTest (P.V l) (P.U h) P.a P.q (P.price h l) P.den = true ∧
   ∀ i j, scalePrice m P.A P.B P.r (pad (P.price h l) i j) (P.upper h l i j)
     (P.left i j) (P.right i j) (off m i j)) ∧
  (∀ i j, scaleMean m P.r (pad P.den i j) (P.left i j) (P.right i j) (off m i j))

instance : Decidable P.valid := by unfold valid; infer_instance

theorem from_tables
    (mpos : 0 < m) (apos : 0 < P.a) (bpos : 0 < P.q) (ap : 0 < P.A)
    (cb : (P.a:ℝ)/P.q ≤ (P.B:ℝ))
    (sym : ∀ i j, P.d i j = P.d j i) (diag : ∀ i, P.d i i = 0)
    (rows : ∀ i, ∑ j, P.d i j = P.r)
    (xy : P.x ≠ P.y) (zw : P.z ≠ P.w)
    (bij : Function.Bijective P.f)
    (checked : P.valid)
    {σ : Equiv.Perm (Rank m)} {p : Rank m → ℝ} {R L ε : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : Antitone (p ∘ σ))
    (lower : ∀ π : Equiv.Perm (Rank m), L ≤ realForm P.d (p ∘ π))
    (meanDef : R = (P.r:ℝ)/m * ((∑ i, p i)^2 - ∑ i, (p i)^2))
    (positive : L < R)
    (excess : ε = (R-realForm P.d p)/(R-L) + (P.B:ℝ)/P.A)
    {h l : Bool} (hi : h = false → P.d (σ P.x) (σ P.y) < P.b)
    (lo : l = false → P.d (σ P.z) (σ P.w) < P.b)
    (cost : ∀ i j, prefixSum P.d σ i j ≤ P.M i j) :
    p (σ 0) - p (σ (Fin.last m)) -
      max (mass (properGap (p ∘ σ)) (P.U h)) (mass (properGap (p ∘ σ)) (P.V l)) ≤
        (P.A:ℝ)/((P.a:ℝ)/P.q) * ε * (p (σ 0) - p (σ (Fin.last m))) := by
  let τ := Equiv.ofBijective P.f bij
  let ρ := Fin.revPerm.trans τ
  obtain ⟨dis,t,t',bnd⟩ := checked.1 h l
  have g := cap_ok sym diag rows xy zw hi lo cost
  have hl : ∀ i j, scalePrice m P.A P.B P.r (pad (P.price h l) i j)
      (prefixSum P.d σ i j) (P.left i j) (P.right i j) (off m i j) := by
    intro i j
    have e := bnd i j
    unfold scalePrice at *
    apply le_trans _ e
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (g i j)) _) _
  exact complete (τ:=τ) (ρ:=ρ) mpos apos bpos ap cb hp hs lower meanDef positive excess dis
    (fast_ok _ _ _ _ _ _ t) (fast_ok _ _ _ _ _ _ t') hl checked.2

end Design
end Exact

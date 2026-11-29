import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_684_aux

open BigOperators

abbrev C := ZMod 3

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) : Nat := (solutions p).card

theorem mem_solutions {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ solutions p ↔ p a := by
  classical
  simp [solutions]

theorem count_congr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) : count p = count q := by
  let f : (solutions p : Type) ≃ (solutions q : Type) :=
    { toFun := fun a => ⟨e a.val, (mem_solutions _ _).mpr ((h a.val).mp ((mem_solutions _ _).mp a.property))⟩
      invFun := fun b => ⟨e.symm b.val, (mem_solutions _ _).mpr ((h _).mpr (by
        simpa only [Equiv.apply_symm_apply] using (mem_solutions _ _).mp b.property))⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr f

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    count (fun x : A × B => p x.1 ∧ q x.2) = count p * count q := by
  let S := solutions p
  let T := solutions q
  let U := solutions (fun x : A × B => p x.1 ∧ q x.2)
  let e : (U : Type) ≃ Prod (↥S) (↥T) :=
    { toFun := fun a => ⟨⟨a.val.1,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).1⟩,
                         ⟨a.val.2,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val,a.2.val),(mem_solutions _ _).mpr
        ⟨(mem_solutions _ _).mp a.1.property,(mem_solutions _ _).mp a.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [U, S, T, count, Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr e

theorem count_split {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    count (fun x : A × B => p x.1 x.2) = ∑ a : A, count (p a) := by
  classical
  let e : (solutions (fun x : A × B => p x.1 x.2) : Type) ≃
      Σ a : A, (solutions (p a) : Type) :=
    { toFun := fun x =>
        have h := (mem_solutions (fun x : A × B => p x.1 x.2) x.val).mp x.property
        ⟨x.val.1, x.val.2, (mem_solutions (p x.val.1) x.val.2).mpr h⟩
      invFun := fun x =>
        ⟨(x.1,x.2.val),(mem_solutions (fun x : A × B => p x.1 x.2) (x.1,x.2.val)).mpr
          ((mem_solutions (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem count_zero {A : Type} [Fintype A] {p : A → Prop} (h : ∀ a, ¬p a) : count p = 0 := by
  have eq : solutions p = ∅ := by
    ext a
    simp [mem_solutions, h a]
  simp [count, eq]

theorem count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  have eq : solutions p = Finset.univ.filter p := by
    ext a
    simp [mem_solutions]
  rw [count, eq]

end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux
open Finset
open scoped Classical
namespace Hash
abbrev K := ZMod 3
abbrev Vec (n : ℕ) := Fin n → K
abbrev Bank (n m e : ℕ) := Fin m → Fin e → Vec n
def dot {n : ℕ} (r x : Vec n) := ∑ j,r j*x j
def value {m n e : ℕ} (H : Bank n m e) (i : Fin m) (x : Vec n) := fun k => dot (H i k) x
noncomputable def zeroes {m n e : ℕ} (H : Bank n m e) (x : Vec n) : Finset (Fin m) :=
  univ.filter fun i => value H i x=0
theorem dot_add {n : ℕ} (r x y : Vec n) : dot r (x+y)=dot r x+dot r y := by simp [dot,mul_add,sum_add_distrib]
theorem dot_sub {n : ℕ} (r x y : Vec n) : dot r (x-y)=dot r x-dot r y := by simp [dot,mul_sub,sum_sub_distrib]
theorem bump {n : ℕ} (r x : Vec n) (j : Fin n) (v : K) :
    dot (fun k => r k+(if j=k then v else 0)) x=dot r x+v*x j := by
  simp [dot,add_mul,sum_add_distrib,ite_mul]
noncomputable def index {m l : ℕ} (S : Finset (Fin m)) (sz : S.card=l) : ↥S ≃ Fin l :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans sz)
noncomputable def pivot {n : ℕ} (x : Vec n) (nz : x≠0) : Fin n :=
  Classical.choose (show ∃ j,x j≠0 by by_contra! h;exact nz (funext h))
theorem pivot_nonzero {n : ℕ} (x : Vec n) (nz : x≠0) : x (pivot x nz)≠0 :=
  Classical.choose_spec (show ∃ j,x j≠0 by by_contra! h;exact nz (funext h))
noncomputable def perturb {n m l e : ℕ} (H : Bank n m e) (x : Vec n) (nz : x≠0)
    (S : Finset (Fin m)) (sz : S.card=l) (F : Fin l → Fin e → K) : Bank n m e :=
  fun i k j => H i k j+(if hi : i∈S then if pivot x nz=j then F (index S sz ⟨i,hi⟩) k else 0 else 0)
theorem extract {n m l e : ℕ} (H : Bank n m e) (x : Vec n) (nz : x≠0)
    (S : Finset (Fin m)) (sz : S.card=l) (F : Fin l → Fin e → K) (zeros : S⊆zeroes H x)
    (i : ↥S) (k : Fin e) :
    dot (perturb H x nz S sz F i k) x=F (index S sz i) k*x (pivot x nz) := by
  have z : dot (H i k) x=0 := congrFun (mem_filter.mp (zeros i.property)).2 k
  have row : perturb H x nz S sz F i k=(fun j => H i k j+(if pivot x nz=j then F (index S sz i) k else 0)) := by
    funext j
    simp [perturb,i.property]
  rw [row,bump,z,zero_add]
theorem decode {n m l e : ℕ} {H H' : Bank n m e} {x : Vec n} (nz : x≠0)
    {S : Finset (Fin m)} (sz : S.card=l) {F F' : Fin l → Fin e → K}
    (zeros : S⊆zeroes H x) (zeros' : S⊆zeroes H' x)
    (eq : perturb H x nz S sz F=perturb H' x nz S sz F') : H=H' ∧ F=F' := by
  have same : F=F' := by
    funext j k
    let i := (index S sz).symm j
    have h := (extract H x nz S sz F zeros i k).symm.trans ((congrArg (fun h : Bank n m e => dot (h i k) x) eq).trans (extract H' x nz S sz F' zeros' i k))
    simpa [i] using (mul_right_cancel₀ (pivot_nonzero x nz) h)
  subst F'
  refine ⟨?_,rfl⟩
  funext i k j
  exact add_right_cancel (congrFun (congrFun (congrFun eq i) k) j)
theorem decode_eq {n m l e : ℕ} {H J : Bank n m e} {x y : Vec n} {S T : Finset (Fin m)}
    {F G : Fin l → Fin e → K} (nz : x≠0) (nz' : y≠0) (sz : S.card=l) (sz' : T.card=l)
    (sub : S⊆zeroes H x) (sub' : T⊆zeroes J y) (dx : x=y) (st : S=T)
    (eq : perturb H x nz S sz F=perturb J y nz' T sz' G) : H=J ∧ F=G := by
  subst y;subst T
  exact decode nz sz sub sub' eq
theorem family (n m : ℕ) (mp : 0 < m) :
    ∃ H : Bank n m (4*(n/m+2)),∀ x : Vec n,x≠0 → 4*(zeroes H x).card ≤ m := by
  classical
  let l := m/4+1
  let e := 4*(n/m+2)
  by_contra! bad
  have bad' (H : Bank n m e) : ∃ x : Vec n, x≠0 ∧ ∃ S : Finset (Fin m),S⊆zeroes H x ∧ S.card=l := by
    obtain ⟨x,nz,sz⟩ := bad H
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (s := zeroes H x) (n := l) (by dsimp [l];omega)
    exact ⟨x,nz,S,sub,card⟩
  choose x nz S sub sz using bad'
  let encode (a : Bank n m e × (Fin l → Fin e → K)) :
      Vec n × Finset (Fin m) × Bank n m e :=
    (x a.1,S a.1,perturb a.1 (x a.1) (nz a.1) (S a.1) (sz a.1) a.2)
  have inj : Function.Injective encode := by
    rintro ⟨H,F⟩ ⟨J,G⟩ eq
    have dx : x H=x J := congrArg Prod.fst eq
    have ss : S H=S J := congrArg (fun e => e.2.1) eq
    have code := congrArg (fun e => e.2.2) eq
    change perturb H (x H) (nz H) (S H) (sz H) F=perturb J (x J) (nz J) (S J) (sz J) G at code
    obtain ⟨same,filler⟩ := decode_eq (nz H) (nz J) (sz H) (sz J) (sub H) (sub J) dx ss code
    exact Prod.ext same filler
  have car := Fintype.card_le_of_injective encode inj
  have inequality : Fintype.card (Bank n m e)*(3^e)^l ≤ 3^n*2^m*Fintype.card (Bank n m e) := by
    simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card,mul_assoc,Vec] using car
  have pos : 0 < Fintype.card (Bank n m e) := Fintype.card_pos
  rw [Nat.mul_comm] at inequality
  have tiny := Nat.le_of_mul_le_mul_right inequality pos
  have hl : m < 4*l := by dsimp [l];omega
  have split := Nat.div_add_mod n m
  have rem := Nat.mod_lt n mp
  have nm : n < m*(n/m+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have step : m*(n/m+2) ≤ e*l := by
    dsimp [e]
    calc
      _ ≤ (4*l)*(n/m+2) := Nat.mul_le_mul_right _ hl.le
      _ = _ := by ring
  have expon : n+m < e*l := by
    have eq : m*(n/m+2)=m*(n/m+1)+m := by ring
    omega
  have cap : 3^n*2^m ≤ (3:ℕ)^(n+m) := by
    rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  rw [←pow_mul] at tiny
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 3) expon)) (tiny.trans cap)
end Hash
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux
open Finset
open scoped Classical
theorem diagonal_rank {X Z : Type} [Fintype X] [Fintype Z] (A : X → Z → ℚ) (B : Z → X → ℚ)
    (nz : ∀ x,(∑ z,A x z*B z x)≠0) (off : ∀ x y,x≠y → (∑ z,A x z*B z y)=0) :
    Fintype.card X ≤ Fintype.card Z := by
  classical
  have li : LinearIndependent ℚ A := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have col (z : Z) : ∑ x,c x*A x z=0 := by
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc z
    have all : ∑ x,c x*(∑ z,A x z*B z j)=0 := by
      simp_rw [Finset.mul_sum]
      rw [sum_comm];simp_rw [←mul_assoc,←sum_mul,col];simp
    rw [sum_eq_single j] at all
    · exact (mul_eq_zero.mp all).resolve_right (nz j)
    · intro b _ ne;rw [off b j ne,mul_zero]
    · simp
  simpa [Module.finrank_pi] using li.fintype_card_le_finrank
theorem polynomial_bound {X Z : Type} [Fintype X] [Fintype Z] (A : X → Z → ℕ) (B : Z → X → ℕ)
    (f : X → X → ℕ) (factor : ∀ x y,f x y=∑ z,A x z*B z y) (k : ℕ)
    (diag : ∀ x,k ≤ f x x) (off : ∀ x y,x≠y → f x y < k) :
    Fintype.card X ≤ (Fintype.card Z+1)^k := by
  classical
  let a (i : Fin k) (x : X) (z : Option Z) : ℚ := z.elim (-(i.val:ℚ)) (fun j => A x j)
  let b (y : X) (z : Option Z) : ℚ := z.elim 1 (fun j => B j y)
  let P (x y : X) := ∏ i : Fin k,((f x y:ℚ)-i.val)
  let U (x : X) (g : Fin k → Option Z) := ∏ i,a i x (g i)
  let V (g : Fin k → Option Z) (y : X) := ∏ i,b y (g i)
  have term (i : Fin k) (x y : X) : (f x y:ℚ)-i.val=∑ z,a i x z*b y z := by
    rw [Fintype.sum_option]
    simp only [a,b,Option.elim_none,Option.elim_some,mul_one]
    rw [factor];push_cast;ring
  have fac (x y : X) : P x y=∑ g,U x g*V g y := by
    dsimp only [P]
    simp_rw [term]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro g _
    exact prod_mul_distrib
  have rank := diagonal_rank U V (fun x => by
    rw [←fac]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (by exact_mod_cast (i.isLt.trans_le (diag x)).ne'))
    (fun x y ne => by
      rw [←fac];let i : Fin k := ⟨_,off x y ne⟩
      exact Finset.prod_eq_zero (i := i) (mem_univ _) (sub_self _))
  simpa using rank
theorem ratio_lower {n h D B : ℕ} (dp : 0 < D) (db : D ≤ B) (f : (Fin n → ZMod 3) → (Fin n → ZMod 3) → ℕ)
    (A : (Fin n → ZMod 3) → (Fin h → ZMod 3) → ℕ) (E : (Fin h → ZMod 3) → (Fin n → ZMod 3) → ℕ)
    (eq : ∀ x y,f x y=∑ z,A x z*E z y) (diag : ∀ x,8*D ≤ 4*f x x+D)
    (off : ∀ x y,x≠y → 4*f x y ≤ 5*D) : n/B ≤ 3*(h+1) := by
  let k := 5*D/4+1
  have rank := polynomial_bound A E f eq k (fun x => by have := diag x;dsimp [k];omega)
    (fun x y ne => by have := off x y ne;dsimp [k];omega)
  simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at rank
  have base : 3^h+1 ≤ (3:ℕ)^(h+1) := by rw [pow_succ];have : 0 < (3:ℕ)^h := pow_pos (by decide) _;omega
  have bound := rank.trans (Nat.pow_le_pow_left base k)
  rw [←pow_mul] at bound
  have lim := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp bound
  have scale : k ≤ 3*B := by dsimp [k];omega
  have q := Nat.mul_le_mul_left (h+1) scale
  apply Nat.div_le_of_le_mul
  nlinarith
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux.Cut
open Finset
open scoped Classical
abbrev W (n : ℕ) := Fin n → C
variable {n a b : ℕ}
abbrev V (n a : ℕ) := Fin (n+n) ⊕ Fin a
def shared (bag : Fin b → Finset (V n a)) (k : Fin b) (j : Fin a) := Sum.inr j ∈ bag k
def early (bag : Fin b → Finset (V n a)) (k : Fin b) (j : Fin a) := ∃ p < k,Sum.inr j ∈ bag p
variable (bag : Fin b → Finset (V n a)) (k : Fin b)
abbrev S := {j : Fin a // shared bag k j}
abbrev L := {j : Fin a // ¬shared bag k j ∧ early bag k j}
abbrev R := {j : Fin a // ¬shared bag k j ∧ ¬early bag k j}
noncomputable def join (z : S bag k → C) (l : L bag k → C) (r : R bag k → C) (j : Fin a) :=
  if s : shared bag k j then z ⟨j,s⟩ else if e : early bag k j then l ⟨j,s,e⟩ else r ⟨j,s,e⟩
noncomputable def split : (Fin a → C) ≃ (S bag k → C) × ((L bag k → C) × (R bag k → C)) where
  toFun f := (fun i => f i.val,fun i => f i.val,fun i => f i.val)
  invFun p := join bag k p.1 p.2.1 p.2.2
  left_inv f := by funext j;by_cases s : shared bag k j <;> by_cases e : early bag k j <;> simp [join,s,e]
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact dif_pos i.property
    · simp [join,i.property.1,i.property.2]
    · simp [join,i.property.1,i.property.2]
def edgesAt (G : SimpleGraph (V n a)) (p : Fin b) (c : V n a → C) :=
  ∀ v∈bag p,∀ w∈bag p,G.Adj v w → c v≠c w
theorem edges_congr (G : SimpleGraph (V n a)) (p : Fin b) {c e : V n a → C}
    (same : ∀ v∈bag p,c v=e v) : edgesAt bag G p c ↔ edgesAt bag G p e := by
  unfold edgesAt
  constructor <;> intro h v hv w hw edge
  · rw [←same v hv,←same w hw];exact h _ hv _ hw edge
  · rw [same v hv,same w hw];exact h _ hv _ hw edge
noncomputable def coloring (x y : W n) (z : S bag k → C) (l : L bag k → C) (r : R bag k → C) : V n a → C :=
  Sum.elim (Fin.addCases x y) (join bag k z l r)
theorem factor (np : 0 < n) (G : SimpleGraph (V n a)) (w : ℕ) (mark : Fin (n+n) → Fin b)
    (mono : StrictMono mark) (pins : ∀ i p,Sum.inl i∈bag p ↔ p=mark i)
    (width : ∀ p,(bag p).card ≤ w) (cover : ∀ v q,G.Adj v q → ∃ p,v∈bag p ∧ q∈bag p)
    (conv : ∀ i j k,i ≤ j → j ≤ k → ∀ v,v∈bag i → v∈bag k → v∈bag j) :
    ∃ h ≤ w,∃ (A : W n → W h → ℕ) (B : W h → W n → ℕ),∀ x y,
      count (fun f : Fin a → C => ∀ v q,G.Adj v q → Sum.elim (Fin.addCases x y) f v≠Sum.elim (Fin.addCases x y) f q)=
      ∑ z,A x z*B z y := by
  classical
  let k := mark (Fin.natAdd n (⟨0,np⟩ : Fin n))
  let h := Fintype.card (S bag k)
  have inj : Function.Injective (fun j : S bag k => (⟨Sum.inr j.val,j.property⟩ : ↥(bag k))) := by
    intro i j eq;exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val eq))
  have wh : h ≤ w := (Fintype.card_le_of_injective _ inj).trans (by simpa using width k)
  let E : (S bag k → C) ≃ W h := (Fintype.equivFin _).arrowCongr (Equiv.refl _)
  let left (x : W n) (z : S bag k → C) (l : L bag k → C) :=
    ∀ p < k,edgesAt bag G p (coloring bag k x 0 z l 0)
  let right (y : W n) (z : S bag k → C) (r : R bag k → C) :=
    ∀ p,k ≤ p → edgesAt bag G p (coloring bag k 0 y z 0 r)
  refine ⟨h,wh,fun x z => count (left x (E.symm z)),fun z y => count (right y (E.symm z)),?_⟩
  intro x y
  have both (z : S bag k → C) (l : L bag k → C) (r : R bag k → C) :
      (∀ v q,G.Adj v q → coloring bag k x y z l r v≠coloring bag k x y z l r q) ↔ left x z l ∧ right y z r := by
    have pre (p : Fin b) (pk : p < k) : edgesAt bag G p (coloring bag k x y z l r) ↔ edgesAt bag G p (coloring bag k x 0 z l 0) := by
      apply edges_congr
      intro v hv
      cases v with
      | inl i =>
        obtain ⟨i,rfl⟩|⟨j,rfl⟩ := Fin.addCases (motive := fun i : Fin (n+n) => (∃ u : Fin n,u.castAdd n=i) ∨ (∃ u : Fin n,Fin.natAdd n u=i)) (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) i
        · simp [coloring]
        · have ge : k ≤ mark (Fin.natAdd n j) := mono.monotone (by apply Fin.le_iff_val_le_val.mpr;simp)
          exact (pk.not_ge ((pins _ _).mp hv ▸ ge)).elim
      | inr i =>
        have e : early bag k i := ⟨p,pk,hv⟩
        by_cases sh : shared bag k i <;> simp [coloring,join,sh,e]
    have post (p : Fin b) (kp : k ≤ p) : edgesAt bag G p (coloring bag k x y z l r) ↔ edgesAt bag G p (coloring bag k 0 y z 0 r) := by
      apply edges_congr
      intro v hv
      cases v with
      | inl i =>
        obtain ⟨i,rfl⟩|⟨j,rfl⟩ := Fin.addCases (motive := fun i : Fin (n+n) => (∃ u : Fin n,u.castAdd n=i) ∨ (∃ u : Fin n,Fin.natAdd n u=i)) (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) i
        · have lt : mark (i.castAdd n) < k := mono (by apply Fin.lt_iff_val_lt_val.mpr;simpa using i.isLt)
          exact (lt.not_ge ((pins _ _).mp hv ▸ kp)).elim
        · simp only [coloring,Sum.elim_inl,Fin.addCases_right]
      | inr i =>
        by_cases sh : shared bag k i
        · simp [coloring,join,sh]
        · have e : ¬early bag k i := by
            rintro ⟨u,uk,hu⟩
            exact sh (conv u k p uk.le kp _ hu hv)
          simp [coloring,join,sh,e]
    constructor
    · intro all
      exact ⟨fun p pk => (pre p pk).mp (fun v _ q _ => all v q),fun p kp => (post p kp).mp (fun v _ q _ => all v q)⟩
    · rintro ⟨le,ri⟩ v q ad
      obtain ⟨p,hv,hq⟩ := cover v q ad
      rcases lt_or_ge p k with pk|kp
      · exact (pre p pk).mpr (le p pk) v hv q hq ad
      · exact (post p kp).mpr (ri p kp) v hv q hq ad
  let P (u : (S bag k → C) × ((L bag k → C) × (R bag k → C))) := left x u.1 u.2.1 ∧ right y u.1 u.2.2
  calc
    _ = count P := by
      apply count_congr (split bag k)
      intro f
      let u := split bag k f
      have eq : join bag k u.1 u.2.1 u.2.2=f := (split bag k).symm_apply_apply _
      rw [←eq] at ⊢
      change _ ↔ P ((split bag k) ((split bag k).symm u))
      rw [Equiv.apply_symm_apply]
      exact both u.1 u.2.1 u.2.2
    _ = ∑ z : S bag k → C,count (left x z)*count (right y z) := by
      rw [show count P=∑ z,count (fun v : (L bag k → C) × (R bag k → C) => left x z v.1 ∧ right y z v.2) from count_split (fun z (v : (L bag k → C) × (R bag k → C)) => left x z v.1 ∧ right y z v.2)]
      simp_rw [count_prod]
    _ = _ := by simpa using E.sum_comp (fun z => count (left x (E.symm z))*count (right y (E.symm z)))
end PEqualNP.Outside.L_pcx_684_aux.Cut

namespace PEqualNP.Outside.L_pcx_684_aux
open Finset
open scoped Classical
open Cut
variable {n h : ℕ}
theorem pack_lower (A : W n → W h → ℝ) (B : W h → W n → ℝ) (R : W n → W n → ℝ)
    (factor : ∀ x y,R x y=∑ z,A x z*B z y)
    (global : ∀ x y,3/2 ≤ R x y ∧ R x y ≤ 9/2)
    (diag : ∀ x,7/2 ≤ R x x) (off : ∀ x y,x≠y → R x y ≤ 5/2) :
    Nat.log 3 (n+1) ≤ h+2 := by
  classical
  let generators : Option (W h) → (W n → ℝ) := fun k => k.elim (fun _ => 1) B
  let V := Submodule.span ℝ (Set.range generators)
  have memB (z : W h) : B z∈V := Submodule.subset_span ⟨some z,rfl⟩
  have mem1 : (fun _ : W n => (1:ℝ))∈V := Submodule.subset_span ⟨none,rfl⟩
  let center (x : W n) : W n → ℝ := fun y => R x y-3
  have centered (x : W n) : center x∈V := by
    have eq : center x = (∑ z,A x z • B z) - (3:ℝ) • (fun _ => (1:ℝ)) := by
      funext y
      simp [center,factor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [eq]
    exact V.sub_mem (V.sum_mem fun z _ => V.smul_mem _ (memB z)) (V.smul_mem _ mem1)
  let c (x : W n) : V := ⟨center x,centered x⟩
  have radius (x : W n) : ‖c x‖ ≤ 2 := by
    change ‖center x‖ ≤ 2
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro y
    obtain ⟨lo,hi⟩ := global x y
    change |R x y-3| ≤ 2
    rw [abs_le];constructor <;> linarith
  have sep (x y : W n) (ne : x≠y) : 1 ≤ ‖c x-c y‖ := by
    have lo := diag x
    have hi := off y x ne.symm
    have q : 1 ≤ ‖(center x-center y) x‖ := by
      change 1 ≤ |(R x x-3)-(R y x-3)|
      exact (show (1:ℝ) ≤ (R x x-3)-(R y x-3) by linarith).trans (le_abs_self _)
    exact q.trans (norm_le_pi_norm _ x)
  have inj : Function.Injective c := by
    intro x y eq
    by_contra ne
    have z := sep x y ne
    rw [eq,sub_self,norm_zero] at z
    norm_num at z
  have pack := Besicovitch.card_le_of_separated (univ.image c)
    (by intro v hv;obtain ⟨x,_,rfl⟩ := mem_image.mp hv;exact radius x)
    (by intro v hv w hw ne;obtain ⟨x,_,rfl⟩ := mem_image.mp hv;obtain ⟨y,_,rfl⟩ := mem_image.mp hw;exact sep x y (fun e => ne (congrArg c e)))
  have dim : Module.finrank ℝ V ≤ 3^h+1 := by simpa [W,V,Set.finrank,C,ZMod.card] using (finrank_range_le_card (R := ℝ) generators)
  have num : 3^n ≤ (5:ℕ)^(3^h+1) := by
    have aux := pack.trans (Nat.pow_le_pow_right (by decide) dim)
    simpa [Finset.card_image_of_injective _ inj,W,C,ZMod.card] using aux
  have bound := num.trans (Nat.pow_le_pow_left (by decide : 5 ≤ (3:ℕ)^2) (3^h+1))
  rw [←pow_mul] at bound
  have lo := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp bound
  have p : 0 < (3:ℕ)^h := pow_pos (by decide) _
  apply (Nat.log_le_clog _ _).trans
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  norm_num
  omega
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux
open Cut Finset
open scoped Classical
noncomputable def target {n : ℕ} (x y : W n) : ℕ := if x=y then 2 else 1
theorem log_factor {n h D : ℕ} (pos : 0 < D) (f : W n → W n → ℕ)
    (A₀ : W n → W h → ℕ) (B₀ : W h → W n → ℕ) (factor : ∀ x y,f x y=∑ z,A₀ x z*B₀ z y)
    (approx : ∀ x y,4*f x y ≤ 4*(D*target x y)+D ∧ 4*(D*target x y) ≤ 4*f x y+D) :
    Nat.log 3 (n+1) ≤ h+2 := by
  let A (x : W n) (z : W h) : ℝ := A₀ x z
  let B (z : W h) (y : W n) : ℝ := B₀ z y
  have dpos : (0:ℝ) < D := by exact_mod_cast pos
  have realEq (x y : W n) : (f x y:ℝ)=∑ z,A x z*B z y := by dsimp only [A,B];exact_mod_cast factor x y
  let R (x y : W n) := 2*(f x y:ℝ)/(D:ℝ)
  have l (x y : W n) : 2*(target x y:ℝ)-1/2 ≤ R x y := by
    apply (le_div_iff₀ dpos).mpr
    have b : 4*((D:ℝ)*(target x y:ℝ)) ≤ 4*(f x y:ℝ)+D := by exact_mod_cast (approx x y).2
    linarith
  have u (x y : W n) : R x y ≤ 2*(target x y:ℝ)+1/2 := by
    apply (div_le_iff₀ dpos).mpr
    have b : 4*(f x y:ℝ) ≤ 4*((D:ℝ)*(target x y:ℝ))+D := by exact_mod_cast (approx x y).1
    linarith
  apply pack_lower (fun x z => (2/(D:ℝ))*A x z) B R
  · intro x y;unfold R;rw [realEq]
    simp only [mul_assoc,←Finset.mul_sum]
    ring
  · intro x y
    have lo := l x y
    have hi := u x y
    by_cases eq : x=y
    · subst y;norm_num [target] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
    · norm_num [target,eq] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
  · intro x;have lo := l x x;norm_num [target] at lo ⊢;linarith
  · intro x y ne;have hi := u x y;norm_num [target,ne] at hi ⊢;linarith

def Layout (t w size : ℕ) (F : W t → ℕ) :=
  ∃ (a b : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a)) (bag : Fin b → Finset (Fin t ⊕ Fin a)) (mark : Fin t → Fin b),
    a+b ≤ size ∧ (∀ j,(bag j).card ≤ w) ∧ (∀ v,∃ j,v∈bag j) ∧
    (∀ v u,G.Adj v u → ∃ j,v∈bag j ∧ u∈bag j) ∧
    (∀ i j k,i ≤ j → j ≤ k → ∀ v,v∈bag i → v∈bag k → v∈bag j) ∧
    StrictMono mark ∧ (∀ i j,Sum.inl i∈bag j ↔ j=mark i) ∧
    ∀ x,F x=count (fun f : Fin a → C => ∀ v u,G.Adj v u → Sum.elim x f v≠Sum.elim x f u)
theorem lower {n w size D B : ℕ} (pos : 0 < D) (db : D ≤ B) (F : W (n+n) → ℕ)
    (layout : Layout (n+n) w size F)
    (acc : ∀ x y : W n,4*F (Fin.addCases x y) ≤ 4*(D*target x y)+D ∧
      4*(D*target x y) ≤ 4*F (Fin.addCases x y)+D) :
    1+Nat.log 3 (n+1)+n/B ≤ 6*(w+1) := by
  by_cases nz : n=0
  · subst n;simp;omega
  have np : 0 < n := Nat.pos_of_ne_zero nz
  obtain ⟨a,b,G,bag,mark,_,width,_,cover,conv,mono,pins,eval⟩ := layout
  obtain ⟨h,hw,A,E,fact⟩ := Cut.factor bag np G w mark mono pins width cover conv
  let f (x y : W n) := F (Fin.addCases x y)
  have eq (x y : W n) : f x y=∑ z,A x z*E z y := (eval _).trans (fact x y)
  have log := log_factor pos f A E eq acc
  have ratio := ratio_lower pos db f A E eq (fun x => by have := (acc x x).2;simp [target] at this;dsimp [f];omega)
    (fun x y ne => by have := (acc x y).1;simp [target,ne] at this;dsimp [f];omega)
  omega
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux
abbrev Color := ZMod 3
abbrev Tuple (r : ℕ) := Fin r → Color
def compatible {r : ℕ} (x y : Tuple r) := ∀ j,x j≠y j
def proper {r : ℕ} (f : Tuple r → Color) := ∀ x y, compatible x y → f x≠f y

lemma third_exists : ∀ a b : Color, ∃ c : Color, c≠a ∧ c≠b := by decide +kernel
lemma add_row {a b : Color} (h : a≠b) (x : Color) : x+a≠x+b := fun e => h (add_left_cancel e)
lemma adjacent_slices : ∀ f g : Color → Color,
    (∀ a b,a≠b → f a≠g b) → Function.Bijective f → g=f := by decide +kernel
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 20000 in
lemma triangle_slice : ∀ f g h : Color → Color,
    (∀ a b,a≠b → f a≠g b) → (∀ a b,a≠b → g a≠h b) → (∀ a b,a≠b → h a≠f b) →
    (∀ a,f a=f 0) ∨ Function.Bijective f := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem projection (r : ℕ) (f : Tuple r → Color) (legal : proper f) :
    ∃ i : Fin r, ∃ perm : Color ≃ Color, ∀ x,f x=perm (x i) := by
  classical
  induction r with
  | zero =>
    have bad := legal (fun _ => 0) (fun _ => 0) (fun j => j.elim0)
    exact (bad rfl).elim
  | succ r ih =>
    let row (x : Tuple r) (a : Color) := f (Fin.cons a x)
    have adj {x y : Tuple r} (h : compatible x y) :
        ∀ a b : Color,a≠b → row x a≠row y b := by
      intro a b ab
      apply legal
      unfold compatible
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using ab
      · simpa using h i
    have homogeneous (x : Tuple r) : (∀ a,row x a=row x 0) ∨ Function.Bijective (row x) := by
      let y : Tuple r := fun i => x i+1
      let z : Tuple r := fun i => x i+2
      apply triangle_slice (row x) (row y) (row z)
      · exact adj (fun i => by simp [y])
      · exact adj (fun i => add_row (by decide : (1:Color)≠2) (x i))
      · exact adj (fun i => by simpa [z] using (show (2 : Color)≠0 by decide))
    by_cases ex : ∃ x, Function.Bijective (row x)
    · obtain ⟨x,hx⟩ := ex
      let perm := Equiv.ofBijective (row x) hx
      have equal (y : Tuple r) : row y=row x := by
        let z : Tuple r := fun i => (third_exists (x i) (y i)).choose
        have xz : compatible x z := fun i => ((third_exists (x i) (y i)).choose_spec.1).symm
        have zy : compatible z y := fun i => (third_exists (x i) (y i)).choose_spec.2
        have hz := adjacent_slices (row x) (row z) (adj xz) hx
        exact (adjacent_slices (row z) (row y) (adj zy) (hz ▸ hx)).trans hz
      refine ⟨0,perm,?_⟩
      intro u
      have e := congrFun (equal (Fin.tail u)) (u 0)
      simpa [row,perm] using e
    · have const (x : Tuple r) (a : Color) : row x a=row x 0 :=
        ((homogeneous x).resolve_right fun h => ex ⟨x,h⟩) a
      let g (x : Tuple r) := row x 0
      have hg : proper g := by
        intro x y xy
        have ne := adj xy 0 1 (by decide)
        rwa [const y 1] at ne
      obtain ⟨i,perm,hp⟩ := ih g hg
      refine ⟨i.succ,perm,?_⟩
      intro u
      have h := (const (Fin.tail u) (u 0)).trans (hp (Fin.tail u))
      simpa [row,Fin.tail] using h
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux
namespace CSP
open scoped Classical
variable {r : ℕ}
abbrev Table (r : ℕ) := Tuple r → Color
def edge (a b : Table r) := ∀ i,a i≠b i
def properTable (c : Table r → Color) := ∀ a b,edge a b → c a≠c b
def pin (c : Table r → Color) (a : Table r) (v : Color) := ∀ b,edge a b → v≠c b
theorem three_values : ∀ a b c d : Color, (a==b || a==c || d==b || d==c || b==c || a==d)=true := by decide +kernel
theorem pin_eq {c : Table r → Color} (h : properTable c) (a : Table r) (v : Color) : pin c a v ↔ v=c a := by
  constructor
  · intro hp
    let b : Table r := fun i => a i+1
    let d : Table r := fun i => a i+2
    have ab : edge a b := fun i => by simp [b]
    have ad : edge a d := fun i => by simp [d];decide
    have bd : edge b d := fun i => add_row (by decide : (1:Color)≠2) _
    simpa [Bool.or_eq_true,hp _ ab,hp _ ad,h _ _ ab,h _ _ ad,h _ _ bd] using three_values v (c b) (c d) (c a)
  · rintro rfl b e;exact h _ _ e
theorem projectTable (c : Table r → Color) (h : properTable c) :
    ∃ i : Tuple r,∃ e : Color ≃ Color,∀ s,c s=e (s i) := by
  classical
  let E := Fintype.equivFin (Tuple r)
  let f (x : Tuple (Fintype.card (Tuple r))) := c (fun i => x (E i))
  obtain ⟨j,e,hp⟩ := projection _ f (fun a b h' => h _ _ (fun k => h' (E k)))
  exact ⟨E.symm j,e,fun s => by simpa [f] using hp (fun k => s (E.symm k))⟩
theorem determine (c : Table r → Color) (h : properTable c) (e : Color ≃ Color) (u : Tuple r)
    (pal : ∀ k,pin c (fun _ => k) (e k)) (inputs : ∀ j,pin c (fun i => i j) (e (u j))) :
    c=fun site => e (site u) := by
  obtain ⟨i,d,eq⟩ := projectTable c h
  have ed : e=d := Equiv.ext fun k => ((pin_eq h _ _).mp (pal k)).trans (eq _)
  subst d
  have ii : u=i := funext fun j => e.injective (((pin_eq h _ _).mp (inputs j)).trans (eq _))
  subst i
  exact funext eq
variable {X S J : Type} (vars : J → Fin r → X ⊕ S) (R : J → Tuple r → Prop)
abbrev Aux (S J : Type) (r : ℕ) := S ⊕ (Color ⊕ (J × Table r))
abbrev Vert (X S J : Type) (r : ℕ) := X ⊕ Aux S J r
def port : X ⊕ S → Vert X S J r := Sum.elim Sum.inl (fun s => .inr (.inl s))
def pal (k : Color) : Vert X S J r := .inr (.inr (.inl k))
def node (j : J) (k : Table r) : Vert X S J r := .inr (.inr (.inr (j,k)))
noncomputable def test (j : J) : Table r := fun i => if R j i then 0 else 1
inductive Link : Vert X S J r → Vert X S J r → Prop
  | triangle (a b : Color) (ne : a≠b) : Link (pal a) (pal b)
  | internal (j : J) (a b : Table r) (e : edge a b) : Link (node j a) (node j b)
  | setPal (j : J) (k : Color) (s : Table r) (e : edge (fun _ => k) s) : Link (pal k) (node j s)
  | read (j : J) (k : Fin r) (s : Table r) (e : edge (fun i => i k) s) : Link (port (vars j k)) (node j s)
  | requireTrue (j : J) (s : Table r) (e : edge (test R j) s) : Link (pal 0) (node j s)
theorem link_ne {v w} (h : Link vars R v w) : v≠w := by
  cases h with
  | triangle a b ne => simpa [pal] using ne
  | internal j a b e =>
    intro eq
    have ab : a=b := by simpa [node] using eq
    exact e (fun _ => 0) (congrFun ab _)
  | setPal => simp [pal,node]
  | read j k s _ => cases e : vars j k <;> simp [port,node]
  | requireTrue => simp [pal,node]
def graph : SimpleGraph (Vert X S J r) where
  Adj v w := Link vars R v w ∨ Link vars R w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => link_ne vars R e rfl) (fun e => link_ne vars R e rfl)⟩
def valid (c : Vert X S J r → Color) := ∀ v w,(graph vars R).Adj v w → c v≠c w
def input (x : X → Color) (a : S → Color) (e : Color ≃ Color) (j : J) : Tuple r :=
  fun k => (vars j k).elim (fun i => e.symm (x i)) a
def satisfied (x : X → Color) (a : S → Color) (e : Color ≃ Color) := ∀ j,R j (input vars x a e j)
def paint (x : X → Color) (a : S → Color) (e : Color ≃ Color) : Vert X S J r → Color
  | .inl i => x i
  | .inr (.inl s) => e (a s)
  | .inr (.inr (.inl k)) => e k
  | .inr (.inr (.inr (j,s))) => e (s (input vars x a e j))
theorem paint_port (x : X → Color) (a : S → Color) (e : Color ≃ Color) (j : J) (k : Fin r) :
    paint vars x a e (port (vars j k))=e (input vars x a e j k) := by
  cases h : vars j k <;> simp [paint,input,port,h]
theorem paint_valid (x : X → Color) (a : S → Color) (e : Color ≃ Color) (sat : satisfied vars R x a e) :
    valid vars R (paint vars x a e) := by
  have one {v w} (h : Link vars R v w) : paint vars x a e v≠paint vars x a e w := by
    cases h with
    | triangle i j ne => exact e.injective.ne ne
    | internal j s t edge => exact e.injective.ne (edge _)
    | setPal j k s edge => exact e.injective.ne (edge (input vars x a e j))
    | read j k s edge => rw [paint_port];exact e.injective.ne (edge _)
    | requireTrue j s edge =>
      have ne := edge (input vars x a e j)
      simp [test,sat j] at ne
      exact e.injective.ne ne
  exact fun _ _ h => h.elim one (fun h => (one h).symm)
end CSP
end PEqualNP.Outside.L_pcx_684_aux

namespace PEqualNP.Outside.L_pcx_684_aux.CSP
open Finset
open scoped Classical
variable {X S J : Type} {r : ℕ} (vars : J → Fin r → X ⊕ S) (R : J → Tuple r → Prop)
theorem classify (x : X → Color) (y : Aux S J r → Color) (h : valid vars R (Sum.elim x y)) :
    ∃ (e : Color ≃ Color) (a : S → Color),satisfied vars R x a e ∧ Sum.elim x y=paint vars x a e := by
  let c := Sum.elim x y
  have one {v w} (link : Link vars R v w) : c v≠c w := h _ _ (.inl link)
  have inj : Function.Injective (fun k => c (pal k)) := by
    intro i j eq;by_contra ne;exact one (.triangle i j ne) eq
  let e := Equiv.ofBijective _ inj.bijective_of_finite
  let a (s : S) := e.symm (y (.inl s))
  have input_eq (j : J) (k : Fin r) : e (input vars x a e j k)=c (port (vars j k)) := by
    cases v : vars j k <;> simp [input,v,c,port,a]
  have pr (j : J) : properTable (fun t => c (node j t)) :=
    fun s t ed => one (.internal j s t ed)
  have loc (j : J) : (fun s => c (node j s))=fun s => e (s (input vars x a e j)) := by
    apply determine _ (pr j)
    · intro k s ed;exact one (.setPal j k s ed)
    · intro k s ed;rw [input_eq];exact one (.read j k s ed)
  refine ⟨e,a,?_,?_⟩
  · intro j
    have z := (pin_eq (pr j) (test R j) (e 0)).mp (fun s ed => one (.requireTrue j s ed))
    have eq := e.injective (z.trans (congrFun (loc j) (test R j)))
    by_contra bad
    simp [test,bad] at eq
  · funext v
    rcases v with xi|v
    · rfl
    rcases v with s|v
    · exact (e.apply_symm_apply _).symm
    rcases v with k|⟨j,s⟩
    · rfl
    · exact congrFun (loc j) s
variable [Fintype S] [Fintype J]
noncomputable def semantic (x : X → Color) :=
  univ.filter (fun w : (Color ≃ Color) × (S → Color) => satisfied vars R x w.2 w.1)
theorem count (x : X → Color) :
    (univ.filter (fun y : Aux S J r → Color => valid vars R (Sum.elim x y))).card=(semantic vars R x).card := by
  classical
  let L := univ.filter (fun y : Aux S J r → Color => valid vars R (Sum.elim x y))
  let mk (w : ↥(semantic vars R x)) : ↥L := ⟨fun v => paint vars x w.val.2 w.val.1 (.inr v),by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have eq : Sum.elim x (fun v => paint vars x w.val.2 w.val.1 (.inr v))=paint vars x w.val.2 w.val.1 := by
      funext v;cases v <;> rfl
    rw [eq];exact paint_valid vars R x _ _ (mem_filter.mp w.property).2⟩
  have inj : Function.Injective mk := by
    intro u v eq
    have ev := congrArg Subtype.val eq
    have palEq : u.val.1=v.val.1 := Equiv.ext fun k => congrFun ev (.inr (.inl k))
    apply Subtype.ext;apply Prod.ext palEq
    funext s
    have es : u.val.1 (u.val.2 s)=v.val.1 (v.val.2 s) := congrFun ev (.inl s)
    rw [palEq] at es;exact v.val.1.injective es
  have onto : Function.Surjective mk := by
    intro sol
    obtain ⟨e,a,sat,eq⟩ := classify vars R x sol.val (mem_filter.mp sol.property).2
    exact ⟨⟨(e,a),mem_filter.mpr ⟨mem_univ _,sat⟩⟩,Subtype.ext (funext fun v => (congrFun eq (.inr v)).symm)⟩
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective mk ⟨inj,onto⟩)).symm
noncomputable def quantity (k : ℕ) (G : SimpleGraph (X ⊕ Fin k)) (x : X → Color) :=
  (univ.filter fun a : Fin k → Color => ∀ v w,G.Adj v w → Sum.elim x a v≠Sum.elim x a w).card
noncomputable def numericGraph : SimpleGraph (X ⊕ Fin (Fintype.card (Aux S J r))) :=
  (graph vars R).comap (Equiv.sumCongr (Equiv.refl X) (Fintype.equivFin (Aux S J r))).symm
theorem numeric_count (x : X → Color) : quantity _ (numericGraph vars R) x=(semantic vars R x).card := by
  classical
  let e := Fintype.equivFin (Aux S J r)
  let P := Equiv.sumCongr (Equiv.refl X) e
  let G := numericGraph vars R
  let L := univ.filter fun a : Fin (Fintype.card (Aux S J r)) → Color => ∀ v w,G.Adj v w → Sum.elim x a v≠Sum.elim x a w
  let M := univ.filter fun a : Aux S J r → Color => valid vars R (Sum.elim x a)
  have good (a : Fin (Fintype.card (Aux S J r)) → Color) : a∈L ↔ (fun i => a (e i))∈M := by
    simp only [L,M,mem_filter,mem_univ,true_and]
    have col (v : Vert X S J r) : Sum.elim x a (P v)=Sum.elim x (fun i => a (e i)) v := by cases v <;> rfl
    constructor
    · intro h v w ed;rw [←col,←col];apply h
      change (graph vars R).Adj (P.symm (P v)) (P.symm (P w));simpa using ed
    · intro h v w ed
      change (graph vars R).Adj (P.symm v) (P.symm w) at ed
      have ne := h _ _ ed
      rw [←col,←col] at ne
      simpa using ne
  let f (a : ↥L) : ↥M := ⟨_,(good a.val).mp a.property⟩
  have inj : Function.Injective f := by
    intro a b eq;apply Subtype.ext;funext i
    simpa [f] using congrFun (congrArg Subtype.val eq) (e.symm i)
  have onto : Function.Surjective f := by
    intro a
    let y (j : Fin (Fintype.card (Aux S J r))) := a.val (e.symm j)
    have eq : (fun i => y (e i))=a.val := by funext i;simp [y]
    exact ⟨⟨y,(good y).mpr (eq.symm ▸ a.property)⟩,Subtype.ext eq⟩
  have car := Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  exact (show L.card=M.card by simpa using car).trans (count vars R x)
end PEqualNP.Outside.L_pcx_684_aux.CSP

namespace PEqualNP.Outside.L_pcx_684_aux.Scheduling
open Finset CSP
open scoped Classical
variable {t N ar : ℕ} {S J : Type} [Fintype S] [Fintype J]
structure Plan (args : J → Fin ar → Fin t ⊕ S) (N : ℕ) where
  start : Fin N
  mark : Fin t → Fin N
  mono : StrictMono mark
  time : J → Fin N
  live : Fin N → Finset S
  reaches : ∀ s,∃ p,s∈live p
  interval : ∀ i j k,i ≤ j → j ≤ k → ∀ s,s∈live i → s∈live k → s∈live j
  meets : ∀ j k,(args j k).elim (fun i => mark i=time j) (fun s => s∈live (time j))
variable {args : J → Fin ar → Fin t ⊕ S} (P : Plan args N)
noncomputable def gates (p : Fin N) := univ.filter (fun j => P.time j=p)
noncomputable def terminals (p : Fin N) := univ.filter (fun i => P.mark i=p)
noncomputable def bag (p : Fin N) : Finset (Vert (Fin t) S J ar) :=
  (terminals P p).disjSum ((P.live p).disjSum (univ.disjSum ((gates P p) ×ˢ (univ : Finset (Table ar)))))
theorem terminal (i : Fin t) (p : Fin N) : Sum.inl i∈bag P p ↔ P.mark i=p := by simp [bag,terminals]
theorem secret (s : S) (p : Fin N) : (Sum.inr (.inl s) : Vert (Fin t) S J ar)∈bag P p ↔ s∈P.live p := by simp [bag]
theorem palette (col : Color) (p : Fin N) : (pal col : Vert (Fin t) S J ar)∈bag P p := by simp [bag,pal]
theorem gadget (j : J) (s : Table ar) (p : Fin N) : node j s∈bag P p ↔ P.time j=p := by simp [bag,node,gates]
theorem all_vertices (v : Vert (Fin t) S J ar) : ∃ p,v∈bag P p := by
  rcases v with i|v
  · exact ⟨_,(terminal P ..).mpr rfl⟩
  rcases v with s|v
  · obtain ⟨p,hp⟩ := P.reaches s;exact ⟨p,(secret P ..).mpr hp⟩
  rcases v with c|⟨j,s⟩
  · exact ⟨P.start,palette P ..⟩
  · exact ⟨_,(gadget P ..).mpr rfl⟩
theorem edges (rel : J → Tuple ar → Prop) {u v : Vert (Fin t) S J ar} (adj : (graph args rel).Adj u v) :
    ∃ p,u∈bag P p ∧ v∈bag P p := by
  have link {u v} (e : Link args rel u v) : ∃ p,u∈bag P p ∧ v∈bag P p := by
    cases e with
    | triangle i j _ => exact ⟨P.start,palette P ..,palette P ..⟩
    | internal j s u _ => exact ⟨_,(gadget P ..).mpr rfl,(gadget P ..).mpr rfl⟩
    | setPal j k s _ => exact ⟨_,palette P ..,(gadget P ..).mpr rfl⟩
    | requireTrue j s _ => exact ⟨_,palette P ..,(gadget P ..).mpr rfl⟩
    | read j k s _ =>
      refine ⟨P.time j,?_,(gadget P ..).mpr rfl⟩
      have ok := P.meets j k
      cases h : args j k with
      | inl i => exact (terminal P ..).mpr (by simpa only [h,Sum.elim_inl] using ok)
      | inr s => exact (secret P ..).mpr (by simpa only [h,Sum.elim_inr] using ok)
  rcases adj with e|e
  · exact link e
  · obtain ⟨p,hv,hu⟩ := link e;exact ⟨p,hu,hv⟩
theorem convex {i j k : Fin N} (ij : i ≤ j) (jk : j ≤ k) (v : Vert (Fin t) S J ar) :
    v∈bag P i → v∈bag P k → v∈bag P j := by
  rcases v with x|v
  · simp only [terminal];intro eq eq';omega
  rcases v with s|v
  · simp only [secret];exact P.interval _ _ _ ij jk _
  rcases v with c|⟨g,s⟩
  · exact fun _ _ => palette P c j
  · change node g s∈_ → node g s∈_ → node g s∈_
    simp only [gadget];intro eq eq';omega
theorem card_bag (p : Fin N) : (bag P p).card ≤ 4+(P.live p).card+(gates P p).card*(3^(3^ar)) := by
  have one : (terminals P p).card ≤ 1 := Finset.card_le_one.mpr (by intro i hi k hk;apply P.mono.injective;simpa [terminals] using ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm))
  simp only [bag,card_disjSum,card_univ,card_product,Fintype.card_fun,Fintype.card_fin,Table,Tuple,Color,ZMod.card]
  omega
theorem realize (rel : J → Tuple ar → Prop) (w size : ℕ)
    (cap : ∀ p,4+(P.live p).card+(gates P p).card*(3^(3^ar)) ≤ w)
    (cost : Fintype.card (Aux S J ar)+N ≤ size) :
    Layout t w size (fun x => (semantic args rel x).card) := by
  classical
  let e := Fintype.equivFin (Aux S J ar)
  let iso := Equiv.sumCongr (Equiv.refl (Fin t)) e
  let B (p : Fin N) := (bag P p).map iso.toEmbedding
  have mem (p : Fin N) (v : Fin t ⊕ Fin (Fintype.card (Aux S J ar))) : v∈B p ↔ iso.symm v∈bag P p := by
    constructor
    · intro hv;obtain ⟨u,hu,rfl⟩ := mem_map.mp hv;simpa using hu
    · intro hv;exact mem_map.mpr ⟨_,hv,iso.apply_symm_apply _⟩
  refine ⟨_,N,numericGraph args rel,B,P.mark,cost,?_,?_,?_,?_,P.mono,?_,?_⟩
  · intro p;simpa [B] using (card_bag P p).trans (cap p)
  · intro v;obtain ⟨p,hp⟩ := all_vertices P (iso.symm v);exact ⟨p,(mem ..).mpr hp⟩
  · intro v u adj;obtain ⟨p,hv,hu⟩ := edges P rel adj;exact ⟨p,(mem ..).mpr hv,(mem ..).mpr hu⟩
  · intro i j k ij jk v hi hk;exact (mem ..).mpr (convex P ij jk _ ((mem ..).mp hi) ((mem ..).mp hk))
  · intro i p;exact (mem ..).trans ((terminal P i p).trans eq_comm)
  · intro x;change (semantic args rel x).card=_;rw [←numeric_count args rel];unfold quantity
    unfold PEqualNP.Outside.L_pcx_684_aux.count solutions
    apply congrArg Finset.card;ext a;simp only [mem_filter,mem_univ,true_and]
end PEqualNP.Outside.L_pcx_684_aux.Scheduling

namespace PEqualNP.Outside.L_pcx_684_aux.Budget
def depth (r B : ℕ) := Nat.log 3 (min (B/6) (r+1))
def blocks (r B : ℕ) := 3^depth r B
def lanes (r B : ℕ) := 4*(r/blocks r B+2)
theorem parameters (r B : ℕ) (large : 6 ≤ B) :
    0 < blocks r B ∧ 6*blocks r B ≤ B ∧ blocks r B ≤ r+1 ∧
      depth r B ≤ Nat.log 3 (r+1) ∧ lanes r B ≤ 104*(1+r/B) ∧
      (lanes r B+1)*blocks r B ≤ 13*(r+1) := by
  let u := min (B/6) (r+1)
  let m := blocks r B
  have pos : 0 < m := pow_pos (by decide : 0 < (3:ℕ)) _
  have up : 0 < u := lt_min (by omega) (by omega)
  have lo : m ≤ u := Nat.pow_log_le_self 3 up.ne'
  have hi : u < m*3 := by simpa only [m,blocks,depth,u,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 3) u
  have a : m ≤ B/6 := lo.trans (min_le_left ..)
  have b : m ≤ r+1 := lo.trans (min_le_right ..)
  have w : r/m ≤ 24*(1+r/B) := by
    by_cases sm : B/6 ≤ r+1
    · have gap : B ≤ 24*m := by rw [show u=B/6 from min_eq_left sm] at hi;omega
      have bp : 0 < B := by omega
      have rlt : r < (r/B+1)*B := by have := Nat.div_add_mod r B;have := Nat.mod_lt r bp;rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (r/B)];omega
      have mul := Nat.mul_le_mul_left (r/B+1) gap
      apply Nat.div_le_of_le_mul
      nlinarith
    · rw [show u=r+1 from min_eq_right (by omega)] at hi
      have bound := (Nat.div_lt_iff_lt_mul pos).mpr (show r < 3*m by omega)
      have triv : 0 ≤ r/B := Nat.zero_le _
      omega
  refine ⟨pos,by change 6*m ≤ B;omega,b,Nat.log_mono_right (min_le_right ..),?_,?_⟩
  · change 4*(r/m+2) ≤ _;have triv : 0 ≤ r/B := Nat.zero_le _;omega
  · change (4*(r/m+2)+1)*m ≤ _
    have h := Nat.div_mul_le_self r m
    nlinarith
end PEqualNP.Outside.L_pcx_684_aux.Budget

namespace PEqualNP.Outside.L_pcx_684_aux.Syndrome
open Hash Finset
open scoped Classical
variable {t : ℕ} (U : Submodule K (Vec t))
noncomputable abbrev rank := Module.finrank K (Vec t ⧸ U)
noncomputable def words : Finset (Vec t) := univ.filter (fun x => x∈U)
theorem rank_eq : Nat.log 3 (3^t/(words U).card)=rank U := by
  classical
  let E : ↥(words U) ≃ U := Equiv.subtypeEquivRight (fun x => by simp [words])
  have card : (words U).card=3^(Module.finrank K U) := by
    rw [←Fintype.card_coe,Fintype.card_congr E,Module.card_eq_pow_finrank (K := K)]
    simp [K]
  have dim : rank U+Module.finrank K U=t := by simpa [Vec] using U.finrank_quotient_add_finrank
  have split : (3:ℕ)^t=3^(rank U)*3^(Module.finrank K U) := (congrArg ((3:ℕ)^·) dim.symm).trans (pow_add ..)
  rw [card,split,Nat.mul_div_cancel _ (by positivity),Nat.log_pow (by decide)]
noncomputable def syn : Vec t →ₗ[K] Vec (rank U) :=
  (Module.finBasis K (Vec t ⧸ U)).equivFun.toLinearMap.comp U.mkQ
theorem syn_zero {x : Vec t} : syn U x=0 ↔ x∈U := by
  change (Module.finBasis K (Vec t ⧸ U)).equivFun (Submodule.Quotient.mk x)=0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff,Submodule.Quotient.mk_eq_zero]
noncomputable def rows {m e : ℕ} (H : Bank (rank U) m e) (a : Fin m) (b : Fin e) (j : Fin t) :=
  dot (H a b) (syn U (Pi.single j 1))
theorem rows_eval {m e : ℕ} (H : Bank (rank U) m e) (a : Fin m) (b : Fin e) (x : Vec t) :
    (∑ j,rows U H a b j*x j)=value H a (syn U x) b := by
  classical
  have split : x=∑ j,x j • Pi.single j (1:K) := by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  unfold rows value dot
  nth_rw 2 [split]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
variable {U}
theorem ternaryRelation : ∀ a b c : K,(a==b || a==c || b==c || c==a+(b-a)*2)=true := by decide +kernel
theorem ternaryCases : ∀ x : K,x=0 ∨ x=1 ∨ x=2 := by decide +kernel
theorem affine (e : K ≃ K) (x : K) : e x=e 0+(e 1-e 0)*x := by
  rcases ternaryCases x with rfl|rfl|rfl
  · simp
  · ring
  · have h₁ : e 0≠e 1 := e.injective.ne (by decide)
    have h₂ : e 0≠e 2 := e.injective.ne (by decide)
    have h₃ : e 1≠e 2 := e.injective.ne (by decide)
    simpa [Bool.or_eq_true,h₁,h₂,h₃] using ternaryRelation (e 0) (e 1) (e 2)
theorem perm_mem (ones : (fun _ : Fin t => (1:K))∈U) (e : K ≃ K) {x : Vec t} (hx : x∈U) :
    (fun j => e (x j))∈U := by
  have eq : (fun j => e (x j)) = e 0 • (fun _ : Fin t => (1:K)) + (e 1-e 0) • x := by
    funext j
    simpa [Pi.smul_apply,smul_eq_mul] using affine e (x j)
  rw [eq]
  exact U.add_mem (U.smul_mem _ ones) (U.smul_mem _ hx)
end PEqualNP.Outside.L_pcx_684_aux.Syndrome

namespace PEqualNP.Outside.L_pcx_684_aux.Radix
open Finset
abbrev C := ZMod 3
abbrev Dig (q : ℕ) := Fin q → C
def get {q : ℕ} (x : Dig q) (d : ℕ) : C := if h : d < q then x ⟨d,h⟩ else 0
def address {q : ℕ} (x : Dig q) : ℕ → ℕ
  | 0 => 0
  | d+1 => 3*address x d+(get x d).val
theorem digit_lt {q : ℕ} (x : Dig q) (d : ℕ) : (get x d).val < 3 := ZMod.val_lt _
theorem address_lt {q : ℕ} (x : Dig q) (d : ℕ) : address x d < 3^d := by
  induction d with
  | zero => simp [address]
  | succ d ih => rw [address,pow_succ];have := digit_lt x d;omega
def code {q : ℕ} (x : Dig q) : Fin (3^q) := ⟨address x q,address_lt x _⟩
theorem address_inj {q : ℕ} (x y : Dig q) (d : ℕ) (same : address x d=address y d) :
    ∀ i : Fin q,i.val < d → x i=y i := by
  induction d with
  | zero => intro i hi;omega
  | succ d ih =>
    rw [address,address] at same
    have hx := digit_lt x d
    have hy := digit_lt y d
    have prev : address x d=address y d := by omega
    intro i hi
    by_cases pre : i.val < d
    · exact ih prev i pre
    · have eq : d=i.val := by omega
      subst d
      apply (ZMod.val_injective 3)
      simpa [get] using (show (get x i.val).val=(get y i.val).val by omega)
noncomputable def labels (q : ℕ) : Dig q ≃ Fin (3^q) :=
  Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h => funext (fun i => address_inj x y q (congrArg Fin.val h) i i.isLt),by simp [Dig,C,ZMod.card]⟩)
abbrev Node (q : ℕ) := Σ d : Fin (q+1),Fin (3^d.val)
variable {q : ℕ}
def depth (u : Node q) := u.1.val
def idx (u : Node q) := u.2.val
def span (u : Node q) := 3^(q-depth u)
def lo (u : Node q) := idx u * span u
def hi (u : Node q) := (idx u+1)*span u
theorem pos (u : Node q) : 0 < span u := pow_pos (by decide) _
theorem room (u : Node q) : hi u ≤ 3^q := by
  have eq : 3^depth u*span u=(3:ℕ)^q := by rw [span,←pow_add,Nat.add_sub_of_le (show depth u ≤ q by have := u.1.isLt;unfold depth;omega)]
  exact (Nat.mul_le_mul_right (span u) u.2.isLt).trans_eq eq
theorem interval (u : Node q) : lo u < hi u := by simp [lo,hi,Nat.add_mul,pos]
def leaf (j : Fin (3^q)) : Node q := ⟨⟨q,by omega⟩,j⟩
theorem leaf_lo (j : Fin (3^q)) : lo (leaf j)=j.val := by simp [lo,idx,span,depth,leaf]
theorem leaf_hi (j : Fin (3^q)) : hi (leaf j)=j.val+1 := by simp [hi,idx,span,depth,leaf]
def parent (u : Node q) (h : 0 < depth u) : Node q :=
  ⟨⟨depth u-1,by have := u.1.isLt;unfold depth;omega⟩,⟨idx u/3,by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
    have e : depth u=depth u-1+1 := by omega
    exact u.2.isLt.trans_eq (show 3^depth u=3^(depth u-1)*3 by nth_rw 1 [e];rw [pow_succ])⟩⟩
theorem parent_span (u : Node q) (h : 0 < depth u) : span (parent u h)=3*span u := by
  have le : depth u ≤ q := by have := u.1.isLt;unfold depth;omega
  have eq : q-(depth u-1)=q-depth u+1 := by omega
  simp only [span,parent,depth] at eq ⊢
  rw [eq,pow_succ,Nat.mul_comm]
theorem contains_parent (u : Node q) (h : 0 < depth u) : lo (parent u h) ≤ lo u ∧ hi u ≤ hi (parent u h) := by
  have div : (idx u)/3*3 ≤ idx u := Nat.div_mul_le_self _ _
  have ceiling : idx u+1 ≤ ((idx u)/3+1)*3 := by omega
  unfold lo hi;rw [parent_span]
  change (idx u/3)*(3*span u) ≤ idx u*span u ∧ (idx u+1)*span u ≤ (idx u/3+1)*(3*span u)
  simpa only [←Nat.mul_assoc] using And.intro (Nat.mul_le_mul_right (span u) div) (Nat.mul_le_mul_right (span u) ceiling)
theorem unique_node (p : ℕ) (u v : Node q) (same : u.1=v.1)
    (hu : lo u ≤ p ∧ p < hi u) (hv : lo v ≤ p ∧ p < hi v) : u=v := by
  rcases u with ⟨d,i⟩;rcases v with ⟨d',j⟩;cases same
  let step := 3^(q-d.val)
  change i.val*step ≤ p ∧ p < (i.val+1)*step at hu
  change j.val*step ≤ p ∧ p < (j.val+1)*step at hv
  have eq : i.val=j.val := by
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (hu.2.not_ge ((Nat.mul_le_mul_right step lt).trans hv.1)).elim
    · exact eq
    · exact (hv.2.not_ge ((Nat.mul_le_mul_right step gt).trans hu.1)).elim
  exact congrArg (Sigma.mk d) (Fin.ext eq)
theorem nodes_card (q : ℕ) : Fintype.card (Node q) ≤ 2*3^q := by
  simp only [Node,Fintype.card_sigma,Fintype.card_fin]
  induction q with
  | zero => simp [address]
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last,Fin.val_castSucc,pow_succ]
    omega
end PEqualNP.Outside.L_pcx_684_aux.Radix

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset CSP
open scoped Classical
abbrev M (q : ℕ) := 3^q
abbrev Time (t q : ℕ) := Fin (t*M q+1)
abbrev Stage (t q : ℕ) := Fin t × Fin (M q)
abbrev Ax (t q : ℕ) := Fin t × Radix.Node q
abbrev State (t q e : ℕ) := Time t q × Fin e
abbrev Step (t q e : ℕ) := Stage t q × Fin e
abbrev Hidden (t q e : ℕ) := Fin q ⊕ (Unit ⊕ (Fin t ⊕ (Ax t q ⊕ State t q e)))
abbrev Rule (t q e : ℕ) := Unit ⊕ (Fin e ⊕ (Fin e ⊕ (Fin t ⊕ (Ax t q ⊕ Step t q e))))
variable {t q e : ℕ}
abbrev Arg (t q e : ℕ) := Fin t ⊕ Hidden t q e
def digit (i : Fin q) : Hidden t q e := .inl i
def mode : Hidden t q e := .inr (.inl ())
def copy (i : Fin t) : Hidden t q e := .inr (.inr (.inl i))
def flag (a : Ax t q) : Hidden t q e := .inr (.inr (.inr (.inl a)))
def acc (a : State t q e) : Hidden t q e := .inr (.inr (.inr (.inr a)))
def modeRule : Rule t q e := .inl ()
def init (i : Fin e) : Rule t q e := .inr (.inl i)
def check (i : Fin e) : Rule t q e := .inr (.inr (.inl i))
def read (i : Fin t) : Rule t q e := .inr (.inr (.inr (.inl i)))
def nodeRule (u : Ax t q) : Rule t q e := .inr (.inr (.inr (.inr (.inl u))))
def step (a : Step t q e) : Rule t q e := .inr (.inr (.inr (.inr (.inr a))))
def slot (p : Stage t q) := p.1.val*M q+p.2.val
theorem slot_lt (p : Stage t q) : slot p < t*M q := by
  have v := p.2.isLt
  have h := Nat.mul_le_mul_right (M q) p.1.isLt
  rw [Nat.succ_mul] at h;unfold slot;omega
def atSlot (p : Stage t q) : Time t q := ⟨slot p,by have := slot_lt p;omega⟩
def after (p : Stage t q) : Time t q := ⟨slot p+1,by have := slot_lt p;omega⟩
def mark (j : Fin t) : Time t q := atSlot (j,⟨0,pow_pos (by decide) _⟩)
def nextDigit (u : Radix.Node q) (h : 0 < Radix.depth u) : Fin q :=
  ⟨Radix.depth u-1,by have := u.1.isLt;unfold Radix.depth at *;omega⟩
def predArg (u : Ax t q) : Hidden t q e :=
  if h : 0 < Radix.depth u.2 then flag (u.1,Radix.parent u.2 h) else mode
def digitArg (u : Radix.Node q) : Hidden t q e :=
  if h : 0 < Radix.depth u then digit (nextDigit u h) else mode
def ports : Rule t q e → Fin 4 → Arg t q e
  | .inl _ => ![.inr mode,.inr mode,.inr mode,.inr mode]
  | .inr (.inl i) => ![.inr (acc (0,i)),.inr mode,.inr mode,.inr mode]
  | .inr (.inr (.inl i)) => ![.inr (acc (Fin.last _,i)),.inr mode,.inr mode,.inr mode]
  | .inr (.inr (.inr (.inl j))) => ![.inr (copy j),.inl j,.inr mode,.inr mode]
  | .inr (.inr (.inr (.inr (.inl u)))) => ![.inr (flag u),.inr (predArg u),.inr (digitArg u.2),.inr mode]
  | .inr (.inr (.inr (.inr (.inr (p,i))))) =>
    ![.inr (acc (after p,i)),.inr (acc (atSlot p,i)),.inr (flag (p.1,Radix.leaf p.2)),.inr (copy p.1)]
abbrev Weight (t q e : ℕ) := Fin (M q) → Fin e → Fin t → Color
def light (u : Radix.Node q) (a b : Color) : Color :=
  if 0 < Radix.depth u then (if a=1 ∧ b.val=Radix.idx u%3 then 1 else 0) else 1
def rel (weight : Weight t q e) : Rule t q e → Tuple 4 → Prop
  | .inl _,v => v 0=0 ∨ v 0=1
  | .inr (.inl _),v => v 0=0
  | .inr (.inr (.inl _)),v => v 1=1 → v 0=0
  | .inr (.inr (.inr (.inl _))),v => v 0=v 1
  | .inr (.inr (.inr (.inr (.inl u)))),v => v 0=light u.2 (v 1) (v 2)
  | .inr (.inr (.inr (.inr (.inr (p,i))))),v => v 0=v 1+(if v 2=1 then weight p.2 i p.1*v 3 else 0)
def onFlag (ds : Radix.Dig q) (u : Radix.Node q) : Color := if Radix.address ds (Radix.depth u)=Radix.idx u then 1 else 0
theorem rootFlag (ds : Radix.Dig q) (u : Radix.Node q) (zero : Radix.depth u=0) : onFlag ds u=1 := by
  have less : Radix.idx u < 3^Radix.depth u := u.2.isLt
  rw [zero,pow_zero] at less
  simp [onFlag,zero,Radix.address,show Radix.idx u=0 by omega]
theorem childFlag (ds : Radix.Dig q) (u : Radix.Node q) (hp : 0 < Radix.depth u) :
    onFlag ds u=light u (onFlag ds (Radix.parent u hp)) (ds (nextDigit u hp)) := by
  let d := Radix.depth u-1
  have dd : d+1=Radix.depth u := by dsimp [d];omega
  have getD : Radix.get ds d=ds (nextDigit u hp) := dif_pos (nextDigit u hp).isLt
  have expand : Radix.address ds (Radix.depth u)=3*Radix.address ds d+(ds (nextDigit u hp)).val := by rw [←dd,Radix.address,getD]
  have dp : Radix.depth (Radix.parent u hp)=d := rfl
  have ip : Radix.idx (Radix.parent u hp)=Radix.idx u/3 := rfl
  have valLt : (ds (nextDigit u hp)).val < 3 := ZMod.val_lt _
  have eq : Radix.address ds (Radix.depth u)=Radix.idx u ↔ Radix.address ds d=Radix.idx u/3 ∧ (ds (nextDigit u hp)).val=Radix.idx u%3 := by rw [expand];omega
  unfold onFlag light
  simp only [if_pos hp,eq,dp,ip]
  by_cases h : Radix.address ds d=Radix.idx u/3 <;> simp [h]
theorem leafFlag (ds : Radix.Dig q) (v : Fin (M q)) : onFlag ds (Radix.leaf v)=1 ↔ Radix.labels q ds=v := by
  change (if Radix.address ds q=v.val then (1:Color) else 0)=1 ↔ _
  simp [Radix.labels,Radix.code,Fin.ext_iff]
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset CSP
open scoped Classical
variable {t q e : ℕ}
def unpair (j : Fin (t*M q)) : Stage t q := finProdFinEquiv.symm j
theorem number (p : Stage t q) : (finProdFinEquiv p).val=slot p := by simp [slot,finProdFinEquiv];ring
theorem slot_inv (j : Fin (t*M q)) : slot (unpair j)=j.val := by rw [←number];exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
theorem slot_inj : Function.Injective (@slot t q) := fun _ _ h => finProdFinEquiv.injective (Fin.ext (by simpa only [number] using h))
noncomputable def piece (weight : Weight t q e) (x : Fin t → Color) (sel : Fin (M q)) (p : Stage t q) (i : Fin e) :=
  if sel=p.2 then weight p.2 i p.1*x p.1 else 0
noncomputable def running (weight : Weight t q e) (x : Fin t → Color) (sel : Fin (M q)) (b : ℕ) (i : Fin e) :=
  ∑ p : Stage t q,if slot p < b then piece weight x sel p i else 0
variable (weight : Weight t q e) (x : Fin t → Color) (sel : Fin (M q))
theorem running_zero (i : Fin e) : running weight x sel 0 i=0 := by simp [running]
theorem running_add (p : Stage t q) (i : Fin e) :
    running weight x sel (slot p+1) i=running weight x sel (slot p) i+piece weight x sel p i := by
  classical
  have term (b : Stage t q) : (if slot b < slot p+1 then piece weight x sel b i else 0)=
      (if slot b < slot p then piece weight x sel b i else 0)+(if p=b then piece weight x sel b i else 0) := by
    by_cases same : p=b
    · subst b;simp
    · have ne : slot p≠slot b := fun h => same (slot_inj h)
      by_cases lt : slot b < slot p <;> simp [same,lt,show (slot b < slot p+1) ↔ slot b < slot p by omega]
  unfold running;simp_rw [term];rw [sum_add_distrib];simp
theorem running_end (i : Fin e) :
    running weight x sel (t*M q) i=∑ j,weight sel i j*x j := by
  unfold running;simp only [slot_lt,if_true]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl;intro j _
  simp [piece]
theorem trajectory (a : State t q e → Color) (start : ∀ i,a (0,i)=0)
    (advance : ∀ p i,a (after p,i)=a (atSlot p,i)+piece weight x sel p i) :
    ∀ b : Time t q,∀ i,a (b,i)=running weight x sel b.val i := by
  have aux (n : ℕ) (hn : n < t*M q+1) : ∀ i,a (⟨n,hn⟩,i)=running weight x sel n i := by
    induction n with
    | zero => exact fun i => (start i).trans (running_zero ..).symm
    | succ n ih =>
      intro i
      let j : Fin (t*M q) := ⟨n,by omega⟩
      let p := unpair j
      have atP : slot p=n := slot_inv j
      have prev : atSlot p=(⟨n,by omega⟩ : Time t q) := Fin.ext atP
      have post : after p=(⟨n+1,hn⟩ : Time t q) := Fin.ext (congrArg (·+1) atP)
      have transition := advance p i
      rw [prev,post,ih (by omega)] at transition
      exact transition.trans (by simpa only [atP] using (running_add weight x sel p i).symm)
  exact fun b => aux b.val b.isLt
noncomputable def assignment (x : Fin t → Color) (ds : Radix.Dig q) (modeVal : Color) : Hidden t q e → Color
  | .inl i => ds i
  | .inr (.inl _) => modeVal
  | .inr (.inr (.inl j)) => x j
  | .inr (.inr (.inr (.inl u))) => onFlag ds u.2
  | .inr (.inr (.inr (.inr (b,i)))) => running weight x (Radix.labels q ds) b.val i
def accepted (weight : Weight t q e) (x : Fin t → Color) (sel : Fin (M q)) (m : Color) :=
  (m=0 ∨ m=1) ∧ (m=1 → ∀ i,∑ j,weight sel i j*x j=0)
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset CSP
open scoped Classical
variable {t q e : ℕ} (weight : Weight t q e)
structure Laws (x : Fin t → Color) (a : Hidden t q e → Color) : Prop where
  modeOK : a mode=0 ∨ a mode=1
  initOK : ∀ i,a (acc (0,i))=0
  endOK : ∀ i,a mode=1 → a (acc (Fin.last _,i))=0
  readOK : ∀ j,a (copy j)=x j
  flagOK : ∀ u,a (flag u)=light u.2 (a (predArg u)) (a (digitArg u.2))
  stepOK : ∀ p i,a (acc (after p,i))=a (acc (atSlot p,i))+
    (if a (flag (p.1,Radix.leaf p.2))=1 then weight p.2 i p.1*a (copy p.1) else 0)
theorem laws_iff (x : Fin t → Color) (a : Hidden t q e → Color) (pal : Color ≃ Color) :
    satisfied ports (rel weight) x a pal ↔ Laws weight (fun j => pal.symm (x j)) a := by
  constructor
  · intro h
    exact ⟨h modeRule,fun i => h (init i),fun i => h (check i),fun j => h (read j),fun u => h (nodeRule u),fun p i => h (step (p,i))⟩
  · intro h rule
    rcases rule with ⟨⟩|r
    · exact h.modeOK
    rcases r with i|r
    · exact h.initOK i
    rcases r with i|r
    · exact h.endOK i
    rcases r with j|r
    · exact h.readOK j
    rcases r with u|⟨p,i⟩
    · exact h.flagOK u
    · exact h.stepOK p i
theorem forced_flags (x : Fin t → Color) (a : Hidden t q e → Color) (laws : Laws weight x a)
    (j : Fin t) (u : Radix.Node q) : a (flag (j,u))=onFlag (fun i => a (digit i)) u := by
  let ds (i : Fin q) := a (digit i)
  have aux (n : ℕ) : ∀ u : Radix.Node q,Radix.depth u=n → a (flag (j,u))=onFlag ds u := by
    induction n with
    | zero =>
      intro u eq
      rw [rootFlag ds u eq,laws.flagOK]
      simp [light,eq]
    | succ n ih =>
      intro u eq
      have hp : 0 < Radix.depth u := by omega
      have prev := ih (Radix.parent u hp) (show Radix.depth (Radix.parent u hp)=n by change Radix.depth u-1=n;omega)
      rw [childFlag ds u hp,laws.flagOK]
      simp only [predArg,digitArg,dif_pos hp,prev]
      rfl
  exact aux _ u rfl
theorem classify (x : Fin t → Color) (a : Hidden t q e → Color) (laws : Laws weight x a) :
    let ds := fun i => a (digit i)
    a=assignment weight x ds (a mode) ∧ accepted weight x (Radix.labels q ds) (a mode) := by
  intro ds
  let sel := Radix.labels q ds
  have flags := forced_flags weight x a laws
  have step' (p : Stage t q) (i : Fin e) : a (acc (after p,i))=a (acc (atSlot p,i))+piece weight x sel p i := by
    simp only [laws.stepOK,flags,leafFlag,laws.readOK,piece,sel,ds]
  have state := trajectory weight x sel (fun s => a (acc s)) laws.initOK step'
  constructor
  · funext v
    rcases v with i|v
    · rfl
    rcases v with ⟨⟩|v
    · rfl
    rcases v with j|v
    · exact laws.readOK j
    rcases v with ⟨j,u⟩|⟨b,i⟩
    · exact flags j u
    · exact state b i
  · refine ⟨laws.modeOK,?_⟩
    intro m1 i
    exact ((running_end weight x sel i).symm.trans (state (Fin.last _) i).symm).trans (laws.endOK i m1)
theorem generate (x : Fin t → Color) (ds : Radix.Dig q) (m : Color) (ok : accepted weight x (Radix.labels q ds) m) :
    Laws weight x (assignment weight x ds m) := by
  let sel := Radix.labels q ds
  refine ⟨ok.1,fun i => running_zero ..,fun i hm => (running_end weight x sel i).trans (ok.2 hm i),fun _ => rfl,?_,?_⟩
  · intro u
    by_cases hp : 0 < Radix.depth u.2
    · simpa [assignment,predArg,digitArg,hp,digit,flag] using childFlag ds u.2 hp
    · have eq : Radix.depth u.2=0 := by omega
      simpa [assignment,flag,light,hp] using rootFlag ds u.2 eq
  · intro p i
    change running weight x sel (slot p+1) i=running weight x sel (slot p) i+
      (if onFlag ds (Radix.leaf p.2)=1 then weight p.2 i p.1*x p.1 else 0)
    simp only [leafFlag];exact running_add weight x sel p i
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset
open scoped Classical
variable {t q e : ℕ} (weight : Weight t q e)
noncomputable def choices (x : Fin t → Color) := univ.filter (fun k : Fin (M q) => ∀ i,∑ j,weight k i j*x j=0)
theorem one_palette (x : Fin t → Color) (p : Color ≃ Color) :
    count (fun a : Hidden t q e → Color => CSP.satisfied ports (rel weight) x a p)=M q+(choices weight (fun j => p.symm (x j))).card := by
  classical
  let y (j : Fin t) := p.symm (x j)
  let left := solutions (fun a : Hidden t q e → Color => CSP.satisfied ports (rel weight) x a p)
  let right := solutions (fun v : Fin (M q) × Color => accepted weight y v.1 v.2)
  let make (v : ↥right) : ↥left :=
    ⟨assignment weight y ((Radix.labels q).symm v.val.1) v.val.2,(mem_solutions ..).mpr ((laws_iff weight x _ p).mpr (generate weight y _ _ (by simpa [y] using (mem_solutions ..).mp v.property)))⟩
  have inj : Function.Injective make := by
    intro v u eq
    have h := congrArg Subtype.val eq
    apply Subtype.ext
    apply Prod.ext
    · have digits : (Radix.labels q).symm v.val.1=(Radix.labels q).symm u.val.1 := funext fun i => congrFun h (digit i)
      exact (Radix.labels q).symm.injective digits
    · exact congrFun h mode
  have onto : Function.Surjective make := by
    intro a
    let ds (i : Fin q) := a.val (digit i)
    obtain ⟨eq,ok⟩ := classify weight y a.val ((laws_iff weight x a.val p).mp ((mem_solutions (fun v => CSP.satisfied ports (rel weight) x v p) a.val).mp a.property))
    let v : ↥right := ⟨(Radix.labels q ds,a.val mode),(mem_solutions ..).mpr ok⟩
    refine ⟨v,Subtype.ext ?_⟩
    change assignment weight y ((Radix.labels q).symm (Radix.labels q ds)) (a.val mode)=a.val
    rw [Equiv.symm_apply_apply];exact eq.symm
  have c : left.card=right.card := by simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective make ⟨inj,onto⟩)).symm
  have modes (k : Fin (M q)) : count (accepted weight y k)=1+(if k∈choices weight y then 1 else 0) := by
    have good : k∈choices weight y ↔ ∀ i,∑ j,weight k i j*y j=0 := by simp [choices]
    by_cases ok : k∈choices weight y
    · have eq : solutions (accepted weight y k)={0,1} := by ext v;simp [mem_solutions,accepted,good.mp ok]
      simp [count,eq,ok]
    · have no : ¬∀ i,∑ j,weight k i j*y j=0 := fun h => ok (good.mpr h)
      have eq : solutions (accepted weight y k)={0} := by
        ext v;simp only [mem_solutions,accepted,mem_singleton]
        constructor
        · rintro ⟨m,imp⟩;exact m.resolve_right (fun one => no (imp one))
        · rintro rfl;simp
      simp [count,eq,ok]
  calc
    _ = right.card := c
    _ = ∑ k : Fin (M q),count (accepted weight y k) := count_split (accepted weight y)
    _ = _ := by simp_rw [modes];rw [sum_add_distrib];simp [y]
theorem score (x : Fin t → Color) : (CSP.semantic ports (rel weight) x).card=
    ∑ p : Color ≃ Color,(M q+(choices weight (fun j => p.symm (x j))).card) := by
  classical
  calc
    _ = count (fun v : (Color ≃ Color) × (Hidden t q e → Color) => CSP.satisfied ports (rel weight) x v.2 v.1) := by
      unfold CSP.semantic count solutions;apply congrArg Finset.card;ext v;simp
    _ = ∑ p : Color ≃ Color,count (fun a => CSP.satisfied ports (rel weight) x a p) := count_split (fun p a => CSP.satisfied ports (rel weight) x a p)
    _ = _ := sum_congr rfl (fun p _ => one_palette weight x p)
theorem score_code {U : Submodule Hash.K (Hash.Vec t)} (ones : (fun _ : Fin t => (1:Hash.K))∈U)
    (H : Hash.Bank (Syndrome.rank U) (M q) e) (sep : ∀ z : Hash.Vec (Syndrome.rank U),z≠0 → 4*(Hash.zeroes H z).card ≤ M q)
    (x : Hash.Vec t) :
    let F := (CSP.semantic ports (rel (Syndrome.rows U H)) x).card
    (x∈U → F=2*(6*M q)) ∧ (x∉U → 6*M q ≤ F ∧ 4*F ≤ 5*(6*M q)) := by
  classical
  let weight := Syndrome.rows U H
  have setEq (y : Hash.Vec t) : choices weight y=Hash.zeroes H (Syndrome.syn U y) := by
    ext k;simp only [choices,Hash.zeroes,mem_filter,mem_univ,true_and]
    simp only [weight,Syndrome.rows_eval]
    exact ⟨fun h => funext h,fun h => congrFun h⟩
  have cardP : Fintype.card (Color ≃ Color)=6 := by simp [Fintype.card_perm,Color,ZMod.card,Nat.factorial]
  dsimp only
  rw [score]
  constructor
  · intro mem
    have term (p : Color ≃ Color) : (choices weight (fun j => p.symm (x j))).card=M q := by
      rw [setEq,(Syndrome.syn_zero U).mpr (Syndrome.perm_mem ones p.symm mem)]
      have zero (i : Fin (M q)) : Hash.value H i 0=0 := by funext k;simp [Hash.value,Hash.dot]
      simp [Hash.zeroes,zero]
    change (∑ p : Color ≃ Color,(M q+(choices weight (fun j => p.symm (x j))).card))=_
    simp only [term,sum_const,card_univ,cardP,nsmul_eq_mul];omega
  · intro no
    have bound (p : Color ≃ Color) : 4*(choices weight (fun j => p.symm (x j))).card ≤ M q := by
      rw [setEq]
      apply sep
      intro zero
      have canon := (Syndrome.syn_zero U).mp zero
      have back := Syndrome.perm_mem ones p canon
      exact no (by simpa using back)
    change 6*M q ≤ (∑ p : Color ≃ Color,(M q+(choices weight (fun j => p.symm (x j))).card)) ∧ _
    constructor
    · have le := sum_le_sum (s := (univ : Finset (Color ≃ Color))) (fun p _ => Nat.le_add_right (M q) ((choices weight (fun j => p.symm (x j))).card))
      simpa [cardP] using le
    · rw [Finset.mul_sum]
      have le := sum_le_sum (s := (univ : Finset (Color ≃ Color))) (fun p _ => (show 4*(M q+(choices weight (fun j => p.symm (x j))).card) ≤ 5*M q by have := bound p;omega))
      simpa [cardP,Nat.mul_left_comm] using le
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset CSP Scheduling
open scoped Classical
variable {t q e : ℕ}
def base (j : Fin t) (q : ℕ) := j.val*M q
theorem base_next (j : Fin t) (q : ℕ) : base j q+M q ≤ t*M q := by
  simpa only [base,Nat.succ_mul] using Nat.mul_le_mul_right (M q) j.isLt
def colAt (j : Fin t) (p : Time t q) := base j q ≤ p.val ∧ p.val < base j q+M q
def flagAt (a : Ax t q) (p : Time t q) := base a.1 q+Radix.lo a.2 ≤ p.val ∧ p.val < base a.1 q+Radix.hi a.2
def stateAt (b : Time t q) (p : Time t q) := b.val ≤ p.val+1 ∧ p.val ≤ b.val
def first (a : Ax t q) : Time t q := ⟨base a.1 q+Radix.lo a.2,by
  have lim : Radix.hi a.2 ≤ M q := Radix.room a.2;have := Radix.interval a.2;have := base_next a.1 q;omega⟩
theorem col_of_flag (a : Ax t q) (p : Time t q) (ok : flagAt a p) : colAt a.1 p := by
  have lim : Radix.hi a.2 ≤ M q := Radix.room a.2
  unfold colAt flagAt at *;omega
theorem col_unique (p : Time t q) {i j : Fin t} (a : colAt i p) (b : colAt j p) : i=j := by
  apply Fin.ext
  unfold colAt base at a b
  rcases lt_trichotomy i.val j.val with lt|eq|gt
  · have h := Nat.mul_le_mul_right (M q) lt
    rw [Nat.succ_mul] at h;omega
  · exact eq
  · have h := Nat.mul_le_mul_right (M q) gt
    rw [Nat.succ_mul] at h;omega
theorem first_live (a : Ax t q) : flagAt a (first a) := by
  simp [flagAt,first,Radix.interval]
theorem col_mark (j : Fin t) : colAt j (mark (q := q) j) := by
  change base j q ≤ base j q+0 ∧ base j q+0 < base j q+M q
  have : 0 < M q := pow_pos (by decide) _;omega
theorem col_step (p : Stage t q) : colAt p.1 (atSlot p) := by
  change base p.1 q ≤ base p.1 q+p.2.val ∧ base p.1 q+p.2.val < base p.1 q+M q
  have := p.2.isLt;omega
theorem leaf_step (p : Stage t q) : flagAt (p.1,Radix.leaf p.2) (atSlot p) := by
  unfold flagAt;rw [Radix.leaf_lo,Radix.leaf_hi]
  change _ ≤ base p.1 q+p.2.val ∧ base p.1 q+p.2.val < _
  simp only [Prod.fst] at *;omega
def time : Rule t q e → Time t q
  | .inl _ => Fin.last _
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => Fin.last _
  | .inr (.inr (.inr (.inl j))) => mark j
  | .inr (.inr (.inr (.inr (.inl a)))) => first a
  | .inr (.inr (.inr (.inr (.inr (p,_))))) => atSlot p
noncomputable def live (p : Time t q) : Finset (Hidden t q e) :=
  univ.disjSum (univ.disjSum ((univ.filter (fun j => colAt j p)).disjSum
    ((univ.filter (fun a => flagAt a p)).disjSum (univ.filter (fun a : State t q e => stateAt a.1 p)))))
theorem digit_live (p : Time t q) (i : Fin q) : digit i ∈ live (e := e) p := by simp [digit,live]
theorem mode_live (p : Time t q) : mode ∈ live (e := e) p := by simp [mode,live]
theorem copy_live (p : Time t q) (j : Fin t) : copy j ∈ live (e := e) p ↔ colAt j p := by simp [copy,live]
theorem flag_live (p : Time t q) (a : Ax t q) : flag a ∈ live (e := e) p ↔ flagAt a p := by simp [flag,live]
theorem acc_live (p : Time t q) (a : State t q e) : acc a ∈ live p ↔ stateAt a.1 p := by simp [acc,live]
theorem reached (s : Hidden t q e) : ∃ p,s∈live p := by
  rcases s with i|s
  · exact ⟨0,digit_live ..⟩
  rcases s with ⟨⟩|s
  · exact ⟨0,mode_live ..⟩
  rcases s with j|s
  · exact ⟨_,(copy_live ..).mpr (col_mark j)⟩
  rcases s with a|⟨b,i⟩
  · exact ⟨_,(flag_live ..).mpr (first_live a)⟩
  · exact ⟨b,(acc_live ..).mpr ⟨Nat.le_succ _,le_rfl⟩⟩
theorem contig {p b c : Time t q} (pb : p ≤ b) (bc : b ≤ c) (s : Hidden t q e) : s∈live p → s∈live c → s∈live b := by
  change p.val ≤ b.val at pb
  change b.val ≤ c.val at bc
  rcases s with i|s
  · exact fun _ _ => digit_live ..
  rcases s with ⟨⟩|s
  · exact fun _ _ => mode_live ..
  rcases s with j|s
  · change copy j∈_ → copy j∈_ → copy j∈_
    simp only [copy_live,colAt];omega
  rcases s with a|a
  · change flag a∈_ → flag a∈_ → flag a∈_
    simp only [flag_live,flagAt];omega
  · change acc a∈_ → acc a∈_ → acc a∈_
    simp only [acc_live,stateAt];omega
theorem see (j : Rule t q e) (k : Fin 4) :
    (ports j k).elim (fun i => mark i=time j) (fun s => s∈live (time j)) := by
  rcases j with ⟨⟩|j
  · fin_cases k <;> exact mode_live ..
  rcases j with i|j
  · fin_cases k <;> first | exact mode_live .. | exact (acc_live ..).mpr ⟨Nat.le_succ _,le_rfl⟩
  rcases j with i|j
  · fin_cases k <;> first | exact mode_live .. | exact (acc_live ..).mpr ⟨Nat.le_succ _,le_rfl⟩
  rcases j with i|j
  · fin_cases k <;> first | exact mode_live .. | rfl | exact (copy_live ..).mpr (col_mark i)
  rcases j with a|⟨p,i⟩
  · have prev : predArg a∈live (e := e) (first a) := by
      unfold predArg
      split
      next h =>
        apply (flag_live ..).mpr
        have ⟨lo,hi⟩ := Radix.contains_parent a.2 h
        have sz := Radix.interval a.2
        unfold flagAt first;simp only;omega
      next => exact mode_live ..
    have dig : digitArg a.2∈live (e := e) (first a) := by unfold digitArg;split <;> first | exact digit_live .. | exact mode_live ..
    fin_cases k <;> first | exact mode_live .. | exact prev | exact dig | exact (flag_live ..).mpr (first_live a)
  · fin_cases k <;> first | exact (flag_live ..).mpr (leaf_step p) | exact (copy_live ..).mpr (col_step p) | exact (acc_live ..).mpr (show stateAt (after p) (atSlot p) by unfold stateAt after atSlot;simp) | exact (acc_live ..).mpr (show stateAt (atSlot p) (atSlot p) by unfold stateAt;simp)
noncomputable def plan (t q e : ℕ) : Plan (@ports t q e) (t*M q+1) where
  start := 0
  mark := mark
  mono := by
    intro i j lt
    change base i q+0 < base j q+0
    simpa only [base,Nat.add_zero] using Nat.mul_lt_mul_of_pos_right lt (pow_pos (by decide : 0 < (3:ℕ)) q)
  time := time
  live := live
  reaches := reached
  interval := fun _ _ _ => contig
  meets := see
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset Scheduling CSP
open scoped Classical
theorem filter_cap {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) [DecidablePred p] (f : A → B)
    (inj : ∀ x y,p x → p y → f x=f y → x=y) : (univ.filter p).card ≤ Fintype.card B := by
  let s := univ.filter p
  let g (x : ↥s) := f x.val
  have ok : Function.Injective g := by intro x y h;exact Subtype.ext (inj x.val y.val (mem_filter.mp x.property).2 (mem_filter.mp y.property).2 h)
  simpa only [s,Fintype.card_coe] using Fintype.card_le_of_injective g ok
theorem filter_sum {A B : Type} [Fintype A] [Fintype B] (p : A ⊕ B → Prop) [DecidablePred p] :
    (univ.filter p).card=(univ.filter (fun a => p (.inl a))).card+(univ.filter (fun b => p (.inr b))).card := by
  have eq : univ.filter p=(univ.filter (fun a => p (.inl a))).disjSum (univ.filter (fun b => p (.inr b))) := by
    ext x;cases x <;> simp
  rw [eq,card_disjSum]
variable {t q e : ℕ}
theorem node_inj (p : Time t q) (u v : Ax t q) (hu : flagAt u p) (hv : flagAt v p) (d : u.2.1=v.2.1) : u=v := by
  rcases u with ⟨i,u⟩;rcases v with ⟨j,v⟩
  have eq : i=j := col_unique p (col_of_flag _ _ hu) (col_of_flag _ _ hv)
  subst j
  apply congrArg (Prod.mk i)
  have base_le : base i q ≤ p.val := (col_of_flag _ _ hu).1
  apply Radix.unique_node (p.val-base i q) u v d
  all_goals
    unfold flagAt at hu hv;simp only at hu hv;omega
theorem live_bound (p : Time t q) : (live (e := e) p).card ≤ 2*q+2*e+3 := by
  have cols : (univ.filter (fun i : Fin t => colAt i p)).card ≤ 1 := card_le_one.mpr (fun i hi j hj => col_unique p (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have flags : (univ.filter (fun a : Ax t q => flagAt a p)).card ≤ q+1 := by
    simpa using filter_cap (fun a : Ax t q => flagAt a p) (fun a => a.2.1) (node_inj p)
  have states : (univ.filter (fun a : State t q e => stateAt a.1 p)).card ≤ 2*e := by
    let key (a : State t q e) := (decide (a.1=p),a.2)
    apply (filter_cap _ key ?_).trans_eq (by simp)
    rintro ⟨b,i⟩ ⟨c,j⟩ hb hc eq
    have db : decide (b=p)=decide (c=p) := congrArg Prod.fst eq
    have bc : (b=p ↔ c=p) := by by_cases h : b=p <;> by_cases k : c=p <;> simp_all
    have ij : i=j := congrArg Prod.snd eq
    apply Prod.ext _ ij
    apply Fin.ext
    change b.val=c.val
    change b.val ≤ p.val+1 ∧ p.val ≤ b.val at hb
    change c.val ≤ p.val+1 ∧ p.val ≤ c.val at hc
    by_cases bp : b=p
    · exact congrArg Fin.val (bp.trans (bc.mp bp).symm)
    · have bn : b.val≠p.val := fun e => bp (Fin.ext e)
      have cn : c.val≠p.val := fun e => bp (bc.mpr (Fin.ext e))
      omega
  simp only [live,card_disjSum,card_univ,Fintype.card_fin,Fintype.card_unit]
  omega
theorem rules_bound (p : Time t q) : (gates (plan t q e) p).card ≤ q+3*e+3 := by
  have initN : (univ.filter (fun i : Fin e => time (init (t := t) (q := q) i)=p)).card ≤ e := by simpa using card_le_univ (univ.filter (fun i : Fin e => time (init (t := t) (q := q) i)=p))
  have endN : (univ.filter (fun i : Fin e => time (check (t := t) (q := q) i)=p)).card ≤ e := by simpa using card_le_univ (univ.filter (fun i : Fin e => time (check (t := t) (q := q) i)=p))
  have modeN : (univ.filter (fun _ : Unit => (Fin.last _ : Time t q)=p)).card ≤ 1 := by apply card_le_one.mpr;intros;exact Subsingleton.elim _ _
  have readN : (univ.filter (fun j : Fin t => mark j=p)).card ≤ 1 := card_le_one.mpr (by
    intro i hi j hj
    apply (plan t q e).mono.injective
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have nodeN : (univ.filter (fun a : Ax t q => first a=p)).card ≤ q+1 := by
    simpa using filter_cap (fun a : Ax t q => first a=p) (fun a => a.2.1) (fun a b ha hb => node_inj p a b (ha ▸ first_live a) (hb ▸ first_live b))
  have stepN : (univ.filter (fun a : Step t q e => atSlot a.1=p)).card ≤ e := by
    apply (filter_cap _ Prod.snd ?_).trans_eq (Fintype.card_fin e)
    intro a b ha hb eq
    exact Prod.ext (slot_inj (congrArg Fin.val (ha.trans hb.symm))) eq
  change (univ.filter (fun j : Rule t q e => time j=p)).card ≤ _
  rw [filter_sum,filter_sum,filter_sum,filter_sum,filter_sum]
  change (univ.filter (fun _ : Unit => (Fin.last _ : Time t q)=p)).card+
    ((univ.filter (fun i : Fin e => time (init (t := t) (q := q) i)=p)).card+
    ((univ.filter (fun i : Fin e => time (check (t := t) (q := q) i)=p)).card+
    ((univ.filter (fun i : Fin t => mark i=p)).card+
    ((univ.filter (fun a : Ax t q => first a=p)).card+(univ.filter (fun a : Step t q e => atSlot a.1=p)).card)))) ≤ _
  omega
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset Scheduling CSP
abbrev gadgetSize : ℕ := 3^(3^4:ℕ)
def constant : ℕ := 10000*(gadgetSize+1)
def cost (r B : ℕ) := 1+Nat.log 3 (r+1)+r/B
theorem widths (r B t : ℕ) (large : 6 ≤ B) (p : Time t (Budget.depth r B)) :
    4+(live (e := Budget.lanes r B) p).card+
      (gates (plan t (Budget.depth r B) (Budget.lanes r B)) p).card*gadgetSize ≤ constant*cost r B := by
  let c := cost r B
  have cp : 1 ≤ c := by dsimp [c,cost];have := Nat.zero_le (r/B);omega
  obtain ⟨_,_,_,dl,el,_⟩ := Budget.parameters r B large
  have d : Budget.depth r B ≤ c := by dsimp [c,cost];omega
  have e : Budget.lanes r B ≤ 104*c := by dsimp [c,cost];omega
  have l := live_bound (e := Budget.lanes r B) p
  have g := rules_bound (e := Budget.lanes r B) p
  have liveMax : 4+(live (e := Budget.lanes r B) p).card ≤ 10000*c := by omega
  have gateMax : (gates (plan t (Budget.depth r B) (Budget.lanes r B)) p).card ≤ 10000*c := by omega
  have total := Nat.add_le_add liveMax (Nat.mul_le_mul_right gadgetSize gateMax)
  exact total.trans_eq (by change 10000*c+10000*c*gadgetSize=10000*(gadgetSize+1)*c;ring)
theorem sizes (r B t : ℕ) (large : 6 ≤ B) :
    Fintype.card (Aux (Hidden t (Budget.depth r B) (Budget.lanes r B)) (Rule t (Budget.depth r B) (Budget.lanes r B)) 4)+
      (t*M (Budget.depth r B)+1) ≤ constant*(t+1)*(r+1) := by
  let q := Budget.depth r B
  let m := M q
  let e := Budget.lanes r B
  let R := r+1
  let bound := (t+1)*R
  obtain ⟨mp,_,mr,ql,_,em⟩ := Budget.parameters r B large
  change 0 < m at mp
  change m ≤ R at mr
  change (e+1)*m ≤ 13*R at em
  have qR : q ≤ R := ql.trans (Nat.log_le_self ..)
  have n := Radix.nodes_card q
  change Fintype.card (Radix.Node q) ≤ 2*m at n
  have tR : t*m ≤ t*R := Nat.mul_le_mul_left t mr
  have tnodes := Nat.mul_le_mul_left t n
  have dense := Nat.mul_le_mul_left t em
  have eR : e ≤ 13*R := by have h := Nat.mul_le_mul_left (e+1) mp;rw [Nat.mul_one] at h;omega
  have Rp : 0 < R := Nat.succ_pos _
  have tsmall : t ≤ t*R := by simpa using Nat.mul_le_mul_left t Rp
  have hsize : Fintype.card (Hidden t q e) ≤ 1000*bound := by
    simp only [Hidden,Ax,State,Time,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_unit]
    change q+(1+(t+(t*Fintype.card (Radix.Node q)+(t*m+1)*e))) ≤ _
    dsimp [bound];nlinarith
  have jsize : Fintype.card (Rule t q e) ≤ 1000*bound := by
    simp only [Rule,Ax,Step,Stage,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_unit]
    change 1+(e+(e+(t+(t*Fintype.card (Radix.Node q)+(t*m)*e)))) ≤ _
    dsimp [bound];nlinarith
  have times : t*m+1 ≤ 1000*bound := by dsimp [bound];nlinarith
  have boundPos : 0 < bound := Nat.mul_pos (Nat.succ_pos _) Rp
  have tab : Fintype.card (Table 4)=gadgetSize := by simp [Table,Tuple,Color,ZMod.card,gadgetSize]
  have coeff := Nat.mul_le_mul_right gadgetSize jsize
  change Fintype.card (Aux (Hidden t q e) (Rule t q e) 4)+(t*m+1) ≤ _
  have raw : Fintype.card (Aux (Hidden t q e) (Rule t q e) 4)=Fintype.card (Hidden t q e)+(3+Fintype.card (Rule t q e)*gadgetSize) := by
    simp only [Aux,Fintype.card_sum,Fintype.card_prod,Color,ZMod.card,tab]
  rw [raw]
  change _ ≤ 10000*(gadgetSize+1)*(t+1)*R
  rw [Nat.mul_assoc (10000*(gadgetSize+1))]
  change _ ≤ 10000*(gadgetSize+1)*bound
  nlinarith
end PEqualNP.Outside.L_pcx_684_aux.Stream

namespace PEqualNP.Outside.L_pcx_684_aux.Stream
open Finset CSP Scheduling Hash
theorem upper {B t : ℕ} (large : 6 ≤ B) (U : Submodule K (Vec t)) (ones : (fun _ : Fin t => (1:K))∈U) :
    let r := Syndrome.rank U
    ∃ (D : ℕ) (F : Vec t → ℕ),0 < D ∧ D ≤ B ∧ D ≤ 6*(r+1) ∧ Layout t (constant*cost r B) (constant*(t+1)*(r+1)) F ∧
      ∀ x,(x∈U → F x=2*D) ∧ (x∉U → D ≤ F x ∧ 4*F x ≤ 5*D) := by
  intro r
  let q := Budget.depth r B
  let m := M q
  let e := Budget.lanes r B
  obtain ⟨pos,mb,mr,_,_,_⟩ := Budget.parameters r B large
  obtain ⟨H,sep⟩ := Hash.family r m pos
  let w : Weight t q e := Syndrome.rows U H
  refine ⟨6*m,fun x => (semantic ports (rel w) x).card,Nat.mul_pos (by decide) pos,mb,Nat.mul_le_mul_left 6 mr,?_,fun x => score_code ones H sep x⟩
  exact realize (plan t q e) (rel w) _ _ (widths r B t large) (sizes r B t large)
end PEqualNP.Outside.L_pcx_684_aux.Stream

open PEqualNP.Outside.L_pcx_684_aux
open scoped Classical
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_pcx_684 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let W := fun t : ℕ => Fin t → ZMod 3
let layout := fun (t width size : ℕ) (F : W t → ℕ) =>
  ∃ (a b : ℕ) (G : SimpleGraph (Fin t ⊕ Fin a))
      (bag : Fin b → Finset (Fin t ⊕ Fin a)) (mark : Fin t → Fin b),
    a + b ≤ size ∧ (∀ j, (bag j).card ≤ width) ∧
    (∀ v, ∃ j, v ∈ bag j) ∧
    (∀ v w, G.Adj v w → ∃ j, v ∈ bag j ∧ w ∈ bag j) ∧
    (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
    StrictMono mark ∧ (∀ i j, Sum.inl i ∈ bag j ↔ j = mark i) ∧
    ∀ x, F x = (Finset.univ.filter (fun y : Fin a → ZMod 3 =>
      let c := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
let cost := fun (r B : ℕ) => 1 + Nat.log 3 (r+1) + r / B
∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, 6 ≤ B →
  (∀ (t : ℕ) (U : Submodule (ZMod 3) (W t)), (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W t => x ∈ U)
    let r := Nat.log 3 (3 ^ t / words.card)
    ∃ (D : ℕ) (F : W t → ℕ), 0 < D ∧ D ≤ B ∧ D ≤ 6 * (r+1) ∧
      layout t (C * cost r B) (C * (t+1) * (r+1)) F ∧
      ∀ x, (x ∈ U → F x = 2 * D) ∧
        (x ∉ U → D ≤ F x ∧ 4 * F x ≤ 5 * D)) ∧
  (∀ (n w size D : ℕ) (F : W (n+n) → ℕ), 0 < D → D ≤ B →
    layout (n+n) w size F →
    let target := fun x : W (n+n) =>
      if ∀ i : Fin n, x (Fin.castAdd n i) = x (Fin.natAdd n i) then 2 * D else D
    (∀ x, 4 * F x ≤ 4 * target x + D ∧ 4 * target x ≤ 4 * F x + D) →
    cost n B ≤ C * (w+1))) := by
  classical
  intro W layout localCost
  have layouts (t w size : ℕ) (F : W t → ℕ) : layout t w size F ↔ Layout t w size F := by
    constructor <;> rintro ⟨a,b,G,bag,mark,c,sz,verts,edges,conv,mono,pins,ev⟩
    all_goals
      refine ⟨a,b,G,bag,mark,c,sz,verts,edges,conv,mono,pins,?_⟩
      intro x
      rw [ev x];unfold PEqualNP.Outside.L_pcx_684_aux.count solutions
      apply congrArg Finset.card
      ext y;simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨Stream.constant,by decide,?_⟩
  intro B large
  constructor
  · intro t U ones words r
    have setEq : words=Syndrome.words U := by
      ext x;simp only [words,Syndrome.words,Finset.mem_filter,Finset.mem_univ,true_and]
    have rankEq : r=Syndrome.rank U := by unfold r;rw [setEq];exact Syndrome.rank_eq U
    rw [rankEq]
    obtain ⟨D,F,pos,db,dr,graph,ev⟩ := Stream.upper large U ones
    exact ⟨D,F,pos,db,dr,(layouts ..).mpr graph,ev⟩
  · intro n w size D F pos db graph expected approx
    have acc (x y : Cut.W n) :
        4*F (Fin.addCases x y) ≤ 4*(D*target x y)+D ∧ 4*(D*target x y) ≤ 4*F (Fin.addCases x y)+D := by
      have eq : (∀ i : Fin n,(Fin.addCases x y : Cut.W (n+n)) (Fin.castAdd n i)=(Fin.addCases x y : Cut.W (n+n)) (Fin.natAdd n i)) ↔ x=y := by
        simp only [Fin.addCases_left,Fin.addCases_right];exact funext_iff.symm
      have h := approx (Fin.addCases x y)
      by_cases same : x=y
      · have yes := eq.mpr same
        simp only [expected,if_pos yes] at h
        simp only [target,if_pos same];omega
      · have no := fun hi => same (eq.mp hi)
        simp only [expected,if_neg no] at h
        simp only [target,if_neg same,mul_one];exact h
    exact (lower pos db F ((layouts ..).mp graph) acc).trans (Nat.mul_le_mul_right _ (by decide : 6 ≤ Stream.constant))


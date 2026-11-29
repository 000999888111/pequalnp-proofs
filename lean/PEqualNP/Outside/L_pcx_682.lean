import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_682_aux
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
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux
open Finset
open scoped Classical
abbrev W (n : ℕ) := Fin n → Fin 3
noncomputable def T {n : ℕ} (x y : W n) : ℕ := if x=y then 2 else 1
variable {n h : ℕ}
theorem exact_lower (A : W n → W h → ℝ) (B : W h → W n → ℝ) (D : ℝ) (pos : 0 < D)
    (eval : ∀ x y,∑ z,A x z * B z y=D * (T x y : ℝ)) : n ≤ h := by
  classical
  have li : LinearIndependent ℝ A := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have eq (y : W n) : (∑ x,c x)+c y=0 := by
      have col (z : W h) : ∑ x,c x * A x z=0 := by
        simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hc z
      have total : ∑ x,c x * (∑ z,A x z*B z y)=0 := by
        simp_rw [Finset.mul_sum]
        rw [sum_comm]
        simp_rw [←mul_assoc,←Finset.sum_mul,col]
        simp
      have term (x : W n) : c x * (D*(T x y : ℝ))=D*c x + (if y=x then D*c x else 0) := by
        by_cases e : x=y
        · subst x;simp [T];ring
        · simp [T,e,Ne.symm e];ring
      simp_rw [eval,term] at total
      rw [sum_add_distrib,←Finset.mul_sum] at total
      simp at total
      exact (mul_eq_zero.mp (show D*((∑ x,c x)+c y)=0 by linarith)).resolve_left pos.ne'
    let s := ∑ x,c x
    have constant (y : W n) : c y= -s := by have := eq y;dsimp [s];linarith
    have sumEq : s=(Fintype.card (W n):ℝ)*(-s) := by
      change (∑ x,c x)=_
      exact (Finset.sum_congr rfl (fun x _ => constant x)).trans (by simp)
    have factor : ((Fintype.card (W n):ℝ)+1)*s=0 := by linarith
    have z := (mul_eq_zero.mp factor).resolve_left (by positivity)
    simpa [z] using constant j
  have size := li.fintype_card_le_finrank
  have pow : 3^n ≤ (3:ℕ)^h := by simpa [W,Module.finrank_pi] using size
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp pow
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux
open Finset
open scoped Classical
variable {n h : ℕ}
theorem pack_lower (A : W n → W h → ℝ) (B : W h → W n → ℝ) (R : W n → W n → ℝ)
    (factor : ∀ x y,R x y=∑ z,A x z*B z y)
    (global : ∀ x y,3/2 ≤ R x y ∧ R x y ≤ 9/2)
    (diag : ∀ x,7/2 ≤ R x x) (off : ∀ x y,x≠y → R x y ≤ 5/2) :
    3^n ≤ (10:ℕ)^(3^h) := by
  classical
  by_cases small : h=0
  · subst h
    by_cases trivial : n=0
    · simp [trivial]
    · let x : W n := fun _ => 0
      let y : W n := fun _ => 1
      have xy : x≠y := fun e => (by decide : (0:Fin 3)≠1) (congrFun e ⟨0,by omega⟩)
      let k : W 0 := fun i => i.elim0
      have eq (a c : W n) : R a c=A a k*B k c := by
        rw [factor]
        rw [Finset.sum_eq_single k]
        · intro z _ ne;exact (ne (Subsingleton.elim _ _)).elim
        · intro ne;exact (ne (Finset.mem_univ k)).elim
      have det : R x x*R y y=R x y*R y x := by simp_rw [eq];ring
      have pos := (global x y).1
      have pos' := (global y x).1
      have a := off x y xy
      have c := off y x xy.symm
      have one : R x y*R y x < R x x*R y y :=
        mul_lt_mul_of_pos_right (show R x y < R x x by linarith [diag x]) (by linarith) |>.trans
          (mul_lt_mul_of_pos_left (show R y x < R y y by linarith [diag y]) (by linarith [diag x]))
      exact (one.ne det.symm).elim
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
  have dim : Module.finrank ℝ V ≤ 3^h+1 := by simpa [W,V,Set.finrank] using (finrank_range_le_card (R := ℝ) generators)
  have num : 3^n ≤ (5:ℕ)^(3^h+1) := by
    have aux := pack.trans (Nat.pow_le_pow_right (by decide) dim)
    simpa [Finset.card_image_of_injective _ inj,W] using aux
  have e : 3 ≤ 3^h := by
    calc
      3 = (3:ℕ)^1 := by simp
      _ ≤ 3^h := Nat.pow_le_pow_right (by decide) (by omega)
  have five : 5 ≤ 2^(3^h) := by
    exact (by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) e)
  apply num.trans
  rw [pow_succ,show (10:ℕ)=5*2 by decide,mul_pow]
  exact Nat.mul_le_mul_left _ five
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux
open Finset
open scoped Classical
namespace Hash
abbrev K := ZMod 3
abbrev Vec (n : ℕ) := Fin n → K
abbrev Bank (n m : ℕ) := Fin m → Fin 5 → Vec n
def dot {n : ℕ} (r x : Vec n) := ∑ j,r j*x j
def value {m n : ℕ} (H : Bank n m) (i : Fin m) (x : Vec n) := fun k => dot (H i k) x
noncomputable def zeroes {m n : ℕ} (H : Bank n m) (x : Vec n) : Finset (Fin m) :=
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
noncomputable def perturb {n m l : ℕ} (H : Bank n m) (x : Vec n) (nz : x≠0)
    (S : Finset (Fin m)) (sz : S.card=l) (F : Fin l → Fin 5 → K) : Bank n m :=
  fun i k j => H i k j+(if hi : i∈S then if pivot x nz=j then F (index S sz ⟨i,hi⟩) k else 0 else 0)
theorem extract {n m l : ℕ} (H : Bank n m) (x : Vec n) (nz : x≠0)
    (S : Finset (Fin m)) (sz : S.card=l) (F : Fin l → Fin 5 → K) (zeros : S⊆zeroes H x)
    (i : ↥S) (k : Fin 5) :
    dot (perturb H x nz S sz F i k) x=F (index S sz i) k*x (pivot x nz) := by
  have z : dot (H i k) x=0 := congrFun (mem_filter.mp (zeros i.property)).2 k
  have row : perturb H x nz S sz F i k=(fun j => H i k j+(if pivot x nz=j then F (index S sz i) k else 0)) := by
    funext j
    simp [perturb,i.property]
  rw [row,bump,z,zero_add]
theorem decode {n m l : ℕ} {H H' : Bank n m} {x : Vec n} (nz : x≠0)
    {S : Finset (Fin m)} (sz : S.card=l) {F F' : Fin l → Fin 5 → K}
    (zeros : S⊆zeroes H x) (zeros' : S⊆zeroes H' x)
    (eq : perturb H x nz S sz F=perturb H' x nz S sz F') : H=H' ∧ F=F' := by
  have same : F=F' := by
    funext j k
    let i := (index S sz).symm j
    have h := (extract H x nz S sz F zeros i k).symm.trans ((congrArg (fun h : Bank n m => dot (h i k) x) eq).trans (extract H' x nz S sz F' zeros' i k))
    simpa [i] using (mul_right_cancel₀ (pivot_nonzero x nz) h)
  subst F'
  refine ⟨?_,rfl⟩
  funext i k j
  exact add_right_cancel (congrFun (congrFun (congrFun eq i) k) j)
theorem decode_eq {n m l : ℕ} {H J : Bank n m} {x y : Vec n} {S T : Finset (Fin m)}
    {F G : Fin l → Fin 5 → K} (nz : x≠0) (nz' : y≠0) (sz : S.card=l) (sz' : T.card=l)
    (sub : S⊆zeroes H x) (sub' : T⊆zeroes J y) (dx : x=y) (st : S=T)
    (eq : perturb H x nz S sz F=perturb J y nz' T sz' G) : H=J ∧ F=G := by
  subst y;subst T
  exact decode nz sz sub sub' eq
theorem family (n : ℕ) : ∃ H : Bank n (4*(n+1)),∀ x : Vec n,x≠0 → 4*(zeroes H x).card ≤ 4*(n+1) := by
  classical
  let l := n+1
  let m := 4*l
  by_contra! bad
  have bad' (H : Bank n m) : ∃ x : Vec n, x≠0 ∧ ∃ S : Finset (Fin m),S⊆zeroes H x ∧ S.card=l := by
    obtain ⟨x,nz,sz⟩ := bad H
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (s := zeroes H x) (n := l) (by dsimp [l];omega)
    exact ⟨x,nz,S,sub,card⟩
  choose x nz S sub sz using bad'
  let encode (a : Bank n m × (Fin l → Fin 5 → K)) :
      Vec n × Finset (Fin m) × Bank n m :=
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
  have inequality : Fintype.card (Bank n m)*(3^5)^l ≤ 3^n*2^m*Fintype.card (Bank n m) := by
    simpa [Fintype.card_prod,Fintype.card_fun,ZMod.card,mul_assoc,Vec] using car
  have pos : 0 < Fintype.card (Bank n m) := Fintype.card_pos
  rw [Nat.mul_comm] at inequality
  have tiny := Nat.le_of_mul_le_mul_right inequality pos
  have c : (2:ℕ)^m=16^l := by simp [m,pow_mul]
  rw [c] at tiny
  have upper : 3^n*16^l ≤ (3*16)^l := by
    rw [mul_pow];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [l];omega))
  have wrong := tiny.trans upper
  exact (not_le_of_gt (Nat.pow_lt_pow_left (by decide : 3*16 < 3^5) (by dsimp [l];omega : l≠0))) wrong
end Hash
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux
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
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux.CSP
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
end PEqualNP.Outside.L_pcx_682_aux.CSP

namespace PEqualNP.Outside.L_pcx_682_aux
namespace Exact
open Finset CSP
open scoped Classical
abbrev Ports (n : ℕ) := Fin n ⊕ Fin n
def lv {n : ℕ} (j : Fin n) : Fin 3 → Ports n ⊕ Empty := ![.inl (.inl j),.inl (.inr j),.inl (.inl j)]
def lr {n : ℕ} (_ : Fin n) (u : Tuple 3) := u 0=u 1
def rv {n : ℕ} : Option (Fin n) → Fin 3 → Ports n ⊕ Unit
  | none => fun _ => .inr ()
  | some j => ![.inl (.inl j),.inl (.inr j),.inr ()]
def rr {n : ℕ} : Option (Fin n) → Tuple 3 → Prop
  | none,u => u 2=0 ∨ u 2=1
  | some _,u => u 2=0 ∨ u 0=u 1
theorem lsat {n : ℕ} (x z : W n) (a : Empty → Color) (e : Color ≃ Color) :
    satisfied lv lr (Sum.elim x z) a e ↔ x=z := by
  constructor
  · intro h;funext j
    exact e.symm.injective (h j)
  · rintro rfl j;rfl
theorem rsat {n : ℕ} (x z : W n) (a : Unit → Color) (e : Color ≃ Color) :
    satisfied rv rr (Sum.elim x z) a e ↔ a ()=0 ∨ (a ()=1 ∧ x=z) := by
  constructor
  · intro h
    rcases h none with z0|z1
    · exact .inl z0
    · refine .inr ⟨z1,funext fun j => ?_⟩
      rcases h (some j) with zero|same
      · exact ((by decide : (0:Color)≠1) (zero.symm.trans z1)).elim
      · exact e.symm.injective same
  · rintro (z0|⟨one,rfl⟩) j
    · cases j <;> exact .inl z0
    · cases j with
      | none => exact .inr one
      | some j => exact .inr rfl
theorem lc {n : ℕ} (x z : W n) : quantity _ (numericGraph lv lr) (Sum.elim x z)=if x=z then 6 else 0 := by
  rw [numeric_count]
  classical
  by_cases eq : x=z
  · have all : semantic lv lr (Sum.elim x z)=univ := by ext s;simp [semantic,lsat,eq]
    rw [all,if_pos eq]
    simp [Fintype.card_perm,ZMod.card,Nat.factorial]
  · have empty : semantic lv lr (Sum.elim x z)=∅ := by ext s;simp [semantic,lsat,eq]
    simp [empty,eq]
theorem rc {n : ℕ} (x z : W n) : quantity _ (numericGraph rv rr) (Sum.elim x z)=6*T x z := by
  rw [numeric_count]
  classical
  let Z : Unit → Color := fun _ => 0
  let O : Unit → Color := fun _ => 1
  have diff : Z≠O := fun eq => (by decide : (0:Color)≠1) (congrFun eq ())
  have ce (a : Unit → Color) (v : Color) : (a ()=v) ↔ a=(fun _ => v) := by
    exact ⟨fun eq => funext fun u => (Subsingleton.elim u ()) ▸ eq,fun eq => congrFun eq ()⟩
  have eq : semantic rv rr (Sum.elim x z) = (univ : Finset (Color ≃ Color)) ×ˢ (if x=z then {Z,O} else {Z}) := by
    ext ⟨e,a⟩
    by_cases h : x=z <;> simp [semantic,rsat,ce,Z,O,h] <;> exact eq_comm
  rw [eq,card_product,card_univ,Fintype.card_perm]
  by_cases h : x=z <;> simp [h,T,diff,ZMod.card,Nat.factorial]
theorem both {n : ℕ} (x y : W n) :
    ∑ z : W n,quantity _ (numericGraph lv lr) (Sum.elim x z) * quantity _ (numericGraph rv rr) (Sum.elim y z)
    =36*T x y := by
  classical
  simp_rw [lc,rc]
  rw [sum_eq_single x]
  · simp [T,eq_comm]
  · intro z _ ne;simp [ne.symm]
  · simp
theorem limit (n : ℕ) :
    Fintype.card (Aux Empty (Fin n) 3)+Fintype.card (Aux Unit (Option (Fin n)) 3) ≤
      (10+3*3^27)*(n+1) := by
  simp [Aux,Table,Tuple,Fintype.card_fun,ZMod.card]
  omega
end Exact
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux.Approx
open Finset CSP Hash
open scoped Classical
abbrev Share (d : ℕ) := Color ⊕ (Unit ⊕ (Fin 5 ⊕ Fin d))
noncomputable def address (d : ℕ) : Share d ≃ Fin (d+9) := Fintype.equivFinOfCardEq (by simp [Share,ZMod.card];omega)
abbrev Vals (n d : ℕ) := Fin n ⊕ Fin (d+9)
abbrev Code (d : ℕ) := Fin d → Color
abbrev Priv (n d : ℕ) := (Code d × Fin (d+1)) ⊕ ((Code d × Fin 5) × Fin (n+1))
abbrev Rule (n d : ℕ) := Color ⊕ (Unit ⊕ ((Code d ⊕ (Code d × Fin d)) ⊕
  (((Code d × Fin 5) ⊕ ((Code d × Fin 5) × Fin n)) ⊕ (Code d × Fin 5))))
variable {n d : ℕ}
abbrev P := Vals n d ⊕ Priv n d
noncomputable def shared (s : Share d) : P (n := n) (d := d) := .inl (.inr (address d s))
def eqv (j : Code d) (k : Fin (d+1)) : P (n := n) (d := d) := .inr (.inl (j,k))
def hv (j : Code d) (b : Fin 5) (k : Fin (n+1)) : P (n := n) (d := d) := .inr (.inr ((j,b),k))
noncomputable def vars : Rule n d → Fin 4 → P (n := n) (d := d)
  | .inl k => fun _ => shared (.inl k)
  | .inr (.inl _) => fun _ => shared (.inr (.inl ()))
  | .inr (.inr (.inl (.inl j))) => fun _ => eqv j 0
  | .inr (.inr (.inl (.inr (j,k)))) =>
    ![eqv j k.castSucc,shared (.inr (.inr (.inr k))),eqv j k.succ,eqv j k.succ]
  | .inr (.inr (.inr (.inl (.inl (j,b))))) => fun _ => hv j b 0
  | .inr (.inr (.inr (.inl (.inr ((j,b),k))))) =>
    ![hv j b k.castSucc,.inl (.inl k),hv j b k.succ,hv j b k.succ]
  | .inr (.inr (.inr (.inr (j,b)))) =>
    ![eqv j (Fin.last d),shared (.inr (.inl ())),shared (.inr (.inr (.inl b))),hv j b (Fin.last n)]
noncomputable def rule (legal : Code d → Prop) (H : Code d → Fin 5 → Vec n) : Rule n d → Tuple 4 → Prop
  | .inl k,u => u 0=k
  | .inr (.inl _),u => u 0=0 ∨ u 0=1
  | .inr (.inr (.inl (.inl _))),u => u 0=1
  | .inr (.inr (.inl (.inr (j,k)))),u => u 2=if u 0=1 ∧ u 1=j k then 1 else 0
  | .inr (.inr (.inr (.inl (.inl _)))),u => u 0=0
  | .inr (.inr (.inr (.inl (.inr ((j,b),k))))),u => u 2=u 0+H j b k*u 1
  | .inr (.inr (.inr (.inr (j,_)))),u => u 0=1 → legal j ∧ u 2=(if u 1=0 then 0 else u 3)
def eqPrefix (v j : Code d) (m : ℕ) : Color := if ∀ i : Fin d,i.val < m → v i=j i then 1 else 0
theorem eq_zero (v j : Code d) : eqPrefix v j 0=1 := by simp [eqPrefix]
theorem eq_step (v j : Code d) (k : Fin d) : eqPrefix v j (k.val+1)=if eqPrefix v j k.val=1 ∧ v k=j k then 1 else 0 := by
  classical
  have split : (∀ i : Fin d,i.val < k.val+1 → v i=j i) ↔ (∀ i : Fin d,i.val < k.val → v i=j i) ∧ v k=j k := by
    constructor
    · intro h;exact ⟨fun i hi => h i (by omega),h k (by omega)⟩
    · rintro ⟨h,e⟩ i hi
      by_cases same : i=k
      · exact same ▸ e
      · exact h i (by have ne : i.val≠k.val := fun eq => same (Fin.ext eq);omega)
  have boolEq (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P ∧ Q then (1:Color) else 0)=(if (if P then (1:Color) else 0)=1 ∧ Q then 1 else 0) := by
    by_cases a : P <;> by_cases b : Q <;> simp [a,b]
  unfold eqPrefix
  refine Eq.trans ?_ (boolEq (∀ i : Fin d,i.val < k.val → v i=j i) (v k=j k))
  by_cases h : (∀ i : Fin d,i.val < k.val → v i=j i) ∧ v k=j k
  · rw [if_pos (split.mpr h),if_pos h]
  · rw [if_neg (fun e => h (split.mp e)),if_neg h]
theorem eq_last (v j : Code d) : eqPrefix v j d=1 ↔ j=v := by
  have full : (∀ i : Fin d,i.val < d → v i=j i) ↔ j=v :=
    ⟨fun h => funext fun i => (h i i.isLt).symm,fun eq i _ => eq ▸ rfl⟩
  simp only [eqPrefix,full]
  by_cases same : j=v <;> simp [same]
def hp (r x : Vec n) (m : ℕ) := ∑ k : Fin n,if k.val < m then r k*x k else 0
theorem hp_zero (r x : Vec n) : hp r x 0=0 := by simp [hp]
theorem hp_step (r x : Vec n) (k : Fin n) : hp r x (k.val+1)=hp r x k.val+r k*x k := by
  have eq (j : Fin n) : (if j.val < k.val+1 then r j*x j else 0)=
      (if j.val < k.val then r j*x j else 0)+(if k=j then r j*x j else 0) := by
    by_cases same : k=j
    · subst j;simp
    · have ne : k.val≠j.val := fun e => same (Fin.ext e)
      by_cases lt : j.val < k.val <;> simp [same,lt,show (j.val < k.val+1) ↔ j.val < k.val by omega]
  unfold hp;simp_rw [eq];rw [sum_add_distrib];simp
theorem hp_last (r x : Vec n) : hp r x n=dot r x := by simp only [hp,Fin.is_lt,ite_true,dot]
noncomputable def data (e : Color ≃ Color) (z : Fin (d+9) → Color) (s : Share d) := e.symm (z (address d s))
def code (s : Share d → Color) : Code d := fun k => s (.inr (.inr (.inr k)))
def branch (s : Share d → Color) := s (.inr (.inl ()))
def digest (s : Share d → Color) (k : Fin 5) := s (.inr (.inr (.inl k)))
def canonical (H : Code d → Fin 5 → Vec n) (x : Vec n) (s : Share d → Color) : Priv n d → Color
  | .inl (j,k) => eqPrefix (code s) j k.val
  | .inr ((j,b),k) => hp (H j b) x k.val
def accepts (legal : Code d → Prop) (H : Code d → Fin 5 → Vec n) (x : Vec n) (s : Share d → Color) :=
  (∀ k,s (.inl k)=k) ∧ (branch s=0 ∨ branch s=1) ∧ legal (code s) ∧
  ∀ b,digest s b=(if branch s=0 then 0 else dot (H (code s) b) x)
end PEqualNP.Outside.L_pcx_682_aux.Approx

namespace PEqualNP.Outside.L_pcx_682_aux.Approx
open Finset CSP Hash
open scoped Classical
variable {n d : ℕ}
theorem sat_iff (legal : Code d → Prop) (H : Code d → Fin 5 → Vec n) (x : Vec n)
    (z : Fin (d+9) → Color) (a : Priv n d → Color) (e : Color ≃ Color) :
    satisfied vars (rule legal H) (Sum.elim x z) a e ↔
    a=canonical H (fun i => e.symm (x i)) (data e z) ∧ accepts legal H (fun i => e.symm (x i)) (data e z) := by
  let s := data e z
  let w (i : Fin n) := e.symm (x i)
  constructor
  · intro sat
    have eqchain (j : Code d) (k : Fin (d+1)) : a (.inl (j,k))=eqPrefix (code s) j k.val := by
      induction k using Fin.induction with
      | zero =>
        rw [Fin.val_zero,eq_zero]
        exact sat (.inr (.inr (.inl (.inl j))))
      | succ k ih =>
        have step : a (.inl (j,k.succ))=(if a (.inl (j,k.castSucc))=1 ∧ code s k=j k then 1 else 0) :=
          sat (.inr (.inr (.inl (.inr (j,k)))))
        rw [step,ih]
        exact (eq_step (code s) j k).symm
    have hashchain (j : Code d) (b : Fin 5) (k : Fin (n+1)) :
        a (.inr ((j,b),k))=hp (H j b) w k.val := by
      induction k using Fin.induction with
      | zero =>
        rw [Fin.val_zero,hp_zero]
        exact sat (.inr (.inr (.inr (.inl (.inl (j,b))))))
      | succ k ih =>
        have step : a (.inr ((j,b),k.succ))=a (.inr ((j,b),k.castSucc))+H j b k*w k :=
          sat (.inr (.inr (.inr (.inl (.inr ((j,b),k))))))
        rw [step,ih];exact (hp_step (H j b) w k).symm
    have final (b : Fin 5) : legal (code s) ∧ digest s b=(if branch s=0 then 0 else dot (H (code s) b) w) := by
      have endeq := (eqchain (code s) (Fin.last d)).trans ((eq_last (code s) (code s)).mpr rfl)
      have out := sat (.inr (.inr (.inr (.inr (code s,b))))) endeq
      have hash := (hashchain (code s) b (Fin.last n)).trans (hp_last _ _)
      exact ⟨out.1,out.2.trans (congrArg (fun k => if branch s=0 then 0 else k) hash)⟩
    refine ⟨?_,fun k => sat (.inl k),sat (.inr (.inl ())), (final 0).1,fun b => (final b).2⟩
    funext v
    rcases v with ⟨j,k⟩|⟨⟨j,b⟩,k⟩
    · exact eqchain j k
    · exact hashchain j b k
  · rintro ⟨rfl,sat⟩ q
    rcases q with k|u
    · exact sat.1 k
    rcases u with u|u
    · exact sat.2.1
    rcases u with u|u
    · rcases u with j|⟨j,k⟩
      · exact eq_zero (code s) j
      · exact eq_step (code s) j k
    rcases u with u|⟨j,b⟩
    · rcases u with ⟨j,b⟩|⟨⟨j,b⟩,k⟩
      · exact hp_zero (H j b) w
      · exact hp_step (H j b) w k
    · intro active
      have eq := (eq_last (code s) j).mp active
      subst j
      change legal (code s) ∧ digest s b=if branch s=0 then 0 else hp (H (code s) b) w n
      rw [hp_last]
      exact ⟨sat.2.2.1,sat.2.2.2 b⟩
theorem graph_count (legal : Code d → Prop) (H : Code d → Fin 5 → Vec n) (x : Vec n)
    (z : Fin (d+9) → Color) :
    quantity _ (numericGraph vars (rule legal H)) (Sum.elim x z)=
    (univ.filter fun e : Color ≃ Color => accepts legal H (fun i => e.symm (x i)) (data e z)).card := by
  classical
  rw [numeric_count]
  let f (e : Color ≃ Color) := (e,canonical H (fun i => e.symm (x i)) (data e z))
  let F := univ.filter fun e : Color ≃ Color => accepts legal H (fun i => e.symm (x i)) (data e z)
  have eq : semantic vars (rule legal H) (Sum.elim x z)=F.image f := by
    ext w
    obtain ⟨e,a⟩ := w
    simp only [semantic,mem_filter,mem_univ,true_and,sat_iff,mem_image,F]
    constructor
    · rintro ⟨rfl,ok⟩;exact ⟨e,ok,rfl⟩
    · rintro ⟨e',ok,eq⟩
      change (e',canonical H (fun i => e'.symm (x i)) (data e' z))=(e,a) at eq
      cases eq;exact ⟨rfl,ok⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
end PEqualNP.Outside.L_pcx_682_aux.Approx

namespace PEqualNP.Outside.L_pcx_682_aux.Approx
open Finset CSP Hash
open scoped Classical
variable {n d m : ℕ} (idc : Fin m ↪ Code d) (H : Bank n m)
def legal (j : Code d) := ∃ i,idc i=j
noncomputable def rows (j : Code d) : Fin 5 → Vec n :=
  if h : legal idc j then H h.choose else 0
theorem rows_at (i : Fin m) : rows idc H (idc i)=H i := by
  have h : legal idc (idc i) := ⟨i,rfl⟩
  simp only [rows,dif_pos h]
  rw [idc.injective h.choose_spec]
abbrev Key (m : ℕ) := (Color ≃ Color) × (Fin m × Bool)
def bit : Bool → Color | false => 0 | true => 1
theorem bit_inj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

def raw (x : Vec n) (k : Key m) : Share d → Color
  | .inl v => v
  | .inr (.inl _) => bit k.2.2
  | .inr (.inr (.inl b)) => if k.2.2 then dot (H k.2.1 b) (fun i => k.1.symm (x i)) else 0
  | .inr (.inr (.inr j)) => idc k.2.1 j
noncomputable def message (x : Vec n) (k : Key m) (i : Fin (d+9)) :=
  k.1 (raw idc H x k ((address d).symm i))
theorem at_part (x : Vec n) (k : Key m) (s : Share d) : message idc H x k (address d s)=k.1 (raw idc H x k s) := by simp [message]
theorem decode_msg (x : Vec n) (k : Key m) : data k.1 (message idc H x k)=raw idc H x k := by
  funext s;simp [data,at_part]
theorem parameters {x y : Vec n} {k l : Key m} (eq : message idc H x k=message idc H y l) : k=l := by
  obtain ⟨e,i,b⟩ := k;obtain ⟨f,j,c⟩ := l
  have parts (s : Share d) := congrFun eq (address d s)
  simp only [at_part] at parts
  have pal : e=f := Equiv.ext (fun v => parts (.inl v))
  subst f
  have ij : i=j := idc.injective (funext fun q => e.injective (parts (.inr (.inr (.inr q)))))
  have bc : b=c := bit_inj (e.injective (parts (.inr (.inl ()))))
  subst j;subst c;rfl
theorem message_inj (x : Vec n) : Function.Injective (message idc H x) := fun _ _ eq => parameters idc H eq
theorem accepts_msg (x : Vec n) (k : Key m) :
    accepts (legal idc) (rows idc H) (fun i => k.1.symm (x i)) (data k.1 (message idc H x k)) := by
  rw [decode_msg]
  rcases k with ⟨e,i,b⟩
  have codeEq : code (raw idc H x (e,i,b))=idc i := rfl
  refine ⟨fun _ => rfl,?_,codeEq ▸ ⟨i,rfl⟩,?_⟩
  · cases b <;> simp [branch,raw,bit]
  · intro j
    rw [codeEq,rows_at]
    cases b <;> simp [branch,digest,raw,bit]
theorem accepted_iff (x : Vec n) (z : Fin (d+9) → Color) (e : Color ≃ Color) :
    accepts (legal idc) (rows idc H) (fun i => e.symm (x i)) (data e z) ↔
    ∃ i b,z=message idc H x (e,i,b) := by
  constructor
  · rintro ⟨pal,branches,⟨i,codeEq⟩,val⟩
    obtain ⟨b,hb⟩ : ∃ b,branch (data e z)=bit b := branches.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    refine ⟨i,b,?_⟩
    funext j
    obtain ⟨s,rfl⟩ := (address d).surjective j
    rw [at_part]
    apply e.symm_apply_eq.mp
    change data e z s=raw idc H x (e,i,b) s
    rcases s with k|s
    · exact pal k
    rcases s with u|s
    · cases u;exact hb
    rcases s with v|q
    · have hv := val v
      rw [←codeEq,rows_at,hb] at hv
      change digest (data e z) v=_
      cases b <;> simpa [bit,raw] using hv
    · exact (congrFun codeEq q).symm
  · rintro ⟨i,b,rfl⟩;exact accepts_msg idc H x (e,i,b)
noncomputable def msgs (x : Vec n) : Finset (Fin (d+9) → Color) := univ.image (message idc H x)
theorem output_count (x : Vec n) (z : Fin (d+9) → Color) :
    quantity _ (numericGraph vars (rule (legal idc) (rows idc H))) (Sum.elim x z)=if z∈msgs idc H x then 1 else 0 := by
  classical
  rw [graph_count]
  by_cases hz : z∈msgs idc H x
  · rw [if_pos hz]
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    have eq : (univ.filter fun e : Color ≃ Color => accepts (legal idc) (rows idc H) (fun i => e.symm (x i)) (data e (message idc H x k)))={k.1} := by
      ext e
      simp only [mem_filter,mem_univ,true_and,accepted_iff,mem_singleton]
      constructor
      · rintro ⟨i,b,m⟩;exact (congrArg Prod.fst (parameters idc H m)).symm
      · rintro rfl;exact ⟨k.2.1,k.2.2,rfl⟩
    rw [eq,card_singleton]
  · rw [if_neg hz,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨i,b,rfl⟩ := (accepted_iff ..).mp (mem_filter.mp he).2
    exact hz (mem_image.mpr ⟨(e,i,b),mem_univ _,rfl⟩)
theorem same_message (x y : Vec n) (e : Color ≃ Color) (i : Fin m) (b : Bool) :
    message idc H x (e,i,b)=message idc H y (e,i,b) ↔
      b=false ∨ value H i (fun k => e.symm (x k))=value H i (fun k => e.symm (y k)) := by
  cases b with
  | false =>
    refine ⟨fun _ => .inl rfl,fun _ => ?_⟩
    funext j
    obtain ⟨s,rfl⟩ := (address d).surjective j
    simp only [at_part]
    rcases s with k|u
    · rfl
    rcases u with u|v
    · rfl
    rcases v with k|k <;> rfl
  | true =>
    simp only [Bool.true_eq_false,false_or]
    constructor
    · intro eq;funext k
      have h := congrFun eq (address d (.inr (.inr (.inl k))))
      simp only [at_part] at h
      exact e.injective h
    · intro hv
      funext j
      obtain ⟨s,rfl⟩ := (address d).surjective j
      simp only [at_part]
      apply congrArg e
      rcases s with p|u
      · rfl
      rcases u with u|v
      · rfl
      rcases v with k|k
      · exact congrFun hv k
      · rfl
end PEqualNP.Outside.L_pcx_682_aux.Approx

namespace PEqualNP.Outside.L_pcx_682_aux.Approx
open CSP Hash Finset
open scoped Classical
variable {n d m : ℕ} (idc : Fin m ↪ Code d) (H : Bank n m)
def normWord (e : Color ≃ Color) (x : Vec n) : Vec n := fun k => e.symm (x k)
noncomputable def collisions (x y : Vec n) (e : Color ≃ Color) :=
  (univ.filter (fun i => value H i (normWord e x)=value H i (normWord e y))).card
noncomputable def score (x y : Vec n) := ∑ e : Color ≃ Color,(m+collisions H x y e)
theorem present (x y : Vec n) (k : Key m) : message idc H x k∈msgs idc H y ↔
    (k.2.2=false ∨ value H k.2.1 (normWord k.1 x)=value H k.2.1 (normWord k.1 y)) := by
  constructor
  · intro mem
    obtain ⟨l,_,eq⟩ := mem_image.mp mem
    have same := parameters idc H eq
    subst l
    exact (same_message idc H x y ..).mp eq.symm
  · intro h
    exact mem_image.mpr ⟨k,mem_univ _,((same_message idc H x y ..).mpr h).symm⟩
theorem score_sum (x y : Vec n) :
    score H x y = ∑ z : Fin (d+9) → Color,
      quantity _ (numericGraph vars (rule (legal idc) (rows idc H))) (Sum.elim x z) *
      quantity _ (numericGraph vars (rule (legal idc) (rows idc H))) (Sum.elim y z) := by
  classical
  symm
  simp_rw [output_count]
  have prod (z : Fin (d+9) → Color) :
      (if z∈msgs idc H x then (1:ℕ) else 0)*(if z∈msgs idc H y then 1 else 0)=
      if z∈msgs idc H x then (if z∈msgs idc H y then 1 else 0) else 0 := by
    by_cases hx : z∈msgs idc H x <;> simp [hx]
  simp_rw [prod]
  rw [←sum_filter]
  simp only [filter_mem_eq_inter,univ_inter]
  unfold msgs
  rw [sum_image (fun a _ b _ eq => message_inj idc H x eq)]
  change ∑ k : Key m,(if message idc H x k∈msgs idc H y then 1 else 0)=_
  simp_rw [present]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.true_eq_false,false_or,true_or,ite_true]
  rw [sum_add_distrib]
  simp [collisions,add_comm]
theorem coll_diag (x : Vec n) (e : Color ≃ Color) : collisions H x x e=m := by simp [collisions]
theorem coll_bound {x y : Vec n} (ne : x≠y) (e : Color ≃ Color)
    (sep : ∀ v : Vec n,v≠0 → 4*(zeroes H v).card ≤ m) : 4*collisions H x y e ≤ m := by
  let w := normWord e x-normWord e y
  have nz : w≠0 := by
    intro eq
    have hv := sub_eq_zero.mp eq
    exact ne (funext fun i => e.symm.injective (congrFun hv i))
  have same : (univ.filter (fun i => value H i (normWord e x)=value H i (normWord e y)))=zeroes H w := by
    ext i
    simp only [zeroes,mem_filter,mem_univ,true_and]
    constructor
    · intro h;funext b
      exact (dot_sub _ _ _).trans (sub_eq_zero.mpr (congrFun h b))
    · intro h;funext b
      exact sub_eq_zero.mp ((dot_sub _ _ _).symm.trans (congrFun h b))
  unfold collisions;rw [same];exact sep _ nz
theorem bounds_score (sep : ∀ v : Vec n,v≠0 → 4*(zeroes H v).card ≤ m) (x y : Vec n) :
    (6*m)*T x y ≤ score H x y ∧ 4*score H x y ≤ 4*((6*m)*T x y)+(6*m) ∧ (x=y → score H x y=2*(6*m)) := by
  classical
  by_cases eq : x=y
  · subst y
    have tt : T x x=2 := if_pos rfl
    rw [tt]
    simp [score,coll_diag,Fintype.card_perm,ZMod.card,Nat.factorial] <;> omega
  · have tt : T x y=1 := if_neg eq
    rw [tt,mul_one]
    simp only [eq,false_implies,and_true]
    have sc : score H x y=6*m + ∑ e : Color ≃ Color,collisions H x y e := by
      simp [score,sum_add_distrib,Fintype.card_perm,ZMod.card,Nat.factorial]
    have bound : 4*(∑ e : Color ≃ Color,collisions H x y e) ≤ 6*m := by
      rw [Finset.mul_sum]
      have h := Finset.sum_le_sum (s := (univ : Finset (Color ≃ Color))) (fun e _ => coll_bound H eq e sep)
      simpa [Fintype.card_perm,ZMod.card,Nat.factorial] using h
    omega
end PEqualNP.Outside.L_pcx_682_aux.Approx

namespace PEqualNP.Outside.L_pcx_682_aux.Approx
open CSP
abbrev budget : ℕ := 1000000*(3^81+1)
def width (n : ℕ) := Nat.clog 3 (4*(n+1))
theorem fits (n : ℕ) : 4*(n+1) ≤ 3^width n := Nat.le_pow_clog (by decide) _
theorem width_le (n : ℕ) : width n ≤ 4*(n+1) := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_pow_self (by decide : 1 < 3)).le
theorem slots_le (n : ℕ) : 3^width n ≤ 12*(n+1) := by
  have small := Nat.pow_pred_clog_lt_self 3 (show 1 < 4*(n+1) by omega)
  change 3^(width n-1) < 4*(n+1) at small
  cases h : width n with
  | zero => simp;omega
  | succ k =>
    rw [h] at small
    simp only [Nat.succ_sub_one] at small
    rw [pow_succ];omega
noncomputable def chooseId (n : ℕ) : Fin (4*(n+1)) ↪ Code (width n) :=
  (Fin.castLEEmb (fits n)).trans (Fintype.equivFinOfCardEq (show Fintype.card (Code (width n))=3^width n by simp [Code,ZMod.card])).symm.toEmbedding
theorem interface_size (n : ℕ) : 3^(width n+9) ≤ budget*(n+1) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_right (3^9) (slots_le n)
  calc
    _ ≤ 12*(n+1)*3^9 := h
    _ = (12*3^9)*(n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
theorem private_size (n : ℕ) :
    Fintype.card (Aux (Priv n (width n)) (Rule n (width n)) 4)+Fintype.card (Aux (Priv n (width n)) (Rule n (width n)) 4)
      ≤ budget*(n+1)^2 := by
  let k := 3^width n
  have hk : k ≤ 12*(n+1) := slots_le n
  have hd : width n ≤ 4*(n+1) := width_le n
  have hkd := Nat.mul_le_mul hk hd
  have hkn := Nat.mul_le_mul_right n hk
  have hksq : k ≤ 12*(n+1)^2 := hk.trans (by nlinarith)
  have s : Fintype.card (Aux (Priv n (width n)) (Rule n (width n)) 4)=
      k*(width n+1)+k*5*(n+1)+(3+(3+(1+(k+k*width n+(k*5+k*5*n+k*5))))*(3^81)) := by
    simp [Aux,Priv,Rule,Code,Table,Tuple,k,ZMod.card]
  rw [s]
  have sizeJ : 3+(1+(k+k*width n+(k*5+k*5*n+k*5))) ≤ 1000*(n+1)^2 := by nlinarith
  have sizeP : k*(width n+1)+k*5*(n+1)+3 ≤ 1000*(n+1)^2 := by nlinarith
  have extra := Nat.mul_le_mul_right (3^81) sizeJ
  unfold budget
  nlinarith
end PEqualNP.Outside.L_pcx_682_aux.Approx

namespace PEqualNP.Outside.L_pcx_682_aux
open Finset CSP
open scoped Classical
def Host {n : ℕ} (h L : ℕ) (f : W n → W n → ℕ) :=
  ∃ (a b : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin a)) (H : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin b)),
    a+b ≤ L ∧ ∀ x y,f x y=∑ z : W h,quantity a G (Sum.elim x z)*quantity b H (Sum.elim y z)
theorem host_lower {n h L D : ℕ} {f : W n → W n → ℕ} (pos : 0 < D) (host : Host h L f) :
    ((∀ x y,f x y=D*T x y) → n ≤ h) ∧
    ((∀ x y,4*f x y ≤ 4*(D*T x y)+D ∧ 4*(D*T x y) ≤ 4*f x y+D) → 3^n ≤ (10:ℕ)^(3^h)) := by
  classical
  obtain ⟨a,b,G,H,_,ev⟩ := host
  let A (x : W n) (z : W h) : ℝ := quantity a G (Sum.elim x z)
  let B (z : W h) (x : W n) : ℝ := quantity b H (Sum.elim x z)
  have realEq (x y : W n) : (f x y : ℝ)=∑ z,A x z*B z y := by
    dsimp only [A,B]
    exact_mod_cast ev x y
  have dpos : (0:ℝ) < D := by exact_mod_cast pos
  constructor
  · intro exactVal
    apply exact_lower A B D dpos
    intro x y;rw [←realEq,exactVal];push_cast;rfl
  · intro approx
    let R (x y : W n) := 2*(f x y:ℝ)/(D:ℝ)
    have l (x y : W n) : 2*(T x y:ℝ)-1/2 ≤ R x y := by
      apply (le_div_iff₀ dpos).mpr
      have b : 4*((D:ℝ)*(T x y:ℝ)) ≤ 4*(f x y:ℝ)+D := by exact_mod_cast (approx x y).2
      linarith
    have u (x y : W n) : R x y ≤ 2*(T x y:ℝ)+1/2 := by
      apply (div_le_iff₀ dpos).mpr
      have b : 4*(f x y:ℝ) ≤ 4*((D:ℝ)*(T x y:ℝ))+D := by exact_mod_cast (approx x y).1
      linarith
    apply pack_lower (fun x z => (2/(D:ℝ))*A x z) B R
    · intro x y;unfold R;rw [realEq]
      simp only [mul_assoc,←Finset.mul_sum]
      ring
    · intro x y
      have lo := l x y
      have hi := u x y
      by_cases eq : x=y
      · subst y;norm_num [T] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
      · norm_num [T,eq] at lo hi ⊢;exact ⟨by linarith,by linarith⟩
    · intro x;have lo := l x x;norm_num [T] at lo ⊢;linarith
    · intro x y ne;have hi := u x y;norm_num [T,ne] at hi ⊢;linarith
theorem exact_host (n C : ℕ) (large : 10+3*3^27 ≤ C) : Host n (C*(n+1)) (fun x y : W n => 36*T x y) := by
  refine ⟨_,_,numericGraph Exact.lv Exact.lr,numericGraph Exact.rv Exact.rr,(Exact.limit n).trans (Nat.mul_le_mul_right _ large),?_⟩
  exact fun x y => (Exact.both x y).symm
end PEqualNP.Outside.L_pcx_682_aux

namespace PEqualNP.Outside.L_pcx_682_aux
open CSP Hash Approx
theorem small_host (n : ℕ) : ∃ (h D : ℕ) (f : W n → W n → ℕ), 0 < D ∧ D ≤ budget*(n+1) ∧
    3^h ≤ budget*(n+1) ∧ Host h (budget*(n+1)^2) f ∧
    ∀ x y,D*T x y ≤ f x y ∧ 4*f x y ≤ 4*(D*T x y)+D ∧ (x=y → f x y=2*D) := by
  classical
  obtain ⟨H,sep⟩ := family n
  let I := chooseId n
  let M := 4*(n+1)
  refine ⟨width n+9,6*M,score H,by dsimp [M];omega,?_,interface_size n,?_,bounds_score H sep⟩
  · calc
      6*M = 24*(n+1) := by dsimp [M];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  · let G := numericGraph vars (rule (legal I) (rows I H))
    exact ⟨_,_,G,G,private_size n,score_sum I H⟩
end PEqualNP.Outside.L_pcx_682_aux


namespace PEqualNP.Outside.L_pcx_682_aux
theorem equal_filter_card {A : Type} {P Q : A → Prop} {u v : Fintype A}
    {p : DecidablePred P} {q : DecidablePred Q} (same : ∀ a,P a ↔ Q a) :
    (@Finset.filter A P p (@Finset.univ A u)).card=(@Finset.filter A Q q (@Finset.univ A v)).card := by
  have eq : P=Q := funext fun a => propext (same a)
  subst Q
  cases Subsingleton.elim u v
  cases Subsingleton.elim p q
  rfl
end PEqualNP.Outside.L_pcx_682_aux
open PEqualNP.Outside.L_pcx_682_aux
set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_pcx_682 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
  let W := Fin n → Fin 3
  let T := fun x y : W => if x = y then (2 : ℕ) else 1
  let host := fun (h limit : ℕ) (f : W → W → ℕ) =>
    let count := fun (a : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin a))
        (x : W) (z : Fin h → Fin 3) =>
      (Finset.univ.filter (fun y : Fin a → Fin 3 =>
        let c := Sum.elim (Sum.elim x z) y
        ∀ v w, G.Adj v w → c v ≠ c w)).card
    ∃ (a b : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin a))
        (H : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin b)), a+b ≤ limit ∧
      ∀ x y, f x y = Finset.univ.sum (fun z : Fin h → Fin 3 =>
        count a G x z * count b H y z)
  (∀ (h limit D : ℕ) (f : W → W → ℕ), 0 < D → host h limit f →
    ((∀ x y, f x y = D * T x y) → n ≤ h) ∧
    ((∀ x y, 4 * f x y ≤ 4 * (D * T x y) + D ∧
       4 * (D * T x y) ≤ 4 * f x y + D) → 3 ^ n ≤ 10 ^ (3 ^ h))) ∧
  host n (C * (n+1)) (fun x y => 36 * T x y) ∧
  ∃ (h D : ℕ) (f : W → W → ℕ), 0 < D ∧ D ≤ C * (n+1) ∧
    3 ^ h ≤ C * (n+1) ∧ host h (C * (n+1)^2) f ∧
    ∀ x y, D * T x y ≤ f x y ∧ 4 * f x y ≤ 4 * (D * T x y) + D ∧
      (x = y → f x y = 2 * D)) := by
  classical
  refine ⟨Approx.budget,by decide,?_⟩
  intro n Words table host
  have sameTable (x y : Words) : table x y=T x y := by
    by_cases eq : x=y <;> simp [table,T,eq]
  have sameHost (h limit : ℕ) (f : Words → Words → ℕ) : host h limit f ↔ Host h limit f := by
    dsimp only [host,Host]
    apply exists_congr;intro a
    apply exists_congr;intro b
    apply exists_congr;intro G
    apply exists_congr;intro H
    apply and_congr_right;intro _
    apply forall_congr';intro x
    apply forall_congr';intro y
    apply Iff.of_eq
    apply congrArg (fun rhs : ℕ => f x y=rhs)
    apply Finset.sum_congr (by ext;simp)
    intro z _
    apply congrArg₂ (fun a b : ℕ => a*b)
    all_goals
      apply equal_filter_card
      intro assignment
      rfl
  simp_rw [sameTable,sameHost]
  exact ⟨fun _ _ _ _ pos h => host_lower pos h,exact_host n _ (by decide),small_host n⟩


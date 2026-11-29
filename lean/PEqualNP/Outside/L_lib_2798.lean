import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2798

abbrev Word (n : Nat) := Fin (n+1) → Fin 3

def Separated {W H : Type*} (hash : W → H) (language : Set W) : Prop :=
  Set.InjOn hash language

def HasLetter {n : Nat} {H : Type*} (hash : Word n → H) (language : Set (Word n))
    (bucket : H) (x : Fin (n+1)) (a : Fin 3) : Prop :=
  ∃ u ∈ language, hash u = bucket ∧ u x = a

def Box {n : Nat} {H : Type*} (hash : Word n → H) (A D : Set (Word n))
    (bucket : H) (u : Word n) : Prop :=
  ∀ x, HasLetter hash A bucket x (u x) ∧ HasLetter hash D bucket x (u x)

theorem box_self {n : Nat} {H : Type*} (hash : Word n → H) {A D : Set (Word n)}
    {u : Word n} (hA : u ∈ A) (hD : u ∈ D) : Box hash A D (hash u) u :=
  fun _ => ⟨⟨u,hA,rfl,rfl⟩,⟨u,hD,rfl,rfl⟩⟩

theorem box_eq {n : Nat} {H : Type*} {hash : Word n → H} {A D : Set (Word n)}
    (sep : Separated hash A ∨ Separated hash D) {bucket : H} {u v : Word n}
    (hu : Box hash A D bucket u) (hv : Box hash A D bucket v) : u = v := by
  funext x
  have same {L : Set (Word n)} (h : Separated hash L)
      (au : HasLetter hash L bucket x (u x)) (av : HasLetter hash L bucket x (v x)) :
      u x = v x := by
    obtain ⟨a,ha,ka,va⟩ := au
    obtain ⟨b,hb,kb,vb⟩ := av
    exact va.symm.trans ((congrFun (h ha hb (ka.trans kb.symm)) x).trans vb)
  exact sep.elim (fun h => same h (hu x).1 (hv x).1) (fun h => same h (hu x).2 (hv x).2)

def step {n : Nat} {H : Type*} (hash : Word n → H) (A : Set (Word n))
    (R : Word n → Word n → Prop) (v : Word n) : Prop :=
  let D := {u | ∃ w, R u w}
  ∃ b, (∃ a ∈ A, Box hash A D b a) ∧ ∃ u, Box hash A D b u ∧ R u v

theorem step_complete {n : Nat} {H : Type*} (hash : Word n → H) {A : Set (Word n)}
    {R : Word n → Word n → Prop} {u v} (ha : u ∈ A) (r : R u v) : step hash A R v := by
  have h := box_self hash ha (show u ∈ {a | ∃ w, R a w} from ⟨v,r⟩)
  exact ⟨_, ⟨u,ha,h⟩,u,h,r⟩

def center {n : Nat} {H : Type*} (hash : Word n → H) (A Z : Set (Word n))
    (R : Word n → Word n → Prop) : Prop :=
  let L := fun b => Box hash A {a | ∃ w, R a w} b
  let U := fun b => Box hash Z {w | ∃ a, R a w} b
  ∃ b c, (∃ a ∈ A, L b a) ∧ (∃ w ∈ Z, U c w) ∧ ∃ u v, L b u ∧ U c v ∧ R u v

theorem center_complete {n : Nat} {H : Type*} (hash : Word n → H) {A Z : Set (Word n)}
    {R : Word n → Word n → Prop} {u v} (hu : u ∈ A) (hv : v ∈ Z) (r : R u v) :
    center hash A Z R := by
  have l := box_self hash hu (show u ∈ {a | ∃ w, R a w} from ⟨v,r⟩)
  have h := box_self hash hv (show v ∈ {w | ∃ a, R a w} from ⟨u,r⟩)
  exact ⟨_,_,⟨u,hu,l⟩,⟨v,hv,h⟩,u,v,l,h,r⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798

open Polynomial

noncomputable def wordPoly {n p : Nat} (w : Word n) : Polynomial (ZMod p) :=
  ∑ x, monomial x.val ((w x).val : ZMod p)

theorem wordPoly_coeff {n p : Nat} (w : Word n) (x : Fin (n+1)) :
    (wordPoly (p := p) w).coeff x.val = (w x).val := by
  classical
  rw [wordPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [coeff_monomial, (show y.val ≠ x.val from fun h => hy (Fin.ext h))]
  · simp

theorem wordPoly_injective {n p : Nat} (p3 : 3 ≤ p) :
    Function.Injective (wordPoly (n := n) (p := p)) := by
  intro u v h
  funext x
  have eq := congrArg (fun f : Polynomial (ZMod p) => f.coeff x.val) h
  simp only [wordPoly_coeff] at eq
  have hu : (u x).val < p := lt_of_lt_of_le (u x).isLt p3
  have hv : (v x).val < p := lt_of_lt_of_le (v x).isLt p3
  exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt hu,ZMod.val_natCast_of_lt hv] using congrArg ZMod.val eq)

theorem wordPoly_degree {n p : Nat} (w : Word n) : (wordPoly (p := p) w).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le ..).trans (by have := i.isLt; omega)

noncomputable def fingerprint {n p : Nat} (a : ZMod p) (w : Word n) : ZMod p :=
  (wordPoly w).eval a

theorem fingerprint_sum {n p : Nat} (a : ZMod p) (w : Word n) :
    fingerprint a w = ∑ x, (w x).val * a^x.val := by
  simp [fingerprint, wordPoly, eval_finsetSum, eval_monomial]

noncomputable def collision {n p : Nat} [Fact p.Prime] (u v : Word n) : Finset (ZMod p) :=
  ((wordPoly u - wordPoly v : Polynomial (ZMod p)).roots).toFinset

theorem collision_bound {n p : Nat} [Fact p.Prime] (u v : Word n) :
    (collision (p := p) u v).card ≤ n := by
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
    ((natDegree_sub_le ..).trans (max_le (wordPoly_degree _) (wordPoly_degree _))))

theorem collision_mem {n p : Nat} [Fact p.Prime] (p3 : 3 ≤ p) {u v : Word n} (ne : u ≠ v)
    {a : ZMod p} (eq : fingerprint a u = fingerprint a v) : a ∈ collision u v := by
  have hn : wordPoly (p := p) u - wordPoly v ≠ 0 := sub_ne_zero.mpr ((wordPoly_injective p3).ne ne)
  simpa [collision, Polynomial.mem_roots hn, Polynomial.IsRoot, fingerprint, sub_eq_zero] using eq

theorem commonFingerprint {n k p : Nat} [Fact p.Prime] {I : Type*} [Fintype I]
    (p3 : 3 ≤ p) (big : Fintype.card I * k^2 * n < p) (sets : I → Finset (Word n))
    (small : ∀ i, (sets i).card ≤ k) :
    ∃ a : ZMod p, ∀ i, Separated (fingerprint (n := n) a) (↑(sets i) : Set (Word n)) := by
  classical
  let pairs := fun i => sets i ×ˢ sets i
  let bad := fun i => (pairs i).biUnion fun uv => collision (p := p) uv.1 uv.2
  let allBad := Finset.univ.biUnion bad
  have bnd (i) : (bad i).card ≤ k^2*n := by
    apply (Finset.card_biUnion_le_card_mul _ _ n (fun _ _ => collision_bound ..)).trans
    dsimp [pairs]
    rw [Finset.card_product, pow_two]
    gcongr
    all_goals exact small _
  have count : allBad.card < Fintype.card (ZMod p) := by
    apply (Finset.card_biUnion_le_card_mul _ _ (k^2*n) (fun i _ => bnd i)).trans_lt
    simpa [Nat.mul_assoc] using big
  obtain ⟨a,ha⟩ : ∃ a : ZMod p, a ∉ allBad := by
    by_contra! h
    have full := Finset.eq_univ_iff_forall.mpr h
    simp [full] at count
  refine ⟨a,fun i u hu v hv eq => ?_⟩
  by_contra ne
  apply ha
  apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  apply Finset.mem_biUnion.mpr ⟨(u,v),Finset.mem_product.mpr ⟨hu,hv⟩,?_⟩
  exact collision_mem p3 ne eq

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798.Bank
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : ℕ}
abbrev Col (m : ℕ) := Fin m → Bool
def raw (x : Fin m → Fin n → Bool) (i : Fin m) := List.ofFn (x i)
def val (x : Fin m → Fin n → Bool) (gs : List Gate) (p : ℕ) : Col m :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
def conj (f g : Col m) : Col m := fun i => f i && g i
def disj (f g : Col m) : Col m := fun i => f i || g i
theorem wirelen (gs : List Gate) (u : List Bool) : ((Circuit.mk gs 0).wires u).length=u.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => simpa [Circuit.wires,List.foldl_append,Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) {p} (hp : p<n+gs.length) :
    val x (gs++[g]) p=val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : Fin m → Fin n → Bool) (gs : List Gate) (g : Gate) (i : Fin m) :
    val x (gs++[g]) (n+gs.length) i=g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ( ((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [←len,List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack (n) ⟨gs,0⟩)
    (ok : ∀ p∈g.inputs,p<n+gs.length) : ReadsBack (n) ⟨gs++[g],0⟩ := by
  intro j hj p hp
  simp only [List.length_append,List.length_singleton] at hj
  by_cases hj' : j<gs.length
  · apply h j hj' p
    simpa only [gateAt,List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j=gs.length := by omega
    apply ok
    simpa [gateAt,List.getD_append_right _ _ _ _ (le_refl _)] using hp


def Built (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m)) :=
  ∃ gs : List Gate, Monotone2 ⟨gs,0⟩ ∧ ReadsBack n ⟨gs,0⟩ ∧ gs.length≤k ∧
    ∀ f∈S, ∃ p<n+gs.length, val x gs p=f
variable {x : Fin m → Fin n → Bool} {k : ℕ} {S : Set (Col m)}

theorem start : Built x 0 (Set.range (fun j : Fin n => fun i => x i j)) := by
  refine ⟨[],by simp [Monotone2],by simp [ReadsBack],by simp,?_⟩
  rintro f ⟨j,rfl⟩
  exact ⟨j,by simp,by funext i; simp [val,Circuit.wires,raw]⟩
theorem Built.relax {K : ℕ} {T : Set (Col m)} (ih : Built x k S) (sz : k≤K) (sub : T⊆S) : Built x K T := by
  obtain ⟨gs,fan,back,le,signal⟩ := ih
  exact ⟨gs,fan,back,le.trans sz,fun f hf => signal f (sub hf)⟩

theorem Built.andGate {f z : Col m} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (conj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.and,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,conj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.orGate {f z : Col m} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (disj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.or,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,disj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

noncomputable def Grow (x : Fin m → Fin n → Bool) (k : ℕ) (S : Set (Col m))
    (b : ℕ) (f : Col m) := ∃ T, Built x (k+b) T ∧ S⊆T ∧ f∈T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col m) (b : ℕ) (H : Built x k S)
    (make : ∀ {K T}, Built x K T → S⊆T → ∀ a∈s, Grow x K T b (F a)) :
    ∃ T, Built x (k+s.card*b) T ∧ S⊆T ∧ ∀ a∈s, F a∈T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T,by simpa [Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.add_assoc] using hT,sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => true)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∀ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col m) (H : Built x k S)
    (unit : (fun _ => false)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∃ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]


end PEqualNP.Outside.L_lib_2798.Bank

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank

variable {m n : Nat} {x : Fin m → Fin n → Bool}

noncomputable def wire (P : Fin m → Prop) : Col m := fun i => decide (P i)

def Recipe (x : Fin m → Fin n → Bool) (S : Set (Col m)) (b : Nat) (P : Fin m → Prop) :=
  ∀ {K U}, Built x K U → S ⊆ U → Grow x K U b (wire P)

theorem stored {S : Set (Col m)} {P : Fin m → Prop} (hp : wire P ∈ S) : Recipe x S 0 P :=
  fun h sub => ⟨_,by simpa using h,Set.Subset.rfl,sub hp⟩

theorem Recipe.allow {S : Set (Col m)} {P : Fin m → Prop} {c d} (r : Recipe x S c P)
    (le : c ≤ d) : Recipe x S d P := by
  intro K U h sub
  obtain ⟨V,hV,uv,hp⟩ := r h sub
  exact ⟨V,hV.relax (by omega) Set.Subset.rfl,uv,hp⟩

theorem Recipe.both {S : Set (Col m)} {P Q : Fin m → Prop} {c d}
    (r : Recipe x S c P) (t : Recipe x S d Q) : Recipe x S (c+d+1) (fun i => P i ∧ Q i) := by
  intro K U h sub
  obtain ⟨V,hV,uv,p⟩ := r h sub
  obtain ⟨W,hW,vw,q⟩ := t hV (sub.trans uv)
  obtain gate := hW.andGate (vw p) q
  refine ⟨_,gate.relax (by omega) Set.Subset.rfl, (uv.trans vw).trans (Set.subset_insert _ _),?_⟩
  apply Set.mem_insert_iff.mpr
  left
  funext i
  simp [wire,conj,Bool.decide_and]

theorem existsRecipe {S : Set (Col m)} {I : Type} [Fintype I] (P : I → Fin m → Prop)
    (falseWire : (fun _ => false) ∈ S) (b : Nat) (recipes : ∀ j, Recipe x S b (P j)) :
    Recipe x S (Fintype.card I * (b+1)) (fun z => ∃ j, P j z) := by
  intro K U h sub
  obtain ⟨V,hV,uv,ps⟩ := batch Finset.univ (fun j => wire (P j)) b h
    (fun hT subT j _ => recipes j hT (sub.trans subT))
  obtain ⟨W,hW,vw,out⟩ := anyFold Finset.univ (fun j => wire (P j)) hV
    (uv (sub falseWire)) ps
  refine ⟨W,hW.relax (by simp [Nat.mul_add,Nat.add_assoc]) Set.Subset.rfl,uv.trans vw,?_⟩
  convert out using 1
  funext z
  simp [wire]

def walkTo {I : Type} [Fintype I] {J : Type} [Fintype J]
    (init : I → Fin m → Prop) (edge : Nat → I → J → I → Fin m → Prop) :
    Nat → I → Fin m → Prop
  | 0, u, z => init u z
  | t+1, v, z => ∃ pair : I × J, walkTo init edge t pair.1 z ∧ edge t pair.1 pair.2 v z

theorem walkTo_iff {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
    (init : I → Fin m → Prop) (edge : Nat → I → J → I → Fin m → Prop) (t : Nat) (v : I) (z : Fin m) :
    walkTo init edge t v z ↔ ∃ p : Nat → I, ∃ labels : Nat → J, p t = v ∧ init (p 0) z ∧
      ∀ i < t, edge i (p i) (labels i) (p (i+1)) z := by
  classical
  induction t generalizing v with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => v,fun _ => Classical.choice inferInstance,rfl,h,by simp⟩
    · rintro ⟨p,_,eq,h,_⟩
      exact eq ▸ h
  | succ t ih =>
    constructor
    · rintro ⟨⟨u,b⟩,prev,step⟩
      obtain ⟨p,l,atT,first,edges⟩ := (ih u).mp prev
      refine ⟨Function.update p (t+1) v,Function.update l t b,by simp,by simpa using first,?_⟩
      intro i hi
      by_cases eq : i=t
      · subst i
        simpa [atT] using step
      · have lt : i<t := by omega
        simpa [Function.update_of_ne (show i ≠ t+1 by omega), Function.update_of_ne eq,
          Function.update_of_ne (show i+1 ≠ t+1 by omega)] using edges i lt
    · rintro ⟨p,l,last,first,edges⟩
      exact ⟨(p t,l t),(ih _).mpr ⟨p,l,rfl,first,fun i hi => edges i (by omega)⟩,last ▸ edges t (by omega)⟩

theorem reachTable {I J : Type} [Fintype I] [Fintype J] {S : Set (Col m)}
    (falseWire : (fun _ => false) ∈ S) (init : I → Fin m → Prop)
    (edge : Nat → I → J → I → Fin m → Prop) (e t : Nat)
    (base : ∀ u, wire (init u) ∈ S)
    (buildEdge : ∀ i < t, ∀ u b v, Recipe x S e (edge i u b v)) {K}
    (built : Built x K S) :
    ∃ U, Built x (K+t*(Fintype.card I * (Fintype.card (I×J) * (e+2)))) U ∧
    S ⊆ U ∧ ∀ u, wire (walkTo init edge t u) ∈ U := by
  induction t with
  | zero => exact ⟨S,by simpa using built,Set.Subset.rfl,base⟩
  | succ t ih =>
    obtain ⟨U,hU,su,prev⟩ := ih (fun i hi => buildEdge i (by omega))
    let stepCost := Fintype.card (I×J) * (e+2)
    have mk (v : I) : Recipe x U stepCost (walkTo init edge (t+1) v) := by
      apply existsRecipe (fun (pair : I × J) z => walkTo init edge t pair.1 z ∧ edge t pair.1 pair.2 v z)
        (su falseWire) (e+1)
      intro pair
      have left : Recipe x U 0 (walkTo init edge t pair.1) := stored (prev pair.1)
      have right : Recipe x U e (edge t pair.1 pair.2 v) := fun h sub =>
        buildEdge t (by omega) _ _ _ h (su.trans sub)
      intro K T ht ut
      simpa using left.both right ht ut
    obtain ⟨V,hV,uv,done⟩ := batch Finset.univ (fun v => wire (walkTo init edge (t+1) v)) stepCost hU
      (fun h sub v _ => mk v h sub)
    exact ⟨V,hV.relax (by simp [stepCost,Nat.succ_mul,Nat.add_assoc]) Set.Subset.rfl,
      su.trans uv,fun v => done v (Finset.mem_univ _)⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank

variable {m inputs : Nat} {x : Fin m → Fin inputs → Bool} {S : Set (Col m)}

theorem Recipe.congr {P R : Fin m → Prop} {b} (h : Recipe x S b P) (eq : ∀ z, P z ↔ R z) :
    Recipe x S b R := by
  have same : wire P = wire R := by funext z; simp [wire,eq]
  intro k U hU sub
  obtain ⟨V,hV,uv,hit⟩ := h hU sub
  exact ⟨V,hV,uv,same ▸ hit⟩

theorem Recipe.test {P : Fin m → Prop} {b} (h : Recipe x S b P) (C : Prop)
    (zero : (fun _ => false) ∈ S) : Recipe x S b (fun z => C ∧ P z) := by
  by_cases ok : C
  · exact h.congr (by simp [ok])
  · have f : wire (fun _ : Fin m => False) ∈ S := by
      have eq : wire (fun _ : Fin m => False) = fun _ => false := by funext z; simp [wire]
      rwa [eq]
    have f0 : Recipe x S 0 (fun _ => False) := stored f
    have stub : Recipe x S b (fun _ => False) := Recipe.allow f0 (Nat.zero_le b)
    exact stub.congr (by simp [ok])

structure Row (Q : Type) (m : Nat) where
  start : Q → Fin m → Prop
  stop : Q → Fin m → Prop
  edge : Nat → Q → Fin 3 → Fin 3 → Q → Fin m → Prop

abbrev Mask (m : Nat) := Nat → Fin 3 → Fin m → Prop
def path {n : Nat} {Q : Type} (r : Row Q m) (u v : Word n) (z : Fin m) : Prop :=
  ∃ state : Nat → Q, r.start (state 0) z ∧ r.stop (state (n+1)) z ∧
    ∀ t : Fin (n+1), r.edge t.val (state t.val) (u t) (v t) (state (t.val+1)) z

def fits {n : Nat} (M : Mask m) (w : Word n) (z : Fin m) := ∀ i, M i.val (w i) z

def Query {n p : Nat} {Q : Type} (r : Row Q m) (a : ZMod p) (C : ZMod p → Prop)
    (M N : Mask m) (z : Fin m) : Prop :=
  ∃ u v : Word n, path r u v z ∧ fits M u z ∧ fits N v z ∧ C (fingerprint a v)

def hashSum {p : Nat} (a : ZMod p) (v : Nat → Fin 3) (t : Nat) : ZMod p :=
  ∑ j ∈ Finset.range t, (v j).val * a^j

theorem full_hash {p n : Nat} (a : ZMod p) (v : Nat → Fin 3) :
    hashSum a v (n+1) = fingerprint a (fun t : Fin (n+1) => v t.val) := by
  rw [fingerprint_sum, Fin.sum_univ_eq_sum_range (fun t => (v t).val * a^t)]
  rfl

def scanStart {Q : Type} {p : Nat} (r : Row Q m) (u : Q × ZMod p) (z : Fin m) :=
  u.2 = 0 ∧ r.start u.1 z

def scanEdge {Q : Type} {p : Nat} (r : Row Q m) (a : ZMod p) (M N : Mask m)
    (t : Nat) (u : Q × ZMod p) (letter : Fin 3 × Fin 3) (v : Q × ZMod p) (z : Fin m) :=
  v.2 = u.2 + letter.2.val * a^t ∧
    (r.edge t u.1 letter.1 letter.2 v.1 z ∧ M t letter.1 z) ∧ N t letter.2 z

def scan {Q : Type} [Fintype Q] {p : Nat} [Fact p.Prime] (r : Row Q m) (a : ZMod p)
    (C : ZMod p → Prop) (n : Nat) (M N : Mask m) (z : Fin m) : Prop :=
  ∃ v : Q × ZMod p, walkTo (scanStart r) (scanEdge r a M N) (n+1) v z ∧
    (C v.2 ∧ r.stop v.1 z)

theorem scan_iff {Q : Type} [Fintype Q] {p n : Nat} [Fact p.Prime] (r : Row Q m)
    (a : ZMod p) (C : ZMod p → Prop) (M N : Mask m) (z : Fin m) :
    scan r a C n M N z ↔ Query (n := n) r a C M N z := by
  constructor
  · rintro ⟨v,hv,hc,hs⟩
    obtain ⟨st,l,last,init,edge⟩ := (walkTo_iff ..).mp hv
    have hashes (t) (ht : t ≤ n+1) : (st t).2 = hashSum a (fun j => (l j).2) t := by
      induction t with
      | zero => simpa [hashSum] using init.1
      | succ t ih =>
        rw [hashSum, Finset.sum_range_succ]
        exact (edge t (by omega)).1.trans (by rw [ih (by omega),hashSum])
    refine ⟨fun t => (l t.val).1, fun t => (l t.val).2,
      ⟨fun t => (st t).1,init.2,by simpa [last] using hs,fun t => (edge t.val t.isLt).2.1.1⟩,
      fun t => (edge t.val t.isLt).2.1.2, fun t => (edge t.val t.isLt).2.2, ?_⟩
    rw [← full_hash (n := n) a (fun j => (l j).2), ← hashes _ (le_refl _),last]
    exact hc
  · rintro ⟨u,v,⟨st,init,stop,edges⟩,hm,hn,hc⟩
    let idx := fun t : Nat => (⟨t % (n+1),Nat.mod_lt _ (by omega)⟩ : Fin (n+1))
    let vals := fun t => v (idx t)
    let st' := fun t => (st t, hashSum a vals t)
    let lab := fun t => (u (idx t), vals t)
    have eq (t : Fin (n+1)) : idx t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    have he : hashSum a vals (n+1) = fingerprint a v := by
      rw [full_hash]
      congr 1
      funext t
      simp [vals,eq]
    refine ⟨st' (n+1), (walkTo_iff ..).mpr ⟨st',lab,rfl,⟨by simp [st',hashSum],init⟩,?_⟩,
      by change C (hashSum a vals (n+1)); rwa [he],stop⟩
    intro t ht
    have ix : idx t = ⟨t,ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
    exact ⟨by simp [st',lab,vals,hashSum,Finset.sum_range_succ],
      ⟨by simpa [st',lab,vals,ix] using edges ⟨t,ht⟩,by simpa [lab,ix] using hm ⟨t,ht⟩⟩,
      by simpa [lab,vals,ix] using hn ⟨t,ht⟩⟩

def queryCost (n q p : Nat) := (n+1)*(q*p*(q*p*9*4)) + q*p*2

theorem compileQuery {Q : Type} [Fintype Q] {p n : Nat} [Fact p.Prime] (r : Row Q m)
    (a : ZMod p) (C : ZMod p → Prop) (M N : Mask m)
    (falseWire : (fun _ => false) ∈ S) (starts : ∀ u, wire (r.start u) ∈ S)
    (ends : ∀ u, wire (r.stop u) ∈ S)
    (edges : ∀ t < n+1, ∀ u i j v, wire (r.edge t u i j v) ∈ S)
    (ml : ∀ t < n+1, ∀ i, wire (M t i) ∈ S) (mr : ∀ t < n+1, ∀ i, wire (N t i) ∈ S) :
    Recipe x S (queryCost n (Fintype.card Q) p) (Query (n := n) r a C M N) := by
  suffices h : Recipe x S (queryCost n (Fintype.card Q) p) (scan r a C n M N) by
    intro K U bt st
    exact Recipe.congr h (scan_iff r a C M N) bt st
  intro K U hU sub
  have initial (v : Q×ZMod p) : wire (scanStart r v) ∈ U := by
    by_cases eq : v.2=0
    · convert sub (starts v.1) using 1
      funext z
      simp [wire,scanStart,eq]
    · convert sub falseWire using 1
      funext z
      simp [wire,scanStart,eq]
  have moves (t) (ht : t < n+1) (u : Q×ZMod p) (l : Fin 3×Fin 3) (v : Q×ZMod p) :
      Recipe x U 2 (scanEdge r a M N t u l v) := by
    have er : Recipe x U 0 _ := stored (sub (edges t ht u.1 l.1 l.2 v.1))
    have el : Recipe x U 0 _ := stored (sub (ml t ht l.1))
    have ev : Recipe x U 0 _ := stored (sub (mr t ht l.2))
    have ab : Recipe x U 1 (fun z => r.edge t u.1 l.1 l.2 v.1 z ∧ M t l.1 z) := fun ht su => er.both el ht su
    have abc : Recipe x U 2 _ := fun ht su => ab.both ev ht su
    intro _ _ ht su
    exact abc.test _ (sub falseWire) ht su
  obtain ⟨V,hV,uv,vals⟩ := reachTable (sub falseWire) _ _ 2 (n+1) initial moves hU
  let accept := fun (v : Q×ZMod p) (z : Fin m) => walkTo (scanStart r) (scanEdge r a M N) (n+1) v z ∧
    (C v.2 ∧ r.stop v.1 z)
  have ar (v : Q×ZMod p) : Recipe x V 1 (accept v) := by
    have ev : Recipe x V 0 _ := stored (vals v)
    have endv : Recipe x V 0 _ := stored (uv (sub (ends v.1)))
    intro _ _ ht su
    exact ev.both (fun ht' su' => endv.test (C v.2) (uv (sub falseWire)) ht' su') ht su
  obtain ⟨W,hW,vw,out⟩ := existsRecipe accept (uv (sub falseWire)) 1 ar hV Set.Subset.rfl
  refine ⟨W,hW.relax ?_ Set.Subset.rfl,uv.trans vw,out⟩
  simp [queryCost,Fintype.card_prod,Nat.mul_assoc,Nat.add_assoc]

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank

variable {m inputs n p : Nat} {Q I : Type} [Fintype Q] [Fintype I] [Fact p.Prime]
variable {x : Fin m → Fin inputs → Bool} {S : Set (Col m)}

structure Slot (Q : Type) (m : Nat) where
  r : Row Q m
  on : Fin m → Prop
  mask : Mask m

def live (t : I → Slot Q m) (z : Fin m) : Set (Word n) :=
  {v | ∃ i, (t i).on z ∧ ∃ u, path (t i).r u v z ∧ fits (t i).mask u z}

def ready (S : Set (Col m)) (r : Row Q m) (n : Nat) :=
  (∀ u, wire (r.start u) ∈ S) ∧ (∀ u, wire (r.stop u) ∈ S) ∧
  ∀ t < n+1, ∀ u i j v, wire (r.edge t u i j v) ∈ S

def maskReady (S : Set (Col m)) (M : Mask m) (n : Nat) :=
  ∀ t < n+1, ∀ i, wire (M t i) ∈ S

def slotReady (S : Set (Col m)) (t : Slot Q m) (n : Nat) :=
  ready S t.r n ∧ wire t.on ∈ S ∧ maskReady S t.mask n

def obeys (A : Fin m → Set (Word n)) (a : ZMod p) (C : ZMod p → Prop)
    (N : Mask m) (z : Fin m) := ∃ w ∈ A z, fits N w z ∧ C (fingerprint a w)

theorem slotQuery (t : I → Slot Q m) (a : ZMod p) (C : ZMod p → Prop) (N : Mask m)
    (zero : (fun _ => false) ∈ S) (entries : ∀ i, slotReady S (t i) n) (nr : maskReady S N n) :
    Recipe x S (Fintype.card I * (queryCost n (Fintype.card Q) p + 2))
      (obeys (live (n := n) t) a C N) := by
  let P := fun (i : I) z => (t i).on z ∧ Query (n := n) (t i).r a C (t i).mask N z
  have exacts (z) : (∃ i, P i z) ↔ obeys (live (n := n) t) a C N z := by
    constructor
    · rintro ⟨i,hi,u,v,r,hU,hV,hc⟩
      exact ⟨v,⟨i,hi,u,r,hU⟩,hV,hc⟩
    · rintro ⟨v,⟨i,hi,u,r,hU⟩,hV,hc⟩
      exact ⟨i,hi,u,v,r,hU,hV,hc⟩
  have rs (i : I) : Recipe x S (queryCost n (Fintype.card Q) p + 1) (P i) := by
    obtain ⟨⟨starts,ends,edge⟩,on,mask⟩ := entries i
    have g : Recipe x S 0 _ := stored on
    have qr : Recipe x S (queryCost n (Fintype.card Q) p) _ :=
      compileQuery (t i).r a C (t i).mask N zero starts ends edge mask nr
    intro K U H st
    simpa [P] using g.both qr H st
  have h : Recipe x S (Fintype.card I * (queryCost n (Fintype.card Q) p + 2)) (fun z => ∃ i, P i z) :=
    existsRecipe P zero _ rs
  intro K U H sub
  exact h.congr exacts H sub

def swapRow (r : Row Q m) : Row Q m := {r with edge := fun t u i j v => r.edge t u j i v}

omit [Fintype Q] in
theorem swap_path (r : Row Q m) (u v : Word n) (z : Fin m) :
    path (swapRow r) u v z ↔ path r v u z := Iff.rfl

def free : Mask m := fun _ _ _ => True
def pin (i : Nat) (c : Fin 3) : Mask m := fun j d _ => j = i → d = c

theorem staticReady (n : Nat) (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (f : Nat → Fin 3 → Prop) : maskReady S (fun t a _ => f t a) n := by
  intro t _ a
  by_cases h : f t a
  · convert one using 1; funext z; simp [wire,h]
  · convert zero using 1; funext z; simp [wire,h]

theorem fits_pin (i : Fin (n+1)) (c : Fin 3) (w : Word n) (z : Fin m) :
    fits (pin i.val c) w z ↔ w i = c := by
  constructor
  · intro h
    exact h i rfl
  · intro h t ht
    exact Fin.ext ht ▸ h

theorem fits_free (w : Word n) (z : Fin m) : fits free w z := fun _ => trivial

def coordMask (a : ZMod p) (A : Fin m → Set (Word n)) (r : Row Q m) (b : ZMod p) : Mask m :=
  fun t c z => if ht : t<n+1 then HasLetter (fingerprint a) (A z) b ⟨t,ht⟩ c ∧
    HasLetter (fingerprint a) {u | ∃ v, path r u v z} b ⟨t,ht⟩ c else False

omit [Fintype Q] [Fact p.Prime] in
theorem fits_coordMask (a : ZMod p) (A : Fin m → Set (Word n)) (r : Row Q m)
    (b : ZMod p) (u : Word n) (z : Fin m) :
    fits (coordMask a A r b) u z ↔ Box (fingerprint a) (A z) {v | ∃ w, path r v w z} b u := by
  simp only [fits,coordMask,Fin.is_lt,dite_eq_left,Fin.eta,Box]

theorem oneCoord (a : ZMod p) (slots : I → Slot Q m) (r : Row Q m) (b : ZMod p)
    (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (entries : ∀ i, slotReady S (slots i) n) (row : ready S r n)
    (t : Fin (n+1)) (c : Fin 3) :
    Recipe x S (Fintype.card I*(queryCost n (Fintype.card Q) p + 2) + queryCost n (Fintype.card Q) p + 1)
      (coordMask a (live (n := n) slots) r b t.val c) := by
  let C := fun d : ZMod p => d=b
  let N := pin (m := m) t.val c
  have nr : maskReady S N n := staticReady n zero one _
  have fr : maskReady S free n := staticReady n zero one _
  have aa : Recipe x S _ (obeys (live (n := n) slots) a C N) := slotQuery slots a C N zero entries nr
  have dd : Recipe x S _ (Query (n := n) (swapRow r) a C free N) :=
    compileQuery (swapRow r) a C free N zero row.1 row.2.1 (fun i hi u l h v => row.2.2 i hi u h l v) fr nr
  have pp : Recipe x S _ _ := fun hh sub => aa.both dd hh sub
  have convert' (z) : (obeys (live (n := n) slots) a C N z ∧ Query (n := n) (swapRow r) a C free N z) ↔
      coordMask a (live (n := n) slots) r b t.val c z := by
    simp only [coordMask,Fin.is_lt,dite_eq_left,Fin.eta]
    constructor
    · rintro ⟨⟨v,valid,hv,bv⟩,u,w,rr,_,hw,bw⟩
      exact ⟨⟨v,valid,bv,(fits_pin ..).mp hv⟩,⟨w,⟨u,rr⟩,bw,(fits_pin ..).mp hw⟩⟩
    · rintro ⟨⟨v,valid,bv,hv⟩,w,⟨u,rr⟩,bw,hw⟩
      exact ⟨⟨v,valid,(fits_pin ..).mpr hv,bv⟩,u,w,rr,fits_free u z,(fits_pin ..).mpr hw,bw⟩
  intro K U hh sub
  exact pp.congr convert' hh sub

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank

abbrev Cost (B : Nat) := Fin (B+1)
abbrev SlotIndex (B p : Nat) := Cost B × Cost B × ZMod p

variable {m inputs n p B : Nat} {Q : Type} [Fintype Q] [Fact p.Prime]
variable {x : Fin m → Fin inputs → Bool} {S : Set (Col m)}

def slotCount (B p : Nat) := (B+1)*((B+1)*p)

theorem countSlots (B p) [Fact p.Prime] : Fintype.card (SlotIndex B p) = slotCount B p := by
  simp [SlotIndex,Cost,slotCount]

def coordCost (n q B p : Nat) := slotCount B p*(queryCost n q p+2) + queryCost n q p + 1
def layerCost (n q B p : Nat) :=
  slotCount B p*((n+1)*3)*coordCost n q B p + slotCount B p*(slotCount B p*(queryCost n q p+2))

def growSlots (a : ZMod p) (prev : Cost B → SlotIndex B p → Slot Q m) (r : Cost B → Row Q m)
    (d : Cost B) (b : SlotIndex B p) : Slot Q m :=
  let M := coordMask a (live (n := n) (prev b.1)) (r b.2.1) b.2.2
  ⟨r b.2.1, fun z => b.1.val + b.2.1.val = d.val ∧
    obeys (live (n := n) (prev b.1)) a (fun _ => True) M z, M⟩

theorem layerBank (a : ZMod p) (prev : Cost B → SlotIndex B p → Slot Q m) (r : Cost B → Row Q m)
    (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (pr : ∀ c i, slotReady S (prev c i) n) (rows : ∀ d, ready S (r d) n)
    {K} (bank : Built x K S) :
    ∃ V, Built x (K+layerCost n (Fintype.card Q) B p) V ∧ S ⊆ V ∧
      ∀ d i, slotReady V (growSlots (n := n) a prev r d i) n := by
  let M := fun b : SlotIndex B p => coordMask a (live (n := n) (prev b.1)) (r b.2.1) b.2.2
  let coords := fun b : SlotIndex B p × Fin (n+1) × Fin 3 => wire (M b.1 b.2.1.val b.2.2)
  have cv (v : SlotIndex B p × Fin (n+1) × Fin 3) :
      Recipe x S (coordCost n (Fintype.card Q) B p) (M v.1 v.2.1.val v.2.2) := by
    intro K U hh sub
    simpa only [coordCost,←countSlots] using
      oneCoord a (prev v.1.1) (r v.1.2.1) v.1.2.2 zero one (pr _) (rows _) v.2.1 v.2.2 hh sub
  obtain ⟨U,hU,su,us⟩ := batch Finset.univ coords _ bank (fun h sub i _ => cv i h sub)
  have masks (i : SlotIndex B p) : maskReady U (M i) n :=
    fun t ht c => us (i,⟨t,ht⟩,c) (Finset.mem_univ _)
  have prevU (c i) : slotReady U (prev c i) n := by
    obtain ⟨⟨g,e,t⟩,on,hM⟩ := pr c i
    exact ⟨⟨fun u => su (g u),fun u => su (e u),fun i hi u l rr v => su (t i hi u l rr v)⟩,
      su on,fun i hi l => su (hM i hi l)⟩
  let guard := fun i : SlotIndex B p => obeys (live (n := n) (prev i.1)) a (fun _ => True) (M i)
  have gv (i : SlotIndex B p) : Recipe x U (slotCount B p * (queryCost n (Fintype.card Q) p + 2))
      (guard i) := by
    intro K V hh sub
    simpa only [←countSlots] using slotQuery (prev i.1) a (fun _ => True) (M i) (su zero) (prevU _) (masks i) hh sub
  obtain ⟨V,hV,uv,vs⟩ := batch Finset.univ (fun i => wire (guard i)) _ hU (fun hb st i _ => gv i hb st)
  have sv := su.trans uv
  refine ⟨V,hV.relax ?_ Set.Subset.rfl,sv,?_⟩
  · simp [Fintype.card_prod, layerCost, slotCount, Nat.add_assoc]
  · intro d i
    obtain ⟨g,e,t⟩ := rows i.2.1
    refine ⟨⟨fun u => sv (g u),fun u => sv (e u),fun j hj u l h v => sv (t j hj u l h v)⟩,?_,
      fun j hj c => uv (masks i j hj c)⟩
    by_cases eq : i.1.val+i.2.1.val=d.val
    · convert vs i (Finset.mem_univ _) using 1
      funext z
      simp [growSlots,guard,M,wire,eq]
    · convert sv zero using 1
      funext z
      simp [growSlots,wire,eq]

omit [Fintype Q] [Fact p.Prime] in
theorem growSemantics (a : ZMod p) (prev : Cost B → SlotIndex B p → Slot Q m) (r : Cost B → Row Q m)
    (d : Cost B) (z : Fin m) (v : Word n) :
    v ∈ live (growSlots (n := n) a prev r d) z ↔ ∃ c e : Cost B, c.val+e.val=d.val ∧
      step (fingerprint a) (live (prev c) z) (fun u w => path (r e) u w z) v := by
  constructor
  · rintro ⟨⟨c,e,b⟩,⟨sum,⟨w,hw,bw,_⟩⟩,u,hr,bu⟩
    exact ⟨c,e,sum,b,⟨w,hw,(fits_coordMask ..).mp bw⟩,u,(fits_coordMask ..).mp bu,hr⟩
  · rintro ⟨c,e,sum,b,⟨w,hw,bw⟩,u,bu,hr⟩
    exact ⟨(c,e,b),⟨sum,w,hw,(fits_coordMask ..).mpr bw,trivial⟩,u,hr,(fits_coordMask ..).mpr bu⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical

variable {s n B : Nat}
abbrev Rel (s n B : Nat) := Fin s → Cost B → Word n → Word n → Prop
def interval (s lo hi : Nat) := Finset.univ.filter (fun i : Fin s => lo ≤ i.val ∧ i.val < hi)
def segment (R : Rel s n B) (lo hi : Nat) (w : Nat → Word n) (d : Cost B) : Prop :=
  ∃ ds : Fin s → Cost B, (∀ i : Fin s, lo ≤ i.val → i.val < hi →
    R i (ds i) (w i.val) (w (i.val+1))) ∧
    (∑ i ∈ interval s lo hi, (ds i).val) = d.val

def traces (R : Rel s n B) (lo hi j : Nat) (d : Cost B) : Set (Word n) :=
  {u | ∃ w, w j = u ∧ segment R lo hi w d}

theorem interval_split (s lo mid hi : Nat) (lm : lo ≤ mid) (mh : mid ≤ hi) :
    interval s lo hi = interval s lo mid ∪ interval s mid hi := by
  ext i
  simp only [interval,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega

theorem disjoint_intervals (s lo mid hi : Nat) :
    Disjoint (interval s lo mid) (interval s mid hi) := by
  apply Finset.disjoint_left.mpr
  intro i hl hr
  simp [interval] at hl hr
  omega

theorem splitSegment {R : Rel s n B} {lo mid hi : Nat} (lm : lo ≤ mid) (mh : mid ≤ hi)
    (w : Nat → Word n) (d : Cost B) :
    segment R lo hi w d ↔ ∃ c e : Cost B, c.val+e.val=d.val ∧ segment R lo mid w c ∧ segment R mid hi w e := by
  constructor
  · rintro ⟨ds,paths,tot⟩
    let a := ∑ i ∈ interval s lo mid, (ds i).val
    let b := ∑ i ∈ interval s mid hi, (ds i).val
    rw [interval_split _ _ _ _ lm mh,Finset.sum_union (disjoint_intervals ..)] at tot
    have eq : a+b=d.val := tot
    have bd := d.isLt
    exact ⟨⟨a,by omega⟩,⟨b,by omega⟩,eq,
      ⟨ds,fun i hl hm => paths i hl (lt_of_lt_of_le hm mh),rfl⟩,
      ds,fun i hm hh => paths i (lm.trans hm) hh,rfl⟩
  · rintro ⟨c,e,eq,⟨ds,l,sl⟩,es,r,sr⟩
    let cs := fun i : Fin s => if i.val < mid then ds i else es i
    refine ⟨cs,?_,?_⟩
    · intro i hl hh
      by_cases h : i.val < mid
      · simpa [cs,h] using l i hl h
      · simpa [cs,h] using r i (by omega) hh
    · rw [interval_split _ _ _ _ lm mh,Finset.sum_union (disjoint_intervals ..)]
      have a : ∑ i ∈ interval s lo mid, (cs i).val = c.val := by
        rw [← sl]
        apply Finset.sum_congr rfl
        intro i hi
        have h : i.val < mid := (Finset.mem_filter.mp hi).2.2
        simp [cs,h]
      have b : ∑ i ∈ interval s mid hi, (cs i).val = e.val := by
        rw [← sr]
        apply Finset.sum_congr rfl
        intro i hi
        have h : ¬i.val < mid := not_lt.mpr (Finset.mem_filter.mp hi).2.1
        simp [cs,h]
      omega

theorem segment_congr {R : Rel s n B} {lo hi : Nat} {u v : Nat → Word n}
    (eq : ∀ j, lo ≤ j → j ≤ hi → u j = v j) {d} (h : segment R lo hi u d) : segment R lo hi v d := by
  obtain ⟨ds,paths,total⟩ := h
  exact ⟨ds,fun i hl hh => by rw [← eq _ hl (by omega),← eq _ (by omega) (by omega)]; exact paths i hl hh,total⟩

theorem patch {R : Rel s n B} {lo mid hi : Nat} (lm : lo ≤ mid) (mh : mid ≤ hi)
    {w v : Nat → Word n} (eq : w mid = v mid) {c e d : Cost B} (sum : c.val+e.val=d.val)
    (l : segment R lo mid w c) (r : segment R mid hi v e) :
    ∃ t, segment R lo hi t d ∧ (∀ j ≤ mid, t j = w j) ∧ (∀ j, mid ≤ j → t j = v j) := by
  let t := fun j => if j ≤ mid then w j else v j
  have left (j) (h : j ≤ mid) : t j = w j := by simp [t,h]
  have right (j) (h : mid ≤ j) : t j = v j := by
    by_cases hh : j ≤ mid
    · have := Nat.le_antisymm hh h
      subst j
      simpa [t] using eq
    · simp [t,hh]
  exact ⟨t,(splitSegment lm mh t d).mpr ⟨c,e,sum,segment_congr (fun j _ hj => (left j hj).symm) l,
    segment_congr (fun j hj _ => (right j hj).symm) r⟩,left,right⟩

theorem oneSegment (R : Rel s n B) (i : Fin s) (w : Nat → Word n) (d : Cost B) :
    segment R i.val (i.val+1) w d ↔ R i d (w i.val) (w (i.val+1)) := by
  have eq : interval s i.val (i.val+1) = {i} := by
    ext j
    simp [interval,Fin.ext_iff]
    omega
  constructor
  · rintro ⟨ds,paths,tot⟩
    simp [eq] at tot
    rw [← (Fin.ext tot : ds i = d)]
    exact paths i (by omega) (by omega)
  · intro h
    refine ⟨fun _ => d,?_,by simp [eq]⟩
    intro j lo hi
    have jj : i=j := Fin.ext (by omega)
    exact jj ▸ h

theorem leftTrace_succ (R : Rel s n B) (i : Fin s) (d : Cost B) (v : Word n) :
    v ∈ traces R 0 (i.val+1) (i.val+1) d ↔ ∃ c e : Cost B, c.val+e.val=d.val ∧
      ∃ u ∈ traces R 0 i.val i.val c, R i e u v := by
  constructor
  · rintro ⟨w,hv,path⟩
    obtain ⟨c,e,sum,l,r⟩ := (splitSegment (Nat.zero_le i.val) (Nat.le_succ i.val) w d).mp path
    exact ⟨c,e,sum,w i.val,⟨w,rfl,l⟩,hv ▸ (oneSegment ..).mp r⟩
  · rintro ⟨c,e,sum,u,⟨w,hu,l⟩,r⟩
    let tw := fun j => if j = i.val then u else v
    have one : segment R i.val (i.val+1) tw e := (oneSegment ..).mpr (by simpa [tw] using r)
    obtain ⟨t,h,_,end'⟩ := patch (Nat.zero_le _) (Nat.le_succ _) (w := w) (v := tw)
      (by simpa [tw] using hu) sum l one
    exact ⟨t,(end' _ (by omega)).trans (by simp [tw]),h⟩

theorem rightTrace_pred (R : Rel s n B) (i : Fin s) (d : Cost B) (u : Word n) :
    u ∈ traces R i.val s i.val d ↔ ∃ c e : Cost B, c.val+e.val=d.val ∧
      ∃ v ∈ traces R (i.val+1) s (i.val+1) c, R i e u v := by
  constructor
  · rintro ⟨w,hu,path⟩
    obtain ⟨e,c,sum,l,r⟩ := (splitSegment (Nat.le_succ i.val) i.isLt w d).mp path
    exact ⟨c,e,by omega,w (i.val+1),⟨w,rfl,r⟩,hu ▸ (oneSegment ..).mp l⟩
  · rintro ⟨c,e,sum,v,⟨w,hv,r⟩,l⟩
    let tw := fun j => if j = i.val then u else v
    have one : segment R i.val (i.val+1) tw e := (oneSegment ..).mpr (by simpa [tw] using l)
    obtain ⟨t,h,st,_⟩ := patch (Nat.le_succ _) i.isLt (w := tw) (v := w)
      (by simpa [tw] using hv.symm) (show e.val+c.val=d.val by omega) one r
    exact ⟨t,(st _ (by omega)).trans (by simp [tw]),h⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
variable {s n B : Nat}

theorem emptyTrace (R : Rel s n B) (i : Nat) (d : Cost B) (u : Word n) :
    u ∈ traces R i i i d ↔ d.val=0 := by
  have none : interval s i i = ∅ := by ext t; simp [interval]
  constructor
  · rintro ⟨w,h,ds,_,sum⟩
    simpa [none] using sum.symm
  · intro hd
    exact ⟨fun _ => u,rfl,fun _ => 0,fun _ h h' => by omega,by simp [none,hd]⟩

theorem traceDomain (R : Rel s n B) (i : Fin s) (d : Cost B) :
    traces R i.val (i.val+1) i.val d = {u | ∃ v, R i d u v} := by
  ext u
  constructor
  · rintro ⟨w,hu,seg⟩
    exact ⟨w (i.val+1),hu ▸ (oneSegment ..).mp seg⟩
  · rintro ⟨v,ok⟩
    let w := fun t => if t=i.val then u else v
    exact ⟨w,by simp [w],(oneSegment ..).mpr (by simpa [w] using ok)⟩

theorem traceRange (R : Rel s n B) (i : Fin s) (d : Cost B) :
    traces R i.val (i.val+1) (i.val+1) d = {v | ∃ u, R i d u v} := by
  ext v
  constructor
  · rintro ⟨w,hv,seg⟩
    exact ⟨w i.val,hv ▸ (oneSegment ..).mp seg⟩
  · rintro ⟨u,ok⟩
    let w := fun t => if t=i.val then u else v
    exact ⟨w,by simp [w],(oneSegment ..).mpr (by simpa [w] using ok)⟩

def solved (R : Rel s n B) (ok : Nat → Prop) :=
  ∃ w d, segment R 0 s w d ∧ ok d.val

theorem splitCenter (R : Rel s n B) (j : Fin s) (ok : Nat → Prop) (bound : ∀ t, ok t → t ≤ B) :
    solved R ok ↔ ∃ l e h : Cost B, ok (l.val+e.val+h.val) ∧
      ∃ u ∈ traces R 0 j.val j.val l, ∃ v ∈ traces R (j.val+1) s (j.val+1) h, R j e u v := by
  constructor
  · rintro ⟨w,d,run,hw⟩
    obtain ⟨l,k,sum,pr,rest⟩ := (splitSegment (Nat.zero_le j.val) (Nat.le_of_lt j.isLt) w d).mp run
    obtain ⟨e,h,sum',row,suf⟩ := (splitSegment (Nat.le_succ j.val) j.isLt w k).mp rest
    have total : l.val+e.val+h.val=d.val := by omega
    exact ⟨l,e,h,total ▸ hw,w j.val,⟨w,rfl,pr⟩,w (j.val+1),⟨w,rfl,suf⟩,(oneSegment ..).mp row⟩
  · rintro ⟨l,e,h,pass,u,⟨a,ha,pr⟩,v,⟨b,hb,suf⟩,row⟩
    let d : Cost B := ⟨l.val+e.val+h.val,by have := bound _ pass; omega⟩
    let ce : Cost B := ⟨l.val+e.val,by have := bound _ pass; omega⟩
    have left : v ∈ traces R 0 (j.val+1) (j.val+1) ce :=
      (leftTrace_succ ..).mpr ⟨l,e,rfl,u,⟨a,ha,pr⟩,row⟩
    obtain ⟨w,hw,seg⟩ := left
    obtain ⟨t,st,_,_⟩ := patch (Nat.zero_le _) j.isLt (hw.trans hb.symm)
      (show ce.val+h.val=d.val from rfl) seg suf
    exact ⟨t,d,st,pass⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798

def mon (d q k i j l : Nat) := d^i*q^j*k^l

theorem mon_le {d q k i j l I J L : Nat} (hd : 1 ≤ d) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hi : i ≤ I) (hj : j ≤ J) (hl : l ≤ L) : mon d q k i j l ≤ mon d q k I J L := by
  unfold mon
  gcongr

theorem mon_mul {d q k x y i j l I J L : Nat} (h : x ≤ mon d q k i j l) (g : y ≤ mon d q k I J L) :
    x*y ≤ mon d q k (i+I) (j+J) (l+L) := by
  apply (Nat.mul_le_mul h g).trans
  simp [mon,pow_add,mul_left_comm,mul_assoc]

theorem mon_add {d q k x y i j l I J L : Nat} (hd : 2 ≤ d) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (h : x ≤ mon d q k i j l) (g : y ≤ mon d q k I J L) :
    x+y ≤ mon d q k (max i I + 1) (max j J) (max l L) := by
  let z := mon d q k (max i I) (max j J) (max l L)
  have hx : x ≤ z := h.trans (mon_le (by omega) hq hk (le_max_left ..) (le_max_left ..) (le_max_left ..))
  have hy : y ≤ z := g.trans (mon_le (by omega) hq hk (le_max_right ..) (le_max_right ..) (le_max_right ..))
  calc
    x+y ≤ z*2 := by omega
    _ ≤ z*d := Nat.mul_le_mul_left z hd
    _ = _ := by simp [z,mon,pow_succ,mul_comm,mul_assoc]

def centerCost (n q B p : Nat) := (B+1)^3 * p^2 * (queryCost n q p + 6)
def projectCost (s n q B p : Nat) := s*p*((s+2)*layerCost n q B p + centerCost n q B p + 3)

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank

abbrev CenterIndex (B p : Nat) := Cost B × Cost B × Cost B × ZMod p × ZMod p
variable {n m B p inputs : Nat} {Q : Type} [Fintype Q] [Fact p.Prime]
variable {x : Fin m → Fin inputs → Bool} {S : Set (Col m)}

def capCost (B t : Nat) : Cost B := ⟨min B t, by omega⟩

def leftSlot (a : ZMod p) (L : Cost B → SlotIndex B p → Slot Q m) (r : Cost B → Row Q m)
    (v : CenterIndex B p) :=
  growSlots (n := n) a L r (capCost B (v.1.val+v.2.1.val)) (v.1,v.2.1,v.2.2.2.1)

def rightSlot (a : ZMod p) (R : Cost B → SlotIndex B p → Slot Q m) (r : Cost B → Row Q m)
    (v : CenterIndex B p) :=
  growSlots (n := n) a R (fun e => swapRow (r e)) (capCost B (v.2.2.1.val+v.2.1.val))
    (v.2.2.1,v.2.1,v.2.2.2.2)

def centerTerm (a : ZMod p) (L R : Cost B → SlotIndex B p → Slot Q m)
    (r : Cost B → Row Q m) (accept : Nat → Fin m → Prop) (v : CenterIndex B p) (z : Fin m) :=
  let l := leftSlot (n := n) a L r v
  let h := rightSlot (n := n) a R r v
  ((l.on z ∧ h.on z) ∧ Query (n := n) (r v.2.1) a (fun _ => True) l.mask h.mask z) ∧
    accept (v.1.val + v.2.1.val + v.2.2.1.val) z

def central (a : ZMod p) (L R : Cost B → SlotIndex B p → Slot Q m)
    (r : Cost B → Row Q m) (accept : Nat → Fin m → Prop) (z : Fin m) :=
  ∃ v, centerTerm (n := n) a L R r accept v z

theorem centralRecipe (a : ZMod p) (L R : Cost B → SlotIndex B p → Slot Q m)
    (r : Cost B → Row Q m) (accept : Nat → Fin m → Prop)
    (ls : ∀ v, slotReady S (leftSlot (n := n) a L r v) n)
    (rs : ∀ v, slotReady S (rightSlot (n := n) a R r v) n)
    (zero : (fun _ => false) ∈ S) (ends : ∀ t, wire (accept t) ∈ S) :
    Recipe x S ((B+1)^3*p^2*(queryCost n (Fintype.card Q) p+6))
      (central (n := n) a L R r accept) := by
  have term (v : CenterIndex B p) : Recipe x S (queryCost n (Fintype.card Q) p+3)
      (centerTerm (n := n) a L R r accept v) := by
    let l := leftSlot (n := n) a L r v
    let h := rightSlot (n := n) a R r v
    have lOn : Recipe x S 0 _ := stored (ls v).2.1
    have rOn : Recipe x S 0 _ := stored (rs v).2.1
    have both : Recipe x S 1 _ := fun hh sub => lOn.both rOn hh sub
    have row : ready S (r v.2.1) n := (ls v).1
    have qr : Recipe x S (queryCost n (Fintype.card Q) p) _ :=
      compileQuery (r v.2.1) a (fun _ => True) l.mask h.mask zero row.1 row.2.1 row.2.2 (ls v).2.2 (rs v).2.2
    have rq : Recipe x S (1+queryCost n (Fintype.card Q) p+1) _ := fun hh sub => both.both qr hh sub
    have en : Recipe x S 0 _ := stored (ends (v.1.val+v.2.1.val+v.2.2.1.val))
    intro K U hh sub
    convert rq.both en hh sub using 1 <;> first | omega | rfl
  have h : Recipe x S (Fintype.card (CenterIndex B p) * (queryCost n (Fintype.card Q) p+3+1)) _ :=
    existsRecipe _ zero _ term
  intro K U hh sub
  apply Recipe.allow h _ hh sub
  have c : Fintype.card (CenterIndex B p) = (B+1)^3*p^2 := by
    simp [CenterIndex,Cost,pow_succ,Nat.mul_assoc]
  rw [c]
  exact Nat.mul_le_mul_left _ (by omega)

omit [Fintype Q] [Fact p.Prime] in
theorem centralSemantics (a : ZMod p) (L R : Cost B → SlotIndex B p → Slot Q m)
    (r : Cost B → Row Q m) (accept : Nat → Fin m → Prop) (z : Fin m)
    (bound : ∀ t, accept t z → t ≤ B) :
    central (n := n) a L R r accept z ↔ ∃ l e h : Cost B, accept (l.val+e.val+h.val) z ∧
      center (fingerprint a) (live (n := n) (L l) z) (live (n := n) (R h) z) (fun u v => path (r e) u v z) := by
  constructor
  · rintro ⟨⟨l,e,h,b,c⟩,⟨⟨⟨_,u,hu,bu,_⟩,⟨_,v,hv,bv,_⟩⟩,w,t,hr,bw,bt,_⟩,ok⟩
    refine ⟨l,e,h,ok,b,c,⟨u,hu,(fits_coordMask ..).mp bu⟩,⟨v,hv,?_⟩,
      w,t,(fits_coordMask ..).mp bw,?_,hr⟩
    · exact (fits_coordMask ..).mp bv
    · exact (fits_coordMask ..).mp bt
  · rintro ⟨l,e,h,ok,b,c,⟨u,hu,bu⟩,⟨v,hv,bv⟩,w,t,bw,bt,hr⟩
    have cap := bound _ ok
    exact ⟨(l,e,h,b,c),⟨⟨⟨by change l.val+e.val=min B (l.val+e.val); omega,u,hu,(fits_coordMask ..).mpr bu,trivial⟩,
      ⟨by change h.val+e.val=min B (h.val+e.val); omega,v,hv,(fits_coordMask ..).mpr bv,trivial⟩⟩,
      w,t,hr,(fits_coordMask ..).mpr bw,(fits_coordMask ..).mpr bt,trivial⟩,ok⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
open Bank
variable {m inputs n B p : Nat} {Q : Type} [Fintype Q] [Nonempty Q] [Fact p.Prime]
variable {x : Fin m → Fin inputs → Bool} {S : Set (Col m)}

def fullRow (Q : Type) (m : Nat) : Row Q m :=
  ⟨fun _ _ => True,fun _ _ => True,fun _ _ _ _ _ _ => True⟩

def origin (c : Cost B) (_ : SlotIndex B p) : Slot Q m :=
  ⟨fullRow Q m,fun _ => c.val=0,free⟩

theorem staticWire {f : Prop} (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S) :
    wire (fun _ => f) ∈ S := by
  by_cases h : f
  · convert one using 1; funext z; simp [wire,h]
  · convert zero using 1; funext z; simp [wire,h]

omit [Fintype Q] [Nonempty Q] [Fact p.Prime] in
theorem originReady (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S) (c : Cost B) (i : SlotIndex B p) :
    slotReady S (origin (Q := Q) c i) n :=
  ⟨⟨fun _ => staticWire zero one,fun _ => staticWire zero one,fun _ _ _ _ _ _ => staticWire zero one⟩,
    staticWire zero one,fun _ _ _ => staticWire zero one⟩

omit [Fintype Q] [Fact p.Prime] in
theorem originLang (c : Cost B) (z : Fin m) (w : Word n) :
    w ∈ live (origin (Q := Q) (p := p) c) z ↔ c.val=0 := by
  constructor
  · rintro ⟨_,h,_⟩
    exact h
  · intro h
    exact ⟨(0,0,0),h,w,⟨fun _ => Classical.choice inferInstance,trivial,trivial,fun _ => trivial⟩,fits_free w z⟩

def rolled (a : ZMod p) (rows : Nat → Cost B → Row Q m) :
    Nat → Cost B → SlotIndex B p → Slot Q m
  | 0 => origin
  | t+1 => growSlots (n := n) a (rolled a rows t) (rows t)

omit [Fintype Q] [Nonempty Q] in
theorem ready_mono {U : Set (Col m)} {r : Row Q m} (h : ready S r n) (sub : S ⊆ U) : ready U r n :=
  ⟨fun _ => sub (h.1 _),fun _ => sub (h.2.1 _),fun _ hi _ _ _ _ => sub (h.2.2 _ hi _ _ _ _)⟩

omit [Fintype Q] [Nonempty Q] in
theorem slot_mono {U : Set (Col m)} {r : Slot Q m} (h : slotReady S r n) (sub : S ⊆ U) :
    slotReady U r n := ⟨ready_mono h.1 sub,sub h.2.1,fun _ hi _ => sub (h.2.2 _ hi _)⟩

omit [Nonempty Q] in
theorem rolledBank (a : ZMod p) (rows : Nat → Cost B → Row Q m) (t : Nat)
    (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (readyRows : ∀ i c, ready S (rows i c) n) {K} (bank : Built x K S) :
    ∃ V, Built x (K+t*layerCost n (Fintype.card Q) B p) V ∧ S ⊆ V ∧
      ∀ d i, slotReady V (rolled (n := n) a rows t d i) n := by
  induction t with
  | zero => exact ⟨S,by simpa using bank,Set.Subset.rfl,originReady zero one⟩
  | succ t ih =>
    obtain ⟨U,bu,su,pr⟩ := ih
    obtain ⟨V,bv,uv,ps⟩ := layerBank a _ _ (su zero) (su one) pr (fun e => ready_mono (readyRows t e) su) bu
    exact ⟨V,by simpa [Nat.succ_mul,Nat.add_assoc] using bv,su.trans uv,ps⟩

def reverseRows (s : Nat) (r : Nat → Cost B → Row Q m) (j : Nat) (d : Cost B) :=
  swapRow (r (s-1-j) d)

def pivotTest {s : Nat} (a : ZMod p) (j : Fin s) (r : Nat → Cost B → Row Q m) (accept : Nat → Fin m → Prop) :=
  central (n := n) a (rolled (n := n) a r j.val) (rolled (n := n) a (reverseRows s r) (s-1-j.val)) (r j.val) accept

omit [Nonempty Q] in
theorem pivotRecipe {s : Nat} (a : ZMod p) (j : Fin s) (r : Nat → Cost B → Row Q m) (accept : Nat → Fin m → Prop)
    (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (readyRows : ∀ t d, ready S (r t d) n) (ends : ∀ t, wire (accept t) ∈ S) :
    Recipe x S ((s+2)*layerCost n (Fintype.card Q) B p + centerCost n (Fintype.card Q) B p)
      (pivotTest (n := n) a j r accept) := by
  intro K U hh sub
  let back := reverseRows s r
  have forward (t d) := ready_mono (readyRows t d) sub
  have backwards (t d) : ready U (back t d) n := by
    have f := forward (s-1-t) d
    exact ⟨f.1,f.2.1,fun i hi u l h v => f.2.2 i hi u h l v⟩
  obtain ⟨V,hV,uv,lv⟩ := rolledBank a r j.val (sub zero) (sub one) forward hh
  obtain ⟨W,hW,vw,rw'⟩ := rolledBank a back (s-1-j.val) (uv (sub zero)) (uv (sub one))
    (fun t d => ready_mono (backwards t d) uv) hV
  have sw := (sub.trans uv).trans vw
  obtain ⟨Y,hY,wy,ly⟩ := layerBank a _ (r j.val) (sw zero) (sw one)
    (fun d i => slot_mono (lv d i) vw) (fun d => ready_mono (readyRows _ d) sw) hW
  have sy := sw.trans wy
  have rc (d) : ready Y (swapRow (r j.val d)) n := by
    have f := ready_mono (readyRows j.val d) sy
    exact ⟨f.1,f.2.1,fun i hi u l h v => f.2.2 i hi u h l v⟩
  obtain ⟨Z,hZ,yz,rz⟩ := layerBank a _ _ (sy zero) (sy one) (fun d i => slot_mono (rw' d i) wy) rc hY
  have sz := sy.trans yz
  obtain ⟨T,hT,zt,out⟩ := centralRecipe a _ _ (r j.val) accept
    (fun v => slot_mono (ly _ _) yz) (fun v => rz _ _) (sz zero) (fun t => sz (ends t)) hZ Set.Subset.rfl
  refine ⟨T,hT.relax ?_ Set.Subset.rfl,(((uv.trans vw).trans wy).trans yz).trans zt,out⟩
  have count : j.val+(s-1-j.val)+1+1 ≤ s+2 := by have := j.isLt; omega
  have bound := Nat.mul_le_mul_right (layerCost n (Fintype.card Q) B p) count
  dsimp [centerCost]
  simp only [Nat.add_mul,Nat.one_mul] at bound ⊢
  omega

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
variable {m n B p : Nat} {Q : Type} [Nonempty Q]

def Sync {H : Type} (hash : Word n → H) (A D : Set (Word n)) :=
  ∀ b u v, u ∈ A → Box hash A D b u → Box hash A D b v → v ∈ A

theorem sync_sep {H : Type} {hash : Word n → H} {A D : Set (Word n)}
    (sep : Separated hash A ∨ Separated hash D) : Sync hash A D :=
  fun _ _ _ mem hu hv => box_eq sep hu hv ▸ mem

theorem step_sync {H : Type} {hash : Word n → H} {A : Set (Word n)} {R : Word n → Word n → Prop}
    (glue : Sync hash A {u | ∃ v, R u v}) {v} (h : step hash A R v) : ∃ u ∈ A, R u v := by
  obtain ⟨b,⟨a,ha,ba⟩,u,bu,hr⟩ := h
  exact ⟨u,glue b a u ha ba bu,hr⟩

theorem center_sync {H : Type} {hash : Word n → H} {A Z : Set (Word n)} {R : Word n → Word n → Prop}
    (left : Sync hash A {u | ∃ v, R u v}) (right : Sync hash Z {v | ∃ u, R u v})
    (h : center hash A Z R) : ∃ u ∈ A, ∃ v ∈ Z, R u v := by
  obtain ⟨b,c,⟨a,ha,ba⟩,⟨z,hz,bz⟩,u,v,bu,bv,hr⟩ := h
  exact ⟨u,left _ _ _ ha ba bu,v,right _ _ _ hz bz bv,hr⟩

def follows (n B : Nat) (A : Nat → Cost B → Set (Word n)) (T : Nat)
    (R : Nat → Cost B → Word n → Word n → Prop) :=
  (∀ c u, u ∈ A 0 c ↔ c.val=0) ∧
  ∀ t < T, ∀ d v, v ∈ A (t+1) d ↔
    ∃ c e : Cost B, c.val+e.val=d.val ∧ ∃ u ∈ A t c, R t e u v

theorem foldComplete (a : ZMod p) (r : Nat → Cost B → Row Q m) (z : Fin m) (T : Nat)
    (A : Nat → Cost B → Set (Word n)) (sim : follows n B A T (fun t e u v => path (r t e) u v z)) :
    ∀ t ≤ T, ∀ d, A t d ⊆ live (rolled (n := n) a r t d) z := by
  intro t
  induction t with
  | zero => exact fun _ d u hu => (originLang ..).mpr ((sim.1 d u).mp hu)
  | succ t ih =>
    intro ht d v hv
    obtain ⟨c,e,sum,u,hu,move⟩ := (sim.2 t (by omega) d v).mp hv
    exact (growSemantics ..).mpr ⟨c,e,sum,step_complete _ (ih (by omega) c hu) move⟩

theorem foldExact (a : ZMod p) (r : Nat → Cost B → Row Q m) (z : Fin m) (T : Nat)
    (A : Nat → Cost B → Set (Word n)) (sim : follows n B A T (fun t e u v => path (r t e) u v z))
    (guard : ∀ t < T, ∀ c e : Cost B, c.val+e.val ≤ B →
      Sync (fingerprint a) (A t c) {u | ∃ v, path (r t e) u v z}) :
    ∀ t ≤ T, ∀ d, live (rolled (n := n) a r t d) z = A t d := by
  intro t
  induction t with
  | zero => exact fun _ d => Set.ext (fun u => (originLang ..).trans (sim.1 d u).symm)
  | succ t ih =>
    intro ht d
    apply Set.Subset.antisymm _ (foldComplete a r z T A sim _ ht d)
    intro v hv
    obtain ⟨c,e,sum,step'⟩ := (growSemantics ..).mp hv
    rw [ih (by omega) c] at step'
    have small : c.val+e.val ≤ B := by have := d.isLt; omega
    exact (sim.2 _ (by omega) _ _).mpr ⟨c,e,sum,step_sync (guard t (by omega) c e small) step'⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open scoped Classical
variable {s n B k : Nat}

noncomputable def traceFin (R : Rel s n B) (lo hi j : Nat) (c : Cost B) : Finset (Word n) :=
  Finset.univ.filter (fun w => w ∈ traces R lo hi j c)

theorem traceFin_coe (R : Rel s n B) (lo hi j : Nat) (c : Cost B) :
    (↑(traceFin R lo hi j c) : Set (Word n)) = traces R lo hi j c := by
  ext w
  simp [traceFin]

def sparse (R : Rel s n B) (pivot : Fin s) (k : Nat) := ∀ j < s, 0 < j → ∀ c d : Cost B, c.val+d.val ≤ B →
  (if j ≤ pivot.val then min (traceFin R 0 j j c).card (traceFin R j (j+1) j d).card
   else min (traceFin R j s j c).card (traceFin R (j-1) j j d).card) ≤ k

def separates {H : Type} (hash : Word n → H) (R : Rel s n B) (pivot : Fin s) :=
  ∀ j < s, 0 < j → ∀ c d : Cost B, c.val+d.val ≤ B →
  if j ≤ pivot.val then Separated hash (traces R 0 j j c) ∨ Separated hash (traces R j (j+1) j d)
  else Separated hash (traces R j s j c) ∨ Separated hash (traces R (j-1) j j d)

theorem separatorForPivot {p : Nat} [Fact p.Prime] (R : Rel s n B) (pivot : Fin s)
    (size : 3+s*(B+1)^2*(k+1)^2*(n+1)<p) (promise : sparse R pivot k) :
    ∃ a : ZMod p, separates (fingerprint a) R pivot := by
  classical
  let I := Fin s × Cost B × Cost B
  let A := fun i : I => if i.1.val ≤ pivot.val then traceFin R 0 i.1.val i.1.val i.2.1
    else traceFin R i.1.val s i.1.val i.2.1
  let D := fun i : I => if i.1.val ≤ pivot.val then traceFin R i.1.val (i.1.val+1) i.1.val i.2.2
    else traceFin R (i.1.val-1) i.1.val i.1.val i.2.2
  let chosen := fun i : I => if 0 < i.1.val ∧ i.2.1.val+i.2.2.val ≤ B then
    if (A i).card ≤ k then A i else D i else ∅
  have small (i : I) : (chosen i).card ≤ k := by
    dsimp only [chosen]
    split_ifs with eligible left
    · exact left
    · obtain ⟨pos,sum⟩ := eligible
      have bound := promise i.1.val i.1.isLt pos i.2.1 i.2.2 sum
      have mn : min (A i).card (D i).card ≤ k := by
        by_cases dir : i.1.val ≤ pivot.val
        · simpa only [A,D,ite_eq_left dir] using bound
        · simpa only [A,D,ite_eq_right dir] using bound
      omega
    · simp
  have card : Fintype.card I * k^2 * n < p := by
    calc
      _ = s*(B+1)^2*k^2*n := by simp [I,Cost,pow_two,Nat.mul_assoc]
      _ ≤ s*(B+1)^2*(k+1)^2*(n+1) := by gcongr <;> omega
      _ < _ := by omega
  obtain ⟨a,inj⟩ := commonFingerprint (by omega) card chosen small
  refine ⟨a,?_⟩
  intro j hj hp c d sum
  let i : I := (⟨j,hj⟩,c,d)
  have use := inj i
  have hch : chosen i = (if (A i).card ≤ k then A i else D i) := ite_eq_left ⟨hp,sum⟩
  rw [hch] at use
  by_cases dir : j ≤ pivot.val
  · rw [ite_eq_left dir]
    by_cases pick : (A i).card ≤ k
    · left
      rwa [ite_eq_left pick,show A i = traceFin R 0 j j c from ite_eq_left dir,traceFin_coe] at use
    · right
      rwa [ite_eq_right pick,show D i = traceFin R j (j+1) j d from ite_eq_left dir,traceFin_coe] at use
  · rw [ite_eq_right dir]
    by_cases pick : (A i).card ≤ k
    · left
      rwa [ite_eq_left pick,show A i = traceFin R j s j c from ite_eq_right dir,traceFin_coe] at use
    · right
      rwa [ite_eq_right pick,show D i = traceFin R (j-1) j j d from ite_eq_right dir,traceFin_coe] at use

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798

variable {s m n B p : Nat} {Q : Type} [Nonempty Q]

def actual (r : Nat → Cost B → Row Q m) (z : Fin m) : Rel s n B := fun i e u v => path (r i.val e) u v z
def leftLang (R : Rel s n B) (t : Nat) (d : Cost B) := traces R 0 t t d
def rightLang (R : Rel s n B) (t : Nat) (d : Cost B) := traces R (s-t) s (s-t) d

omit [Nonempty Q] in
theorem followsLeft (r : Nat → Cost B → Row Q m) (z : Fin m) (j : Fin s) :
    follows n B (leftLang (actual (s := s) (n := n) r z)) j.val (fun t e u v => path (r t e) u v z) := by
  refine ⟨fun c u => emptyTrace ..,?_⟩
  intro t ht d v
  exact leftTrace_succ (actual (s := s) (n := n) r z) ⟨t,by have := j.isLt; omega⟩ d v

omit [Nonempty Q] in
theorem followsRight (r : Nat → Cost B → Row Q m) (z : Fin m) (j : Fin s) :
    follows n B (rightLang (actual (s := s) (n := n) r z)) (s-1-j.val) (fun t e u v => path (reverseRows s r t e) u v z) := by
  constructor
  · intro c u
    simpa [rightLang] using emptyTrace (actual (s := s) (n := n) r z) s c u
  · intro t ht d v
    let i : Fin s := ⟨s-1-t,by omega⟩
    have lo : s-(t+1)=i.val := by dsimp [i]; omega
    have hi : s-t=i.val+1 := by dsimp [i]; omega
    simpa only [rightLang,lo,hi,reverseRows,swap_path,actual] using rightTrace_pred (actual (s := s) (n := n) r z) i d v

omit [Nonempty Q] in
theorem leftGlue (a : ZMod p) (r : Nat → Cost B → Row Q m) (z : Fin m) (j : Fin s)
    (good : separates (fingerprint (n := n) a) (actual (s := s) (n := n) r z) j)
    (t : Nat) (ht : t ≤ j.val) (c e : Cost B) (sum : c.val+e.val ≤ B) :
    Sync (fingerprint a) (leftLang (actual (s := s) (n := n) r z) t c) {u | ∃ v, path (r t e) u v z} := by
  by_cases h0 : t=0
  · subst t
    intro _ u v hu _ _
    exact (emptyTrace ..).mpr ((emptyTrace ..).mp hu)
  · let i : Fin s := ⟨t,ht.trans_lt j.isLt⟩
    have g := good t i.isLt (by omega) c e sum
    rw [ite_eq_left ht] at g
    apply sync_sep
    rcases g with l | h
    · exact Or.inl l
    · right
      rwa [show {u | ∃ v, path (r t e) u v z} = traces (actual (s := s) (n := n) r z) t (t+1) t e from
        (traceDomain (actual (s := s) (n := n) r z) i e).symm]

omit [Nonempty Q] in
theorem rightGlue (a : ZMod p) (r : Nat → Cost B → Row Q m) (z : Fin m) (j : Fin s)
    (good : separates (fingerprint (n := n) a) (actual (s := s) (n := n) r z) j)
    (t : Nat) (ht : t ≤ s-1-j.val) (c e : Cost B) (sum : c.val+e.val ≤ B) :
    Sync (fingerprint a) (rightLang (actual (s := s) (n := n) r z) t c) {u | ∃ v, path (reverseRows s r t e) u v z} := by
  by_cases h0 : t=0
  · subst t
    intro _ u v hu _ _
    simp only [rightLang,Nat.sub_zero] at hu ⊢
    exact (emptyTrace ..).mpr ((emptyTrace ..).mp hu)
  · let i : Fin s := ⟨s-1-t, by omega⟩
    have eq : s-t = i.val+1 := by dsimp [i]; have := j.isLt; omega
    have g := good (s-t) (by have := j.isLt; omega) (by omega) c e sum
    rw [ite_eq_right (show ¬s-t ≤ j.val by have := j.isLt; omega)] at g
    apply sync_sep
    rcases g with h | h
    · exact Or.inl h
    · right
      rw [eq,Nat.add_sub_cancel] at h
      rw [traceRange (actual (s := s) (n := n) r z) i e] at h
      exact h

theorem pivotComplete (r : Nat → Cost B → Row Q m) (accept : Nat → Fin m → Prop) (z : Fin m)
    (bound : ∀ t, accept t z → t ≤ B) (ok : solved (actual (s := s) (n := n) r z) (fun t => accept t z))
    (a : ZMod p) (j : Fin s) : pivotTest (n := n) a j r accept z := by
  obtain ⟨l,e,h,en,u,hu,v,hv,row⟩ := (splitCenter (actual (s := s) (n := n) r z) j _ bound).mp ok
  have left := foldComplete a r z _ _ (followsLeft (n := n) r z j) j.val le_rfl l hu
  have hi : s-(s-1-j.val)=j.val+1 := by have := j.isLt; omega
  have hv' : v ∈ rightLang (actual (s := s) (n := n) r z) (s-1-j.val) h := by simpa [rightLang,hi] using hv
  have right := foldComplete a _ z _ _ (followsRight (n := n) r z j) _ le_rfl h hv'
  exact (centralSemantics a _ _ _ _ z bound).mpr ⟨l,e,h,en,center_complete _ left right row⟩

theorem pivotSound (r : Nat → Cost B → Row Q m) (accept : Nat → Fin m → Prop) (z : Fin m)
    (bound : ∀ t, accept t z → t ≤ B) (a : ZMod p) (j : Fin s)
    (good : separates (fingerprint (n := n) a) (actual (s := s) (n := n) r z) j) (ok : pivotTest (n := n) a j r accept z) :
    solved (actual (s := s) (n := n) r z) (fun t => accept t z) := by
  have lft := foldExact a r z _ _ (followsLeft (n := n) r z j)
    (fun t ht => leftGlue a r z j good t ht.le)
  have rgt := foldExact a _ z _ _ (followsRight (n := n) r z j)
    (fun t ht => rightGlue a r z j good t ht.le)
  obtain ⟨l,e,h,en,join⟩ := (centralSemantics a _ _ _ _ z bound).mp ok
  rw [lft _ le_rfl l,rgt _ le_rfl h] at join
  have bd := bound _ en
  have hi : s-(s-1-j.val)=j.val+1 := by have := j.isLt; omega
  have atJ : s-1-(s-1-j.val)=j.val := by have := j.isLt; omega
  have right := rightGlue a r z j good (s-1-j.val) le_rfl h e (by omega)
  simp only [reverseRows,atJ,swap_path] at right
  obtain ⟨u,hu,v,hv,row⟩ := center_sync (leftGlue a r z j good j.val le_rfl l e (by omega)) right join
  exact (splitCenter (actual (s := s) (n := n) r z) j _ bound).mpr ⟨l,e,h,en,u,hu,v,by simpa [rightLang,hi] using hv,row⟩

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798

theorem price {s n q B k p : Nat} (psize : p ≤ 2*(3+s*(B+1)^2*(k+1)^2*(n+1))) :
    projectCost s n (q+1) B p ≤ (64*(s+n+B+4))^40*(q+1)^4*(k+1)^20 := by
  let D := 64*(s+n+B+4)
  let Q := q+1
  let K := k+1
  let W := mon D Q K
  have hd : 2 ≤ D := by dsimp [D]; omega
  have hQ : 1 ≤ Q := Nat.succ_pos _
  have hK : 1 ≤ K := Nat.succ_pos _
  have small (t : Nat) (h : t ≤ D) : t ≤ W 1 0 0 := by simpa [W,mon] using h
  have constant (t : Nat) (h : t ≤ 64) : t ≤ W 1 0 0 := small t (by dsimp [D]; omega)
  have unit : 1 ≤ W 0 0 0 := by simp [W,mon]
  have vq : Q ≤ W 0 1 0 := by simp [W,mon]
  have vs : s ≤ W 1 0 0 := small _ (by dsimp [D]; omega)
  have vss : s+2 ≤ W 1 0 0 := small _ (by dsimp [D]; omega)
  have vb : B+1 ≤ W 1 0 0 := small _ (by dsimp [D]; omega)
  have vn : n+1 ≤ W 1 0 0 := small _ (by dsimp [D]; omega)
  have vp : p ≤ W 4 0 2 := by
    let L := s+n+B+4
    have bound : 3+s*(B+1)^2*(k+1)^2*(n+1) ≤ 3+L*L^2*(k+1)^2*L := by
      dsimp [L]
      gcongr <;> omega
    apply psize.trans ((Nat.mul_le_mul_left 2 bound).trans ?_)
    change 2*(3+L*L^2*(k+1)^2*L) ≤ (64*L)^4*Q^0*K^2
    have hL : 1 ≤ L^4 := Nat.one_le_pow _ _ (by dsimp [L]; omega)
    have hK' : 1 ≤ (k+1)^2 := Nat.one_le_pow _ _ (by omega)
    have hz : 1 ≤ L^4*(k+1)^2 := Nat.mul_le_mul hL hK'
    calc
      _ = 6 + 2*(L^4*(k+1)^2) := by ring
      _ ≤ 8*(L^4*(k+1)^2) := by omega
      _ ≤ 64^4*(L^4*(k+1)^2) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp [K]; ring
  have c2 := constant 2 (by decide)
  have c3 := constant 3 (by decide)
  have c4 := constant 4 (by decide)
  have c6 := constant 6 (by decide)
  have c9 := constant 9 (by decide)
  let product (i j l I J L : Nat) {a b : Nat} (h : a ≤ W i j l) (g : b ≤ W I J L) :=
    @mon_mul D Q K a b i j l I J L h g
  let totalOf (i j l I J L : Nat) {a b : Nat} (h : a ≤ W i j l) (g : b ≤ W I J L) :=
    @mon_add D Q K a b i j l I J L hd hQ hK h g
  have costBuckets := product 1 0 0 4 0 2 vb vp
  have vc : slotCount B p ≤ W 6 0 2 := product 1 0 0 5 0 2 vb costBuckets
  have augmentedStates := product 0 1 0 4 0 2 vq vp
  have letterTransitions := product 4 1 2 1 0 0 augmentedStates c9
  have moveGates := product 5 1 2 1 0 0 letterTransitions c4
  have stateLayer := product 4 1 2 6 1 2 augmentedStates moveGates
  have stateScan := product 1 0 0 10 2 4 vn stateLayer
  have terminalGates := product 4 1 2 1 0 0 augmentedStates c2
  have row : queryCost n Q p ≤ W 12 2 4 := totalOf 11 2 4 5 1 2 stateScan terminalGates
  have guardedQuery := totalOf 12 2 4 1 0 0 row c2
  have guard : slotCount B p*(queryCost n Q p+2) ≤ W 19 2 6 := product 6 0 2 13 2 4 vc guardedQuery
  have bothMarginals := totalOf 19 2 6 12 2 4 guard row
  have coord : coordCost n Q B p ≤ W 21 2 6 := totalOf 20 2 6 0 0 0 bothMarginals unit
  have letterPositions := product 1 0 0 1 0 0 vn c3
  have coordinates := product 6 0 2 2 0 0 vc letterPositions
  have allCoordinates := product 8 0 2 21 2 6 coordinates coord
  have allGuards := product 6 0 2 19 2 6 vc guard
  have layer : layerCost n Q B p ≤ W 30 2 8 := totalOf 29 2 8 25 2 8 allCoordinates allGuards
  have costPairs := product 1 0 0 1 0 0 vb vb
  have costTriples := product 2 0 0 1 0 0 costPairs vb
  have bucketPairs := product 4 0 2 4 0 2 vp vp
  have centerChoices := product 3 0 0 8 0 4 costTriples bucketPairs
  have centerQuery := totalOf 12 2 4 1 0 0 row c6
  have centerBound := product 11 0 4 13 2 4 centerChoices centerQuery
  have cent : centerCost n Q B p ≤ W 24 2 8 := by
    simpa only [centerCost, pow_succ, pow_zero, one_mul] using centerBound
  have guessCount := product 1 0 0 4 0 2 vs vp
  have layerPass := product 1 0 0 30 2 8 vss layer
  have pivotWork := totalOf 31 2 8 24 2 8 layerPass cent
  have foldedPivot := totalOf 32 2 8 1 0 0 pivotWork c3
  have total : projectCost s n Q B p ≤ W 38 2 10 := product 5 0 2 33 2 8 guessCount foldedPivot
  exact total.trans (mon_le (d := D) (i := 38) (I := 40) (j := 2) (J := 4) (l := 10) (L := 20) (by omega) hQ hK (by decide) (by decide) (by decide))

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798
open Bank PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open scoped Classical

theorem synthesise (s n q B k m inputs : Nat) (x : Fin m → Fin inputs → Bool) (S : Set (Col m))
    (r : Nat → Cost B → Row (Fin (q+1)) m) (accept : Nat → Fin m → Prop)
    (bank : Built x 0 S) (zero : (fun _ => false) ∈ S) (one : (fun _ => true) ∈ S)
    (rows : ∀ t d, ready S (r t d) n) (ends : ∀ t, wire (accept t) ∈ S)
    (bounded : ∀ t z, accept t z → t ≤ B) :
    ∃ G : Circuit, Monotone2 G ∧ ReadsBack inputs G ∧
      G.size ≤ (64*(s+n+B+4))^40*(q+1)^4*(k+1)^20 ∧ G.output < inputs+G.size ∧
      ∀ z : Fin m, (∃ j : Fin s, sparse (actual (n := n) r z) j k) →
        ((G.wires (raw x z)).getD G.output false = true ↔ solved (actual (s := s) (n := n) r z) (fun t => accept t z)) := by
  classical
  obtain ⟨p,prime,big,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (3+s*(B+1)^2*(k+1)^2*(n+1)) (by omega)
  have : Fact p.Prime := ⟨prime⟩
  let I := Fin s × ZMod p
  let C := (s+2)*layerCost n (q+1) B p + centerCost n (q+1) B p
  let P := fun j : I => pivotTest (n := n) j.2 j.1 r accept
  have recipes (j : I) : Recipe x S C (P j) := by
    intro K U hh sub
    simpa only [P,C,Fintype.card_fin] using pivotRecipe j.2 j.1 r accept zero one rows ends hh sub
  obtain ⟨U,hU,su,signals⟩ := batch Finset.univ (fun j => wire (P j)) C bank
    (fun h sub j _ => recipes j h sub)
  obtain ⟨V,hV,_,out⟩ := allFold Finset.univ (fun j => wire (P j)) hU (su one) signals
  obtain ⟨gs,mono,back,sz,avail⟩ := hV
  obtain ⟨idx,hidx,output⟩ := avail _ out
  have size : gs.length ≤ projectCost s n (q+1) B p := by
    unfold projectCost
    simp [I,C,Fintype.card_prod,Nat.mul_add] at sz ⊢
    omega
  refine ⟨⟨gs,idx⟩,mono,back,size.trans (price upper),hidx,?_⟩
  intro z promise
  have hw := congrFun output z
  change ((Circuit.mk gs 0).wires (raw x z)).getD idx false = true ↔ _
  rw [show ((Circuit.mk gs 0).wires (raw x z)).getD idx false = _ from hw]
  simp only [Finset.mem_univ,true_implies,decide_eq_true_eq,wire]
  constructor
  · intro passes
    obtain ⟨j,hj⟩ := promise
    obtain ⟨a,ha⟩ := separatorForPivot (p := p) _ j big hj
    exact pivotSound r accept z (fun t => bounded t z) a j ha (passes (j,a))
  · intro sol j
    exact pivotComplete r accept z (fun t => bounded t z) sol j.2 j.1

end PEqualNP.Outside.L_lib_2798

namespace PEqualNP.Outside.L_lib_2798.RawAddress

open scoped Classical
open Bank

def starts (s q : Nat) := s*(q+1)
def stops (s q B : Nat) := starts s q*(B+1)
def edges (s n q : Nat) := starts s q*(n+1)*9*(q+1)
def offset (s n q B : Nat) := starts s q+stops s q B+edges s n q
def inputCount (s n q B : Nat) := offset s n q B+B+1

abbrev Assignments (a : Nat) := Fintype.card (Fin a → Bool)

noncomputable def assignment (a : Nat) : Fin (Assignments a) ≃ (Fin a → Bool) :=
  (Fintype.equivFin _).symm

def appendBits {a : Nat} (bits : Fin a → Bool) (j : Fin (a+2)) : Bool :=
  if h : j.val < a then bits ⟨j.val,h⟩ else decide (j.val=a+1)

noncomputable def matrix (a : Nat) (i : Fin (Assignments a)) : Fin (a+2) → Bool :=
  appendBits (assignment a i)

noncomputable def rawBank (a : Nat) : Set (Col (Assignments a)) :=
  Set.range (fun j : Fin (a+2) => fun i => matrix a i j)

theorem matrixRaw (a : Nat) (i : Fin (Assignments a)) :
    raw (matrix a) i = List.ofFn (assignment a i) ++ [false,true] := by
  unfold raw matrix
  rw [List.ofFn_add]
  congr 1
  · congr 1
    funext j
    simp [appendBits,j.isLt]
  · simp [List.ofFn_succ,appendBits,Fin.natAdd,Fin.succ]

theorem rawBuilt (a : Nat) : Built (matrix a) 0 (rawBank a) := start

theorem zero (a : Nat) : (fun _ => false) ∈ rawBank a := by
  refine ⟨⟨a, by omega⟩,?_⟩
  funext i
  simp [matrix,appendBits]

theorem one (a : Nat) : (fun _ => true) ∈ rawBank a := by
  refine ⟨⟨a+1, by omega⟩,?_⟩
  funext i
  have h : ¬a+1<a := by omega
  simp [matrix,appendBits,h]

private theorem indexLT {n k i j : Nat} (hi : i<n) (hj : j<k) : i*k+j<n*k := calc
  _ < i*k+k := Nat.add_lt_add_left hj _
  _ = (i+1)*k := by ring
  _ ≤ n*k := Nat.mul_le_mul_right k hi

private def firstIndex {s q : Nat} (r : Fin s) (z : Fin (q+1)) :=
  r.val*(q+1)+z.val

private def lastIndex {s q B : Nat} (r : Fin s) (z : Fin (q+1)) (d : Fin (B+1)) :=
  starts s q + (r.val*(q+1)+z.val)*(B+1)+d.val

private def edgeIndex {s n q : Nat} (B : Nat) (r : Fin s) (x : Fin (n+1))
    (a : Fin (q+1)) (u v : Fin 3) (b : Fin (q+1)) :=
  starts s q+stops s q B+
    ((((r.val*(n+1)+x.val)*(q+1)+a.val)*3+u.val)*3+v.val)*(q+1)+b.val

private theorem firstLT {s q : Nat} (n B : Nat) (r : Fin s) (z : Fin (q+1)) :
    firstIndex (q := q) r z < inputCount s n q B := by
  have h := indexLT r.isLt z.isLt
  dsimp only [firstIndex,inputCount,offset,starts]
  omega

private theorem lastLT {s q B : Nat} (n : Nat) (r : Fin s) (z : Fin (q+1)) (d : Fin (B+1)) :
    lastIndex r z d < inputCount s n q B := by
  have h := indexLT (indexLT r.isLt z.isLt) d.isLt
  dsimp only [lastIndex,inputCount,offset,stops,starts]
  omega

private theorem edgeLT {s n q : Nat} (B : Nat) (r : Fin s) (x : Fin (n+1))
    (a : Fin (q+1)) (u v : Fin 3) (b : Fin (q+1)) :
    edgeIndex B r x a u v b < inputCount s n q B := by
  have h := indexLT (indexLT (indexLT (indexLT (indexLT r.isLt x.isLt) a.isLt) u.isLt) v.isLt) b.isLt
  have eq : (s*(n+1)*(q+1)*3*3)*(q+1) = edges s n q := by
    unfold edges starts
    ring
  rw [eq] at h
  dsimp only [edgeIndex,inputCount,offset]
  omega

def read {a : Nat} (j : Fin a) (i : Fin (Assignments a)) : Prop :=
  assignment a i j = true

theorem readWire {a : Nat} (j : Fin a) : wire (read j) ∈ rawBank a := by
  refine ⟨⟨j.val,by have := j.isLt; omega⟩,?_⟩
  funext i
  cases h : assignment a i j <;> simp [wire,read,matrix,appendBits,j.isLt,h]

theorem readPosted {a : Nat} (j : Fin a) (i : Fin (Assignments a)) :
    read j i ↔ (List.ofFn (assignment a i)).getD j.val false = true := by
  simp [read,List.getD_eq_getElem?_getD,j.isLt]

noncomputable def row (s n q B : Nat) (r : Fin s) (d : Fin (B+1)) :
    Row (Fin (q+1)) (Assignments (inputCount s n q B)) where
  start z := read ⟨firstIndex r z,firstLT n B r z⟩
  stop z := read ⟨lastIndex r z d,lastLT n r z d⟩
  edge x a u v b :=
    if hx : x < n+1 then read ⟨edgeIndex B r ⟨x,hx⟩ a u v b,edgeLT B r ⟨x,hx⟩ a u v b⟩
    else fun _ => False

theorem rowReady (s n q B : Nat) (r : Fin s) (d : Fin (B+1)) :
    ready (rawBank (inputCount s n q B)) (row s n q B r d) n := by
  refine ⟨fun z => readWire _,fun z => readWire _,?_⟩
  intro x hx a u v b
  simpa only [row,dite_eq_left hx] using
    readWire ⟨edgeIndex B r ⟨x,hx⟩ a u v b,edgeLT B r ⟨x,hx⟩ a u v b⟩

theorem pathPosted (s n q B : Nat) (r : Fin s) (d : Fin (B+1)) (u v : Word n)
    (i : Fin (Assignments (inputCount s n q B))) :
    let l := List.ofFn (assignment (inputCount s n q B) i)
    path (row s n q B r d) u v i ↔
      ∃ z : Nat → Fin (q+1), l.getD (r.val*(q+1)+(z 0).val) false = true ∧
        l.getD (starts s q+(r.val*(q+1)+(z (n+1)).val)*(B+1)+d.val) false = true ∧
        ∀ x : Fin (n+1), l.getD (starts s q+stops s q B+
          ((((r.val*(n+1)+x.val)*(q+1)+(z x.val).val)*3+(u x).val)*3+(v x).val)*(q+1)+
          (z (x.val+1)).val) false = true := by
  simp only [path,row,Fin.is_lt,dite_eq_left,readPosted,firstIndex,lastIndex,edgeIndex]

noncomputable def accept (s n q B t : Nat) :
    Fin (Assignments (inputCount s n q B)) → Prop :=
  if h : t≤B then read ⟨offset s n q B+t,by unfold inputCount; omega⟩ else fun _ => False

theorem acceptWire (s n q B t : Nat) :
    wire (accept s n q B t) ∈ rawBank (inputCount s n q B) := by
  by_cases h : t≤B
  · simpa only [accept,dite_eq_left h] using
      readWire ⟨offset s n q B+t,by unfold inputCount; omega⟩
  · have eq : wire (accept s n q B t) = fun _ => false := by
      funext i
      simp [accept,h,wire]
    rw [eq]
    exact zero (inputCount s n q B)

theorem acceptPosted (s n q B : Nat) (d : Fin (B+1))
    (i : Fin (Assignments (inputCount s n q B))) :
    accept s n q B d.val i ↔
      (List.ofFn (assignment (inputCount s n q B) i)).getD (offset s n q B+d.val) false = true := by
  have h : d.val≤B := Nat.lt_succ_iff.mp d.isLt
  simp only [accept,dite_eq_left h,readPosted]

end PEqualNP.Outside.L_lib_2798.RawAddress

open PEqualNP.Outside.L_lib_2798 in
theorem PEqualNP.Outside.L_lib_2798 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ s n q B k : Nat, 0 < s →
  let row := Fin s
  let pos := Fin (n+1)
  let word := pos → Fin 3
  let state := Fin (q+1)
  let cost := Fin (B+1)
  let starts := s*(q+1)
  let stops := starts*(B+1)
  let edges := starts*(n+1)*9*(q+1)
  let off := starts+stops+edges
  let inputs := off+B+1
  ∃ G : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 G ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (inputs+2) G ∧
  G.size ≤ (64*(s+n+B+4))^40*(q+1)^4*(k+1)^20 ∧ G.output < inputs+2+G.size ∧
  ∀ bits : Fin inputs → Bool,
    let l := List.ofFn bits
    let path := fun (i : row) (u v : word) (d : cost) =>
      ∃ z : Nat → state, l.getD (i.val*(q+1)+(z 0).val) false = true ∧
        l.getD (starts+(i.val*(q+1)+(z (n+1)).val)*(B+1)+d.val) false = true ∧
        ∀ x : pos, l.getD (starts+stops+
          ((((i.val*(n+1)+x.val)*(q+1)+(z x.val).val)*3+(u x).val)*3+(v x).val)*(q+1)+
          (z (x.val+1)).val) false = true
    let seg := fun (lo hi : Nat) (w : Nat → word) (d : cost) =>
      ∃ ds : row → cost, (∀ i : row, lo ≤ i.val → i.val < hi →
        path i (w i.val) (w (i.val+1)) (ds i)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : row => lo ≤ i.val ∧ i.val < hi), (ds i).val) = d.val
    let trace := fun (lo hi j : Nat) (d : cost) => Finset.univ.filter (fun u : word =>
      ∃ w : Nat → word, w j = u ∧ seg lo hi w d)
    (∃ pivot < s, ∀ j < s, 0 < j → ∀ c d : cost, c.val+d.val ≤ B →
      (if j ≤ pivot then min (trace 0 j j c).card (trace j (j+1) j d).card
       else min (trace j s j c).card (trace (j-1) j j d).card) ≤ k) →
    ((G.wires (l ++ [false,true])).getD G.output false = true ↔
      ∃ (w : Nat → word) (d : cost), seg 0 s w d ∧ l.getD (off+d.val) false = true)) := by
  classical
  intro s n q B k hs
  let a := RawAddress.inputCount s n q B
  let idx := fun t => if ht : t < s then (⟨t,ht⟩ : Fin s) else ⟨0,hs⟩
  let r := fun t d => RawAddress.row s n q B (idx t) d
  let ok := RawAddress.accept s n q B
  have bd (t z) : ok t z → t ≤ B := by
    by_cases ht : t ≤ B
    · exact fun _ => ht
    · simp [ok,RawAddress.accept,ht]
  obtain ⟨G,mono,back,sz,out,correct⟩ := synthesise s n q B k _ _ (RawAddress.matrix a) (RawAddress.rawBank a)
    r ok (RawAddress.rawBuilt a) (RawAddress.zero a) (RawAddress.one a)
    (fun t d => RawAddress.rowReady s n q B (idx t) d) (RawAddress.acceptWire s n q B) bd
  refine ⟨G,mono,back,sz,out,?_⟩
  intro bits
  let z := (RawAddress.assignment a).symm bits
  have ez : RawAddress.assignment a z = bits := Equiv.apply_symm_apply ..
  have ix (i : Fin s) : idx i.val = i := by simp [idx,i.isLt]
  dsimp only
  intro promise
  obtain ⟨j,hj,h⟩ := promise
  have pp : sparse (actual (s := s) (n := n) r z) ⟨j,hj⟩ k := by
    simp only [sparse,traceFin,traces,Set.mem_ofPred_eq,PEqualNP.Outside.L_lib_2798.segment,interval,actual,r,ix,
      RawAddress.pathPosted,show RawAddress.assignment (RawAddress.inputCount s n q B) z = bits from ez,
      RawAddress.starts,RawAddress.stops]
    convert! h using 1
    congr!
  have ans := correct z ⟨⟨j,hj⟩,pp⟩
  simp only [RawAddress.matrixRaw,ez,solved,PEqualNP.Outside.L_lib_2798.segment,interval,actual,r,ix,RawAddress.pathPosted,ok,
    RawAddress.acceptPosted,show RawAddress.assignment (RawAddress.inputCount s n q B) z = bits from ez,
    RawAddress.offset,RawAddress.edges,RawAddress.starts,RawAddress.stops] at ans
  convert! ans using 1
  congr!

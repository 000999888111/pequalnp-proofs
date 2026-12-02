import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_551_aux
open Finset
open scoped BigOperators
abbrev Cell (n : Nat) := Fin n × Fin n
abbrev Vec (n : Nat) := Cell n → ℚ

/-- A difference of perfect matchings is a supported circulation on the bipartite board. -/
def flow {n : Nat} (W : Finset (Cell n)) : Submodule ℚ (Vec n) := {
  carrier := {z | (∀ e,e∉W → z e=0) ∧ (∀ r,∑ c : Fin n,z (r,c)=0) ∧ (∀ c,∑ r : Fin n,z (r,c)=0)}
  zero_mem' := by simp, add_mem' := by
    rintro a b ⟨ao,ar,ac⟩ ⟨bo,br,bc⟩
    exact ⟨fun e h=>by simp [ao e h,bo e h],fun r=>by simp [Finset.sum_add_distrib,ar,br],
      fun c=>by simp [Finset.sum_add_distrib,ac,bc]⟩
  smul_mem' := by
    rintro s a ⟨ao,ar,ac⟩
    exact ⟨fun e h=>by simp [ao e h],fun r=>by simp [←Finset.mul_sum,ar],
      fun c=>by simp [←Finset.mul_sum,ac]⟩ }

theorem fiber_cost {α β : Type*} [DecidableEq α] [DecidableEq β] (Z : Finset α) (f : α → β)
    (two : ∀ a∈Z,∃ b∈Z,b≠a ∧ f b=f a) : 2*(Z.image f).card ≤ Z.card := by
  classical
  have lower (v : β) (hv : v∈Z.image f) : 2 ≤ (Z.filter fun x=>f x=v).card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,hb,ba,same⟩ := two a ha
    apply Finset.one_lt_card.mpr
    exact ⟨b,Finset.mem_filter.mpr ⟨hb,same⟩,a,Finset.mem_filter.mpr ⟨ha,rfl⟩,ba⟩
  calc
    _ = ∑ _v∈Z.image f,(2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ v∈Z.image f,(Z.filter fun x=>f x=v).card := Finset.sum_le_sum lower
    _ = Z.card := (Finset.card_eq_sum_card_fiberwise (f:=f) (t:=Z.image f)
      (fun a ha=>Finset.mem_image_of_mem f ha)).symm

theorem elsewhere {α : Type*} [Fintype α] [DecidableEq α] (f : α→ℚ)
    (sum0 : ∑ i,f i=0) (a : α) (nz : f a≠0) : ∃ b,b≠a ∧ f b≠0 := by
  by_contra! h
  have atA : ∑ i,f i=f a := Finset.sum_eq_single a (fun j _ ja=>h j ja) (by simp)
  exact nz (atA.symm.trans sum0)

def observe {n : Nat} (W K : Finset (Cell n)) : flow W →ₗ[ℚ] (↥K→ℚ) where
  toFun z := fun e=>z.val e.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A nonzero circulation has at least two support edges at every incident row and column. -/
theorem observe_inj {n : Nat} (W K : Finset (Cell n))
    (acyc : ∀ Z : Finset (Cell n), Z⊆W\K → Z.Nonempty →
      Z.card<(Z.image Prod.fst).card+(Z.image Prod.snd).card) : Function.Injective (observe W K) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro z zero
  have vanish (e : Cell n) (ek : e∈K) : z.val e=0 := congrFun zero ⟨e,ek⟩
  let Z := Finset.univ.filter (fun e : Cell n=>z.val e≠0)
  have mem (e : Cell n) : e∈Z ↔ z.val e≠0 := by simp [Z]
  have sub : Z⊆W\K := by
    intro e he
    have nz := (mem e).mp he
    exact Finset.mem_sdiff.mpr ⟨by by_contra ew;exact nz (z.property.1 e ew),fun ek=>nz (vanish e ek)⟩
  apply Subtype.ext
  funext e
  change z.val e=0
  by_contra nz
  have rank := acyc Z sub ⟨e,(mem e).mpr nz⟩
  have row := fiber_cost Z Prod.fst (by
    rintro ⟨r,c⟩ hm
    obtain ⟨d,dc,zd⟩ := elsewhere (fun j=>z.val (r,j)) (z.property.2.1 r) c ((mem _).mp hm)
    exact ⟨(r,d),(mem _).mpr zd,fun eq=>dc (congrArg Prod.snd eq),rfl⟩)
  have col := fiber_cost Z Prod.snd (by
    rintro ⟨r,c⟩ hm
    obtain ⟨s,sr,zs⟩ := elsewhere (fun i=>z.val (i,c)) (z.property.2.2 c) r ((mem _).mp hm)
    exact ⟨(s,c),(mem _).mpr zs,fun eq=>sr (congrArg Prod.fst eq),rfl⟩)
  omega
end PEqualNP.Outside.L_pcx_551_aux
namespace PEqualNP.Outside.L_pcx_551_aux
open Finset
open scoped BigOperators
variable {n : Nat} {B : Type*} [Fintype B] [DecidableEq B]

def probe (W : Finset (Cell n)) (e : B→Cell n) : flow W →ₗ[ℚ] (B→ℚ) where
  toFun z := fun b=>z.val (e b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def spread (W : Finset (Cell n)) (d : B→flow W) : (B→ℚ) →ₗ[ℚ] flow W where
  toFun a := ∑ b,a b • d b
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,smul_smul]

/-- The one-coordinate perturbations give a right inverse to the pivot projection. -/
theorem rank_recovery (W K : Finset (Cell n)) (obs : Function.Injective (observe W K))
    (e : B→Cell n) (d : B→flow W) (unit : ∀ b j,(d b).val (e j) = if b=j then 1 else 0) :
    Fintype.card B≤K.card ∧ (K.card=Fintype.card B →
      Function.Surjective (spread W d) ∧ Function.Injective (probe W e)) := by
  classical
  have right (a : B→ℚ) : probe W e (spread W d a)=a := by
    funext j
    change probe W e (∑ b,a b • d b) j=a j
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    change (∑ b,a b*(d b).val (e j))=a j
    simp [unit,Finset.mul_sum,Finset.sum_ite_eq',mul_ite]
  have inj : Function.Injective (spread W d) := fun x y h=>(right x).symm.trans ((congrArg (probe W e) h).trans (right y))
  have small := LinearMap.finrank_le_finrank_of_injective inj
  have large := LinearMap.finrank_le_finrank_of_injective obs
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at small large
  refine ⟨le_trans small large,?_⟩
  intro eq
  have dims : Module.finrank ℚ (B→ℚ)=Module.finrank ℚ (flow W) := by
    rw [Module.finrank_fintype_fun_eq_card];omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj
  refine ⟨onto,?_⟩
  rintro a b h
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  rw [right,right] at h
  rw [h]

def cells {n : Nat} (p : Equiv.Perm (Fin n)) : Finset (Cell n) :=
  Finset.univ.image (fun r : Fin n=>(r,p r))
def lit {n : Nat} (p : Equiv.Perm (Fin n)) (x : Cell n) : ℚ := if p x.1=x.2 then 1 else 0

theorem mem_cells {n : Nat} (p : Equiv.Perm (Fin n)) (x : Cell n) : x∈cells p ↔ p x.1=x.2 := by
  rcases x with ⟨r,c⟩
  simp [cells]
theorem hitLit {n : Nat} (p : Equiv.Perm (Fin n)) (x : Cell n) : lit p x=if x∈cells p then 1 else 0 := by
  simp only [lit,mem_cells]

def distance {n : Nat} (W : Finset (Cell n)) (p q : Equiv.Perm (Fin n))
    (pw : cells p⊆W) (qw : cells q⊆W) : flow W := by
  refine ⟨fun x=>lit p x-lit q x,?_,?_,?_⟩
  · intro x xw
    simp [hitLit,show x∉cells p from fun h=>xw (pw h),show x∉cells q from fun h=>xw (qw h)]
  · intro r
    simp [lit,Finset.sum_sub_distrib]
  · intro c
    have single (a : Equiv.Perm (Fin n)) : (∑ r : Fin n,lit a (r,c))=1 := by
      have eq (r : Fin n) : a r=c ↔ r=a.symm c := a.apply_eq_iff_eq_symm_apply
      simp [lit,eq]
    rw [Finset.sum_sub_distrib,single,single,sub_self]

theorem unique_perm {n : Nat} (p q : Equiv.Perm (Fin n)) (h : ∀ e,lit p e=lit q e) : p=q := by
  apply Equiv.ext
  intro i
  have same := h (i,p i)
  exact (show q i=p i by simpa [lit] using same).symm

end PEqualNP.Outside.L_pcx_551_aux
namespace PEqualNP.Outside.L_pcx_551_aux
open Finset
open scoped BigOperators
variable {n k : Nat}
abbrev Choice (D : Fin k→Finset (Cell n)) := ∀ i,↥(D i)
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
structure Board (D : Fin k→Finset (Cell n)) (W : Finset (Cell n)) where
  base : Choice D
  lift : Choice D→Perm n
  board : ∀ c,cells (lift c)⊆W
  one : ∀ c i,cells (lift c)∩D i={(c i).val}

namespace Board
variable {D : Fin k→Finset (Cell n)} {W : Finset (Cell n)} (M : Board D W)
abbrev Tags := (i : Fin k) × ↥((D i).erase (M.base i).val)
def site (b : M.Tags) : Cell n := b.2.val
def toggle (b : M.Tags) : Choice D := Function.update M.base b.1 ⟨b.2.val,(Finset.mem_erase.mp b.2.property).2⟩
def diff (b : M.Tags) := distance W (M.lift (M.toggle b)) (M.lift M.base) (M.board _) (M.board _)

theorem val_at (c : Choice D) (i : Fin k) (v : Cell n) (hv : v∈D i) :
    lit (M.lift c) v=if (c i).val=v then 1 else 0 := by
  have yes : v∈cells (M.lift c) ↔ (c i).val=v := by
    calc
      _ ↔ v∈cells (M.lift c)∩D i := by simp [hv]
      _ ↔ _ := by rw [M.one];simp [eq_comm]
  simp only [hitLit,yes]

theorem number : Fintype.card M.Tags=∑ i : Fin k,((D i).card-1) := by
  change Fintype.card ((i : Fin k) × ↥((D i).erase (M.base i).val))=_
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_coe,Finset.card_erase_of_mem (M.base i).property]

theorem units (b j : M.Tags) : (M.diff b).val (M.site j)=if b=j then 1 else 0 := by
  classical
  rcases b with ⟨i,b⟩
  rcases j with ⟨t,j⟩
  have baseJ : (M.base t).val≠j.val := (Finset.mem_erase.mp j.property).1.symm
  have incl := (Finset.mem_erase.mp j.property).2
  change lit (M.lift _) j.val-lit (M.lift M.base) j.val=_
  rw [M.val_at _ t _ incl,M.val_at _ t _ incl,if_neg baseJ,sub_zero]
  by_cases eq : i=t
  · subst t
    simp only [toggle,Function.update_self]
    by_cases bv : b.val=j.val
    · have be : b=j := Subtype.ext bv
      subst j;simp
    · have distinct : (Sigma.mk i b : M.Tags)≠Sigma.mk i j := fun h=>bv (congrArg M.site h)
      simp only [if_neg bv,if_neg distinct]
  · have ne : t≠i := Ne.symm eq
    have ns : (Sigma.mk i b : M.Tags)≠Sigma.mk t j := fun e=>eq (congrArg Sigma.fst e)
    simp [toggle,Function.update_of_ne ne,baseJ,ns]

theorem one_sum (c : Choice D) (i : Fin k) : ∑ e∈D i,lit (M.lift c) e=1 := by
  classical
  calc
    _ = ∑ e∈D i,if (c i).val=e then (1:ℚ) else 0 := Finset.sum_congr rfl fun e he=>M.val_at c i e he
    _ = 1 := by simp [(c i).property]

/-- At equality these perturbations span every circulation and preserve all bank totals. -/
theorem bank_invariance (onto : Function.Surjective (spread W M.diff))
    (p : Perm n) (pw : cells p⊆W) (i : Fin k) : ∑ e∈D i,lit p e=1 := by
  classical
  let z := distance W p (M.lift M.base) pw (M.board _)
  obtain ⟨a,exactz⟩ := onto z
  let eval : flow W →ₗ[ℚ] ℚ := {
    toFun := fun v=>∑ e∈D i,v.val e
    map_add' := by intro x y;simp [Finset.sum_add_distrib]
    map_smul' := by intro s x;simp [←Finset.mul_sum]}
  have vanish (b : M.Tags) : eval (M.diff b)=0 := by
    change ∑ e∈D i,(lit (M.lift (M.toggle b)) e-lit (M.lift M.base) e)=0
    rw [Finset.sum_sub_distrib,M.one_sum,M.one_sum,sub_self]
  have zero := congrArg eval exactz
  change eval (∑ b,a b • M.diff b)=eval z at zero
  simp only [map_sum,map_smul,vanish,smul_zero,Finset.sum_const_zero] at zero
  change 0=∑ e∈D i,(lit p e-lit (M.lift M.base) e) at zero
  rw [Finset.sum_sub_distrib,M.one_sum] at zero
  linarith

theorem lit_card (p : Perm n) (T : Finset (Cell n)) : (∑ e∈T,lit p e)=((cells p∩T).card : ℚ) := by
  classical
  simp [hitLit,Finset.inter_comm]

end Board
end PEqualNP.Outside.L_pcx_551_aux
namespace PEqualNP.Outside.L_pcx_551_aux
open Finset
open scoped BigOperators
variable {n k : Nat}
namespace Board
variable {D : Fin k→Finset (Cell n)} {W : Finset (Cell n)} (M : Board D W)

theorem coincide (inj : Function.Injective (probe W M.site)) (p q : Perm n)
    (pw : cells p⊆W) (qw : cells q⊆W) (same : ∀ b,lit p (M.site b)=lit q (M.site b)) : p=q := by
  let z := distance W p q pw qw
  have vanish : probe W M.site z=probe W M.site 0 := by
    funext b;change lit p (M.site b)-lit q (M.site b)=0;rw [same,sub_self]
  have zero := inj vanish
  apply unique_perm
  intro e
  have hz := congrArg (fun v : flow W=>v.val e) zero
  exact sub_eq_zero.mp hz

theorem image_all (onto : Function.Surjective (spread W M.diff))
    (inj : Function.Injective (probe W M.site)) (p : Perm n) (pw : cells p⊆W) :
    ∃ c : Choice D, M.lift c=p := by
  classical
  have singleton (i : Fin k) : ∃ v : Cell n,cells p∩D i={v} := by
    apply Finset.card_eq_one.mp
    have count := M.bank_invariance onto p pw i
    rw [lit_card] at count
    exact_mod_cast count
  choose v one using singleton
  have data (i : Fin k) : v i∈D i := (Finset.mem_inter.mp ((one i).symm ▸ (Finset.mem_singleton_self (v i)))).2
  let c : Choice D := fun i=>⟨v i,data i⟩
  refine ⟨c,M.coincide inj _ _ (M.board c) pw ?_⟩
  intro b
  have eb := (Finset.mem_erase.mp b.2.property).2
  have one' : M.site b∈cells p ↔ (c b.1).val=M.site b := by
    calc
      _ ↔ M.site b∈cells p∩D b.1 := by simp [site,eb]
      _ ↔ _ := by rw [one];simp [c,eq_comm]
  rw [M.val_at c b.1 (M.site b) eb]
  simp only [hitLit,one']

theorem inject_lift : Function.Injective M.lift := by
  intro c d h
  funext i
  apply Subtype.ext
  have single : {(c i).val}=({(d i).val} : Finset (Cell n)) := by rw [←M.one,←M.one,h]
  simpa using single

theorem count (onto : Function.Surjective (spread W M.diff)) (inj : Function.Injective (probe W M.site)) :
    ((Finset.univ : Finset (Perm n)).filter (fun p=>cells p⊆W)).card = ∏ i : Fin k,(D i).card := by
  classical
  let S := (Finset.univ : Finset (Perm n)).filter (fun p=>cells p⊆W)
  let f : Choice D → ↥S := fun c=>⟨M.lift c,by simp [S,M.board]⟩
  have bi : Function.Bijective f := by
    constructor
    · intro a b eq
      exact M.inject_lift (congrArg Subtype.val eq)
    · intro p
      obtain ⟨c,hc⟩ := M.image_all onto inj p.val (Finset.mem_filter.mp p.property).2
      exact ⟨c,Subtype.ext hc⟩
  have num := Fintype.card_congr (Equiv.ofBijective f bi)
  change S.card=_
  simpa only [Choice,Fintype.card_coe,Fintype.card_pi] using num.symm

/-- Exchanging a bank between two choices preserves the sum of their matching vectors. -/
theorem splice (inj : Function.Injective (probe W M.site)) (H : Finset (Cell n))
    (c d : Choice D) (i : Fin k) (hc : cells (M.lift c)⊆H) (hd : cells (M.lift d)⊆H) :
    cells (M.lift (Function.update c i (d i)))⊆H := by
  classical
  let a := Function.update c i (d i)
  let b := Function.update d i (c i)
  let z := distance W (M.lift a) (M.lift c) (M.board _) (M.board _)
  let w := distance W (M.lift d) (M.lift b) (M.board _) (M.board _)
  have st : z=w := by
    apply inj
    funext j
    have ej := (Finset.mem_erase.mp j.2.property).2
    change lit (M.lift a) j.2.val-lit (M.lift c) j.2.val=lit (M.lift d) j.2.val-lit (M.lift b) j.2.val
    rw [M.val_at _ j.1 _ ej,M.val_at _ j.1 _ ej,M.val_at _ j.1 _ ej,M.val_at _ j.1 _ ej]
    by_cases h : j.1=i
    · subst i;simp [a,b]
    · simp [a,b,Function.update_of_ne h]
  intro e he
  by_contra outside
  have ec : e∉cells (M.lift c) := fun h=>outside (hc h)
  have ed : e∉cells (M.lift d) := fun h=>outside (hd h)
  have eq := congrArg (fun v : flow W=>v.val e) st
  change lit (M.lift a) e-lit (M.lift c) e=lit (M.lift d) e-lit (M.lift b) e at eq
  change e∈cells (M.lift a) at he
  by_cases other : e∈cells (M.lift b)
  · norm_num [hitLit,he,ec,ed,other] at eq
  · norm_num [hitLit,he,ec,ed,other] at eq

end Board

/-- A nonempty family closed under individual coordinate replacement is the product of its projections. -/
theorem glue {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {D : I→Type*}
    (P : (∀ i,D i)→Prop)
    (replace : ∀ a b i,P a → P b → P (Function.update a i (b i)))
    (c : ∀ i,D i) (each : ∀ i, ∃ d,P d ∧ d i=c i) : P c := by
  classical
  have extend (S : Finset I) : ∃ d,P d ∧ ∀ i∈S,d i=c i := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨w,ok,_⟩ := each (Classical.choice ‹Nonempty I›)
      exact ⟨w,ok,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨a,ok,agree⟩ := ih
      obtain ⟨b,good,bi⟩ := each i
      refine ⟨Function.update a i (b i),replace a b i ok good,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with eq|js
      · subst j;simpa using bi
      · have ji : j≠i := fun h=>hi (h ▸ js)
        rw [Function.update_of_ne ji,agree j js]
  obtain ⟨d,hd,all⟩ := extend Finset.univ
  have eq : d=c := funext fun i=>all i (Finset.mem_univ _)
  exact eq ▸ hd

end PEqualNP.Outside.L_pcx_551_aux
namespace PEqualNP.Outside.L_pcx_551_aux.Board
open Finset
variable {n k : Nat} {D : Fin k→Finset (Cell n)} {W : Finset (Cell n)} (M : Board D W)

theorem masks [Nonempty (Fin k)] (F : Finset (Cell n)) (board : W=F∪Finset.univ.biUnion D)
    (apart : Disjoint F (Finset.univ.biUnion D))
    (onto : Function.Surjective (spread W M.diff)) (inj : Function.Injective (probe W M.site))
    (H : Finset (Cell n)) :
    ∃ A : Fin k → Finset (Cell n), (∀ i,A i⊆D i) ∧
      ∀ X : Finset (Cell n),X⊆Finset.univ.biUnion D →
        ((∃ p : Perm n,cells p⊆(F∪X)∩H) ↔ ∀ i,(X∩A i).Nonempty) := by
  classical
  let good (c : Choice D) := cells (M.lift c)⊆H
  let A (i : Fin k) := (D i).filter (fun e=>∃ c : Choice D,good c ∧ (c i).val=e)
  refine ⟨A,fun i=>Finset.filter_subset _ _,?_⟩
  intro X xd
  constructor
  · rintro ⟨p,hp⟩
    have pw : cells p⊆W := by
      intro e he
      rw [board]
      rcases Finset.mem_union.mp (Finset.mem_inter.mp (hp he)).1 with f|x
      · exact Finset.mem_union_left _ f
      · exact Finset.mem_union_right _ (xd x)
    obtain ⟨c,rfl⟩ := M.image_all onto inj p pw
    have safe : good c := fun _ h=>(Finset.mem_inter.mp (hp h)).2
    intro i
    have ci : (c i).val∈cells (M.lift c)∩D i := (M.one c i).symm ▸ Finset.mem_singleton_self _
    obtain ⟨chosen,di⟩ := Finset.mem_inter.mp ci
    have total := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,di⟩
    have xf := (Finset.mem_union.mp (Finset.mem_inter.mp (hp chosen)).1).resolve_left
      (fun hf=>Finset.disjoint_left.mp apart hf total)
    exact ⟨_,Finset.mem_inter.mpr ⟨xf,Finset.mem_filter.mpr ⟨di,c,safe,rfl⟩⟩⟩
  · intro h
    choose v inside using h
    have memX (i : Fin k) : v i∈X := (Finset.mem_inter.mp (inside i)).1
    have allowed (i : Fin k) : v i∈A i := (Finset.mem_inter.mp (inside i)).2
    let c : Choice D := fun i=>⟨v i,(Finset.mem_filter.mp (allowed i)).1⟩
    have safe : good c := glue good (fun a b i=>M.splice inj H a b i) c (by
      intro i
      obtain ⟨d,hd,di⟩ := (Finset.mem_filter.mp (allowed i)).2
      exact ⟨d,hd,Subtype.ext di⟩)
    refine ⟨M.lift c,?_⟩
    intro e he
    refine Finset.mem_inter.mpr ⟨?_,safe he⟩
    have incoming := M.board c he
    rw [board] at incoming
    rcases Finset.mem_union.mp incoming with hf|hd
    · exact Finset.mem_union_left _ hf
    · obtain ⟨i,_,ei⟩ := Finset.mem_biUnion.mp hd
      have token : e∈cells (M.lift c)∩D i := Finset.mem_inter.mpr ⟨he,ei⟩
      rw [M.one] at token
      exact Finset.mem_union_right _ ((Finset.mem_singleton.mp token).symm ▸ memX i)

end PEqualNP.Outside.L_pcx_551_aux.Board

open scoped BigOperators

namespace PEqualNP.Outside.L_pcx_551_aux

theorem canonical : ∀ (n k : Nat), 0 < k →
  ∀ (D : Fin k → Finset (Fin n × Fin n)) (F K : Finset (Fin n × Fin n)),
    (∀ i, (D i).Nonempty) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
    let data := Finset.univ.biUnion D
    let W := F ∪ data
    let cells := fun p : Equiv.Perm (Fin n) =>
      Finset.univ.image (fun r : Fin n => (r, p r))
    Disjoint F data → K ⊆ W →
    (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ choice : Fin k → Fin n × Fin n, (∀ i, choice i ∈ D i) →
      ∃ p : Equiv.Perm (Fin n), cells p ⊆ W ∧
        ∀ i, cells p ∩ D i = {choice i}) →
    let need := ∑ i : Fin k, ((D i).card - 1)
    need ≤ K.card ∧ (K.card = need →
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => cells p ⊆ W)).card =
        ∏ i : Fin k, (D i).card) ∧
    (K.card = need → ∀ H : Finset (Fin n × Fin n),
      ∃ A : Fin k → Finset (Fin n × Fin n), (∀ i, A i ⊆ D i) ∧
        ∀ X : Finset (Fin n × Fin n), X ⊆ data →
          ((∃ p : Equiv.Perm (Fin n), cells p ⊆ (F ∪ X) ∩ H) ↔
            ∀ i, (X ∩ A i).Nonempty)) := by
  classical
  intro n k hk D F K nonempty _pairwise
  let data := Finset.univ.biUnion D
  let W := F∪data
  dsimp only
  intro apart _cut acyc all
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let base : PEqualNP.Outside.L_pcx_551_aux.Choice D := fun i=>⟨(nonempty i).choose,(nonempty i).choose_spec⟩
  have feasible (c : PEqualNP.Outside.L_pcx_551_aux.Choice D) : ∃ p : PEqualNP.Outside.L_pcx_551_aux.Perm n,PEqualNP.Outside.L_pcx_551_aux.cells p⊆W ∧
      ∀ i, PEqualNP.Outside.L_pcx_551_aux.cells p∩D i={(c i).val} := all (fun i=>(c i).val) (fun i=>(c i).property)
  choose lift fits one using feasible
  let M : PEqualNP.Outside.L_pcx_551_aux.Board D W := ⟨base,lift,fits,one⟩
  have obs := PEqualNP.Outside.L_pcx_551_aux.observe_inj W K acyc
  obtain ⟨bound,recover⟩ := PEqualNP.Outside.L_pcx_551_aux.rank_recovery W K obs M.site M.diff M.units
  rw [M.number] at bound recover
  exact ⟨bound,fun eq=>M.count (recover eq).1 (recover eq).2,
    fun eq=>M.masks F rfl apart (recover eq).1 (recover eq).2⟩

end PEqualNP.Outside.L_pcx_551_aux

set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_pcx_551 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n k : Nat), 0 < k →
  ∀ (D : Fin k → Finset (Fin n × Fin n)) (F K : Finset (Fin n × Fin n)),
    (∀ i, (D i).Nonempty) → (∀ i j, i ≠ j → Disjoint (D i) (D j)) →
    let data := Finset.univ.biUnion D
    let W := F ∪ data
    let cells := fun p : Equiv.Perm (Fin n) =>
      Finset.univ.image (fun r : Fin n => (r, p r))
    Disjoint F data → K ⊆ W →
    (∀ Z : Finset (Fin n × Fin n), Z ⊆ W \ K → Z.Nonempty →
      Z.card < (Z.image Prod.fst).card + (Z.image Prod.snd).card) →
    (∀ choice : Fin k → Fin n × Fin n, (∀ i, choice i ∈ D i) →
      ∃ p : Equiv.Perm (Fin n), cells p ⊆ W ∧
        ∀ i, cells p ∩ D i = {choice i}) →
    let need := ∑ i : Fin k, ((D i).card - 1)
    need ≤ K.card ∧ (K.card = need →
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => cells p ⊆ W)).card =
        ∏ i : Fin k, (D i).card) ∧
    (K.card = need → ∀ H : Finset (Fin n × Fin n),
      ∃ A : Fin k → Finset (Fin n × Fin n), (∀ i, A i ⊆ D i) ∧
        ∀ X : Finset (Fin n × Fin n), X ⊆ data →
          ((∃ p : Equiv.Perm (Fin n), cells p ⊆ (F ∪ X) ∩ H) ↔
            ∀ i, (X ∩ A i).Nonempty)) := by
  classical
  convert PEqualNP.Outside.L_pcx_551_aux.canonical using 0
  dsimp only
  congr! <;> first
    | rfl
    | exact Subsingleton.elim _ _
    | (dsimp only; congr! <;> first | rfl | exact Subsingleton.elim _ _)

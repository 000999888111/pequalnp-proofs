import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2854
namespace Grid2854
abbrev V (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev E (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin (m+1) × Fin n)
abbrev F (m n : ℕ) := Option (Fin m × Fin n)
def src {m n : ℕ} : E m n → V m n
  | .inl (x,y) => (x.castSucc,y)
  | .inr (x,y) => (x,y.castSucc)
def dst {m n : ℕ} : E m n → V m n
  | .inl (x,y) => (x.succ,y)
  | .inr (x,y) => (x,y.succ)
def predOpt {k : ℕ} : Fin (k+1) → Option (Fin k) := Fin.cases none some
def selfOpt {k : ℕ} : Fin (k+1) → Option (Fin k) := Fin.lastCases none some
def side₁ {m n : ℕ} : E m n → F m n
  | .inl (x,y) => (selfOpt y).map (fun b => (x,b))
  | .inr (x,y) => (selfOpt x).map (fun a => (a,y))
def side₂ {m n : ℕ} : E m n → F m n
  | .inl (x,y) => (predOpt y).map (fun b => (x,b))
  | .inr (x,y) => (predOpt x).map (fun a => (a,y))
def boundary {m n : ℕ} (f : Finset (F m n)) : Finset (E m n) :=
  Finset.univ.filter (fun e => ¬(side₁ e∈f ↔ side₂ e∈f))

theorem cardBalance (m n : ℕ) : Fintype.card (V m n)+Fintype.card (F m n)=Fintype.card (E m n)+2 := by
  simp [V,F,E,Fintype.card_prod]
  ring

def step {m n : ℕ} (i j : V m n) : Prop :=
  (i.1.val+1=j.1.val ∧ i.2=j.2) ∨ (i.2.val+1=j.2.val ∧ i.1=j.1)
def near {m n : ℕ} (i j : V m n) := step i j ∨ step j i

theorem step_iff {m n : ℕ} (i j : V m n) : step i j ↔ ∃ e : E m n, src e=i ∧ dst e=j := by
  constructor
  · rintro (⟨eq,ey⟩|⟨eq,ex⟩)
    · let a : Fin m := ⟨i.1.val,by have := j.1.isLt;omega⟩
      refine ⟨.inl (a,i.2),Prod.ext (Fin.ext rfl) rfl,Prod.ext (Fin.ext eq) ey⟩
    · let b : Fin n := ⟨i.2.val,by have := j.2.isLt;omega⟩
      exact ⟨.inr (i.1,b),Prod.ext rfl (Fin.ext rfl),Prod.ext ex (Fin.ext eq)⟩
  · rintro ⟨(⟨a,b⟩|⟨a,b⟩),rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem src_ne_dst {m n : ℕ} (e : E m n) : src e≠dst e := by
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · intro h
    have := congrArg (fun v : V m n => v.1.val) h
    change a.val=a.val+1 at this;omega
  · intro h
    have := congrArg (fun v : V m n => v.2.val) h
    change b.val=b.val+1 at this;omega

theorem endpoints_inj {m n : ℕ} {e f : E m n} (h : src e=src f ∧ dst e=dst f) : e=f := by
  rcases e with ⟨a,b⟩|⟨a,b⟩ <;> rcases f with ⟨p,q⟩|⟨p,q⟩
  all_goals simp [src,dst,Prod.mk.injEq] at h ⊢
  · tauto
  · have eq := congrArg Fin.val (h.1.1.trans h.2.1.symm)
    change a.val=a.val+1 at eq;omega
  · have eq := congrArg Fin.val (h.1.1.symm.trans h.2.1)
    change p.val=p.val+1 at eq;omega
  · tauto

theorem endpoints_norev {m n : ℕ} (e f : E m n) : ¬(src e=dst f ∧ dst e=src f) := by
  have inc (x : E m n) : (src x).1.val+(src x).2.val+1=(dst x).1.val+(dst x).2.val := by
    rcases x with ⟨a,b⟩|⟨a,b⟩ <;> simp [src,dst] <;> omega
  rintro ⟨a,b⟩
  have s := inc e
  rw [a,b] at s
  have t := inc f
  omega
end Grid2854

namespace Grid2854

theorem predOpt_eq {k : ℕ} (y : Fin (k+1)) (a : Fin k) : predOpt y=some a ↔ y=a.succ := by
  induction y using Fin.cases <;> simp [predOpt,Ne.symm (Fin.succ_ne_zero a)]
theorem selfOpt_eq {k : ℕ} (y : Fin (k+1)) (a : Fin k) : selfOpt y=some a ↔ y=a.castSucc := by
  induction y using Fin.lastCases <;> simp [selfOpt,Ne.symm (Fin.castSucc_ne_last a)]

def squareEdges {m n : ℕ} (f : Fin m × Fin n) : Finset (E m n) :=
  {.inl (f.1,f.2.castSucc),.inl (f.1,f.2.succ),.inr (f.1.castSucc,f.2),.inr (f.1.succ,f.2)}

theorem cellSides {m n : ℕ} (e : E m n) (f : Fin m × Fin n) :
    e∈squareEdges f ↔ side₁ e=some f ∨ side₂ e=some f := by
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨a,b⟩ <;>
    simp [squareEdges,side₁,side₂,Option.map_eq_some_iff,Prod.mk.injEq,predOpt_eq,selfOpt_eq] <;> aesop
theorem diffSides {m n : ℕ} (e : E m n) (f : Fin m × Fin n) : ¬(side₁ e=some f ∧ side₂ e=some f) := by
  have neq {k : ℕ} (u : Fin k) : u.castSucc≠u.succ := by
    intro e
    have h:=congrArg Fin.val e
    change u.val=u.val+1 at h
    omega
  rcases e with ⟨x,y⟩|⟨x,y⟩ <;> rcases f with ⟨a,b⟩ <;>
    simp [side₁,side₂,Option.map_eq_some_iff,Prod.mk.injEq,predOpt_eq,selfOpt_eq,neq] <;> aesop
end Grid2854

namespace Grid2854
noncomputable def bit (P : Prop) : ZMod 2 := by classical exact if P then 1 else 0
theorem bit_cases (P : Prop) [Decidable P] : bit P=if P then 1 else 0 := by
  by_cases h : P <;> simp [bit,h]

theorem squareEven {m n : ℕ} (f : Fin m × Fin n) (w : V m n) :
    ∑ e∈squareEdges f, bit (src e=w ∨ dst e=w)=0 := by
  classical
  rcases f with ⟨a,b⟩
  rcases w with ⟨x,y⟩
  have an : a.castSucc≠a.succ := by intro e;have h:=congrArg Fin.val e;change a.val=a.val+1 at h;omega
  have bn : b.castSucc≠b.succ := by intro e;have h:=congrArg Fin.val e;change b.val=b.val+1 at h;omega
  simp only [squareEdges]
  rw [Finset.sum_insert (by simp [an,bn]),Finset.sum_insert (by simp [an,bn]),Finset.sum_insert (by simp [an,bn]),Finset.sum_singleton]
  dsimp [src,dst]
  by_cases ax : a.castSucc=x <;> by_cases ay : a.succ=x <;> by_cases bx : b.castSucc=y <;> by_cases by' : b.succ=y
  all_goals first | exact (an (ax.trans ay.symm)).elim | exact (bn (bx.trans by'.symm)).elim |
    simp [bit,Prod.mk.injEq,ax,ay,bx,by'] <;> decide
end Grid2854

namespace Grid2854

private theorem orBit (p q : Prop) (dis : ¬(p∧q)) : bit (p∨q)=bit p+bit q := by
  by_cases a : p <;> by_cases b : q <;> simp_all [bit]

private theorem xorBit (p q : Prop) : bit (¬(p↔q))=bit p+bit q := by
  by_cases a : p <;> by_cases b : q <;> simp [bit,a,b] <;> decide

private theorem selectSide {α : Type*} [Fintype α] [DecidableEq α] (f : Finset (Option α))
    (out : none∉f) (v : Option α) : ∑ a : α,bit (some a∈f)*bit (v=some a)=bit (v∈f) := by
  classical
  cases v with
  | none => simp [bit,out]
  | some x =>
    rw [Finset.sum_eq_single x]
    · simp [bit]
    · intro a _ ne
      simp [bit,Ne.symm ne]
    · simp

theorem cutExpansion {m n : ℕ} (f : Finset (F m n)) (out : none∉f) (e : E m n) :
    bit (e∈boundary f) = ∑ a : Fin m × Fin n,bit (some a∈f)*bit (e∈squareEdges a) := by
  have mem : (e∈boundary f) ↔ ¬(side₁ e∈f ↔ side₂ e∈f) := by simp [boundary]
  rw [propext mem,xorBit,←selectSide f out (side₁ e),←selectSide f out (side₂ e),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [←mul_add,propext (cellSides e a),orBit _ _ (diffSides e a)]

theorem boundaryEven {m n : ℕ} {f : Finset (F m n)} (out : none∉f) (w : V m n) :
    Even (((boundary f).filter (fun e => src e=w ∨ dst e=w)).card) := by
  classical
  let inc (e : E m n) := bit (src e=w ∨ dst e=w)
  have recover (s : Finset (E m n)) :
      (∑ e : E m n, bit (e∈s)*inc e)=∑ e∈s,inc e := by
    simp only [bit_cases,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    simp
  apply ZMod.natCast_eq_zero_iff_even.mp
  calc
    _ = ∑ e ∈ boundary f, inc e := by simp only [inc,bit_cases,Finset.sum_boole]
    _ = _ := (recover (boundary f)).symm
    _ = ∑ e : E m n, ∑ a : Fin m × Fin n, bit (some a∈f)*(bit (e∈squareEdges a)*inc e) := by
      simp only [cutExpansion f out,Finset.sum_mul,mul_assoc]
    _ = ∑ a : Fin m × Fin n,bit (some a∈f)*(∑ e : E m n,bit (e∈squareEdges a)*inc e) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by simp only [recover,inc,squareEven,mul_zero,Finset.sum_const_zero]

end Grid2854

namespace Grid2854

theorem boundaryNonempty {m n : ℕ} {f : Finset (F m n)} (hf : f.Nonempty) (out : none∉f) :
    (boundary f).Nonempty := by
  classical
  obtain ⟨v,hv⟩ := hf
  cases v with
  | none => exact (out hv).elim
  | some ab =>
    rcases ab with ⟨a,b⟩
    let column : Finset (Fin n) := Finset.univ.filter (fun i => some (a,i)∈f)
    have non : column.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,hv⟩⟩
    let j := column.min' non
    have mem := column.min'_mem non
    have jIn : some (a,j)∈f := (Finset.mem_filter.mp mem).2
    let e : E m n := .inl (a,j.castSucc)
    have yes : side₁ e∈f := by simpa only [e,side₁,selfOpt,Fin.lastCases_castSucc,Option.map_some] using jIn
    have no : side₂ e∉f := by
      change (predOpt j.castSucc).map (fun i => (a,i))∉f
      cases eq : predOpt j.castSucc with
      | none => exact out
      | some k =>
        intro h
        have kin : k∈column := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
        have low : j≤k := column.min'_le _ kin
        have diff := congrArg Fin.val ((predOpt_eq _ _).mp eq)
        change j.val=k.val+1 at diff
        exact (show ¬j.val≤k.val by omega) low
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => no (h.mp yes)⟩⟩

end Grid2854

namespace Grid2854
theorem near_iff {m n : ℕ} (x y : V m n) :
    near x y ↔ ∃ e : E m n, (src e=x ∧ dst e=y) ∨ (src e=y ∧ dst e=x) := by
  simp only [near,step_iff]
  aesop
end Grid2854

namespace RegionEncoding
def edgePair {W : Type*} {c q : ℕ} (g : W → Fin c) (u v : Fin q → W) (e : Fin q) :=
  (min (g (u e)) (g (v e)),max (g (u e)) (g (v e)))
def phase {W : Type*} {c : ℕ} (anchor : Fin c → W) (h : W → ℤ) (p : Fin c × Fin c) :=
  (h (anchor p.2)-h (anchor p.1))%2

theorem parityEdge {W : Type*} {c q : ℕ} (g : W → Fin c) (u v : Fin q → W)
    (anchor : Fin c → W) (sectionG : ∀ z, g (anchor z)=z) (h k : W → ℤ)
    (coherent : ∀ x y, g x=g y → (h x-h y)%2=(k x-k y)%2) (e : Fin q) :
    (phase anchor h (edgePair g u v e)=phase anchor k (edgePair g u v e)) ↔
    (h (v e)-h (u e))%2=(k (v e)-k (u e))%2 := by
  have a := coherent (u e) (anchor (g (u e))) (sectionG _).symm
  have b := coherent (v e) (anchor (g (v e))) (sectionG _).symm
  rcases le_total (g (u e)) (g (v e)) with le|le
  · simp only [phase,edgePair,min_eq_left le,max_eq_right le]
    omega
  · simp only [phase,edgePair,min_eq_right le,max_eq_left le]
    omega

theorem neqParity {x y : ℤ} (h : |x-y|≤1) : x≠y ↔ (x-y)%2=1 := by
  rw [abs_le] at h
  omega

open scoped Classical in
theorem encode {W : Type*} {c q k : ℕ} (g : W → Fin c) (F : (W → ℤ) → Prop)
    (u v : Fin q → W) (tag : Fin q → Fin k) (surj : Function.Surjective g)
    (jump : ∀ h, F h → ∀ e, |h (v e)-h (u e)|≤1)
    (coherent : ∀ h h', F h → F h' → ∀ i j, g i=g j →
      (h i-h j)%2=(h' i-h' j)%2) :
    let pairs := (Finset.univ.filter (fun e => g (u e) ≠ g (v e))).image (fun e =>
      (min (g (u e)) (g (v e)), max (g (u e)) (g (v e))))
    let fits := fun (D : Finset (Fin k)) (h : W → ℤ) =>
      F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)
    ∃ code : Finset (Fin k) → Fin (1+3^pairs.card), ∀ D T,
      code D=code T → ∀ h, fits D h ↔ fits T h := by
  classical
  intro pairs fits
  let anchor := fun z => (surj z).choose
  have sectionG (z : Fin c) : g (anchor z)=z := (surj z).choose_spec
  let active (D : Finset (Fin k)) (p : Fin c × Fin c) :=
    ∃ e, tag e∈D ∧ edgePair g u v e=p
  let table (D : Finset (Fin k)) (h : W → ℤ) (p : pairs) : Option Bool :=
    if active D p.val then some (decide (phase anchor h p.val=1)) else none
  let profile (D : Finset (Fin k)) : Option (pairs → Option Bool) :=
    if w : ∃ h, fits D h then some (table D w.choose) else none
  have card : Fintype.card (Option (pairs → Option Bool))=1+3^pairs.card := by
    simp [Nat.add_comm]
  let emb := Fintype.equivFinOfCardEq card
  refine ⟨fun D => emb (profile D),?_⟩
  have forward (D T : Finset (Fin k)) (eq : profile D=profile T) (h : W → ℤ) (fh : fits D h) :
      fits T h := by
    have liveD : ∃ h, fits D h := ⟨h,fh⟩
    have liveT : ∃ h, fits T h := by
      by_contra dead
      simp only [profile,liveD,dead,↓reduceDIte] at eq
      contradiction
    have fD := liveD.choose_spec
    have fT := liveT.choose_spec
    have et : table D liveD.choose=table T liveT.choose := by
      simpa only [profile,liveD,liveT,↓reduceDIte,Option.some.injEq] using eq
    refine ⟨fh.1,?_⟩
    intro e em
    apply (neqParity (jump _ fh.1 e)).mpr
    have target := (neqParity (jump _ fT.1 e)).mp (fT.2 e em)
    by_cases same : g (u e)=g (v e)
    · rw [coherent _ _ fh.1 fT.1 _ _ same.symm]
      exact target
    let p := edgePair g u v e
    have mem : p∈pairs := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)
    let pt : pairs := ⟨p,mem⟩
    have actT : active T pt.val := ⟨e,em,rfl⟩
    have ep := congrFun et pt
    have actD : active D pt.val := by
      by_contra no
      simp [table,no,actT] at ep
    have phaseEq : phase anchor liveD.choose p=phase anchor liveT.choose p := by
      simp only [table,actD,actT,↓reduceIte,Option.some.injEq,decide_eq_decide] at ep
      change (phase anchor liveD.choose p=1 ↔ phase anchor liveT.choose p=1) at ep
      unfold phase at ep ⊢
      omega
    obtain ⟨e',inD,eq'⟩ := actD
    have sameParity : (h (v e')-h (u e'))%2=(liveD.choose (v e')-liveD.choose (u e'))%2 :=
      ((neqParity (jump _ fh.1 e')).mp (fh.2 e' inD)).trans
        ((neqParity (jump _ fD.1 e')).mp (fD.2 e' inD)).symm
    have changePhase := (parityEdge g u v anchor sectionG h liveD.choose
      (coherent _ _ fh.1 fD.1) e').mpr sameParity
    change edgePair g u v e'=p at eq'
    rw [eq'] at changePhase
    have endPhase := changePhase.trans phaseEq
    exact ((parityEdge g u v anchor sectionG h liveT.choose
      (coherent _ _ fh.1 fT.1) e).mp endPhase).trans target
  intro D T e h
  have eq := emb.injective e
  exact ⟨forward D T eq h,forward T D eq.symm h⟩
end RegionEncoding

namespace Forest
open Finset
variable {W E : Type*} [Fintype W] [DecidableEq W] [DecidableEq E] {c : ℕ}

def linked (u v : E→W) (x y : W) : Prop :=
  ∃ e, (u e=x ∧ v e=y) ∨ (u e=y ∧ v e=x)

def persistent (u v : E→W) (T : Finset E) : Prop :=
  ∀ B⊆T, B.Nonempty → ∃ w : W, (B.filter (fun e => u e=w ∨ v e=w)).card=1

theorem findEdge (u v : E→W) (g : W→Fin c)
    (conn : ∀ x y, g x=g y → Relation.ReflTransGen (fun a b => linked u v a b ∧ g a=g b) x y)
    (K : Finset W) (roots : ∀ i,∃ x∈K,g x=i) (small : K≠univ) :
    ∃ e, g (u e)=g (v e) ∧ ((u e∈K ∧ v e∉K) ∨ (v e∈K ∧ u e∉K)) := by
  by_contra! fail
  apply small
  apply eq_univ_of_forall
  intro w
  obtain ⟨x,hx,eq⟩ := roots (g w)
  have path := conn x w eq
  clear eq
  induction path with
  | refl => exact hx
  | tail h step ih =>
    obtain ⟨⟨e,ends⟩,same⟩ := step
    rcases ends with ⟨ue,ve⟩|⟨ue,ve⟩
    · subst_vars
      exact (fail e same).1 ih
    · subst_vars
      exact (fail e same.symm).2 ih

theorem grow (u v : E→W) (g : W→Fin c)
    (conn : ∀ x y, g x=g y → Relation.ReflTransGen (fun a b => linked u v a b ∧ g a=g b) x y)
    (K : Finset W) (T : Finset E) (roots : ∀ i,∃ x∈K,g x=i)
    (inside : ∀ e∈T, u e∈K ∧ v e∈K ∧ g (u e)=g (v e))
    (count : K.card=T.card+c) (tree : persistent u v T) :
    ∃ T : Finset E, Fintype.card W=T.card+c ∧ (∀ e∈T,g (u e)=g (v e)) ∧ persistent u v T := by
  classical
  by_cases full : K=univ
  · exact ⟨T,by simpa [full] using count,fun e he => (inside e he).2.2,tree⟩
  obtain ⟨e,eq,cut⟩ := findEdge u v g conn K roots full
  obtain ⟨w,out,hit,adjoin⟩ : ∃ w, w∉K ∧ (u e=w ∨ v e=w) ∧ u e∈insert w K ∧ v e∈insert w K := by
    rcases cut with ⟨hU,hV⟩|⟨hV,hU⟩
    · exact ⟨v e,hV,Or.inr rfl,mem_insert_of_mem hU,mem_insert_self ..⟩
    · exact ⟨u e,hU,Or.inl rfl,mem_insert_self ..,mem_insert_of_mem hV⟩
  have fresh : e∉T := by
    intro h
    obtain ⟨a,b,_⟩ := inside e h
    exact out (hit.elim (fun z => z ▸ a) (fun z => z ▸ b))
  have rt : ∀ i,∃ x∈insert w K,g x=i := fun i => by
    obtain ⟨x,hx,hg⟩ := roots i
    exact ⟨x,mem_insert_of_mem hx,hg⟩
  have incl : ∀ f∈insert e T,u f∈insert w K ∧ v f∈insert w K ∧ g (u f)=g (v f) := by
    intro f hf
    rcases mem_insert.mp hf with rfl|h
    · exact ⟨adjoin.1,adjoin.2,eq⟩
    · exact ⟨mem_insert_of_mem (inside f h).1,mem_insert_of_mem (inside f h).2.1,(inside f h).2.2⟩
  have growTree : persistent u v (insert e T) := by
    intro B sub ne
    by_cases he : e∈B
    · refine ⟨w,?_⟩
      have singleton : B.filter (fun f => u f=w ∨ v f=w) = {e} := by
        ext f
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hf,hw⟩
          rcases mem_insert.mp (sub hf) with rfl|ht
          · rfl
          · obtain ⟨a,b,_⟩ := inside f ht
            exact (out (hw.elim (fun z => z ▸ a) (fun z => z ▸ b))).elim
        · rintro rfl
          exact ⟨he,hit⟩
      simp [singleton]
    · apply tree B _ ne
      intro f hf
      exact (mem_insert.mp (sub hf)).resolve_left (fun z => he (z ▸ hf))
  exact grow u v g conn (insert w K) (insert e T) rt incl (by simp [out,fresh,count]; omega) growTree
termination_by Fintype.card W-K.card
decreasing_by
  have lt : K.card < Fintype.card W := by
    exact (card_lt_card (ssubset_univ_iff.mpr full))
  simp [out];omega

theorem chooseTrees (u v : E→W) (g : W→Fin c) (surj : Function.Surjective g)
    (conn : ∀ x y,g x=g y → Relation.ReflTransGen (fun a b => linked u v a b ∧ g a=g b) x y) :
    ∃ T : Finset E, Fintype.card W=T.card+c ∧ (∀ e∈T,g (u e)=g (v e)) ∧ persistent u v T := by
  classical
  let f (i : Fin c) := (surj i).choose
  have sect (i : Fin c) : g (f i)=i := (surj i).choose_spec
  let roots := univ.image f
  apply grow u v g conn roots ∅
  · exact fun i => ⟨f i,mem_image_of_mem _ (mem_univ i),sect i⟩
  · simp
  · simp [roots,card_image_of_injective _ (Function.LeftInverse.injective sect)]
  · intro B h ne; exact (ne.ne_empty (subset_empty.mp h)).elim
end Forest

namespace RegionParity
open scoped Classical in
theorem crossingEven {W E : Type*} [Fintype W] {c : ℕ} (g : W → Fin c)
    (u v : E → W) (B R : Finset E) (distinct : ∀ e∈B, u e≠v e)
    (inside : ∀ e∈B, e∉R → g (u e)=g (v e))
    (outside : ∀ e∈R, g (u e)≠g (v e))
    (boundary : ∀ w, Even (B.filter (fun e => u e=w ∨ v e=w)).card) (z : Fin c) :
    Even ((B∩R).filter (fun e => g (u e)=z ∨ g (v e)=z)).card := by
  classical
  let region := Finset.univ.filter (fun w => g w=z)
  let degree (e : E) := (if g (u e)=z then 1 else 0)+(if g (v e)=z then 1 else 0)
  have cnt (w : W) :
      (B.filter (fun e => u e=w ∨ v e=w)).card =
      ∑ e∈B, ((if u e=w then 1 else 0)+(if v e=w then 1 else 0)) := by
    calc
      _ = ∑ e∈B, if u e=w ∨ v e=w then (1:ℕ) else 0 := by simp
      _ = _ := ?_
    apply Finset.sum_congr rfl
    intro e he
    have d := distinct e he
    by_cases h : u e=w <;> by_cases k : v e=w <;> simp_all
  have total : (∑ w∈region,(B.filter (fun e => u e=w ∨ v e=w)).card)=∑ e∈B,degree e := by
    simp_rw [cnt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [degree,Finset.sum_add_distrib,region]
  have ev : Even (∑ e∈B,degree e) := by
    rw [←total]
    apply Finset.even_sum
    intro w _
    exact boundary w
  have oc := (Finset.even_sum_iff_even_card_odd degree).mp ev
  have sets : B.filter (fun e => Odd (degree e))=(B∩R).filter (fun e => g (u e)=z ∨ g (v e)=z) := by
    ext e
    by_cases hb : e∈B
    · by_cases hr : e∈R
      · have diff := outside e hr
        by_cases h : g (u e)=z <;> by_cases k : g (v e)=z <;> simp_all [degree]
      · have eq := inside e hb hr
        by_cases h : g (v e)=z <;> simp [degree,eq,h,hb,hr]
    · simp [hb]
  rwa [sets] at oc

open scoped Classical in
theorem crossingBound {W E : Type*} [Fintype W] {c : ℕ} (g : W → Fin c)
    (u v : E → W) (B R : Finset E) (distinct : ∀ e∈B, u e≠v e)
    (inside : ∀ e∈B, e∉R → g (u e)=g (v e))
    (outside : ∀ e∈R, g (u e)≠g (v e))
    (inj : Set.InjOn (fun e => (min (g (u e)) (g (v e)),max (g (u e)) (g (v e)))) ↑R)
    (boundary : ∀ w, Even (B.filter (fun e => u e=w ∨ v e=w)).card) :
    (B∩R).card=0 ∨ 3≤(B∩R).card := by
  classical
  have ev := crossingEven g u v B R distinct inside outside boundary
  by_contra! bad
  have cases' : (B∩R).card=1 ∨ (B∩R).card=2 := by omega
  rcases cases' with one|two
  · obtain ⟨e,eq⟩ := Finset.card_eq_one.mp one
    have h := ev (g (u e))
    simp [eq,Finset.filter_singleton] at h
  · obtain ⟨e,f,ne,eq⟩ := Finset.card_eq_two.mp two
    have em : e∈R := (Finset.mem_inter.mp (show e∈B∩R by rw [eq]; simp)).2
    have fm : f∈R := (Finset.mem_inter.mp (show f∈B∩R by rw [eq]; simp)).2
    have both (z : Fin c) (h : g (u e)=z ∨ g (v e)=z) : g (u f)=z ∨ g (v f)=z := by
      by_contra hn
      have ee := ev z
      simp [eq,Finset.filter_insert,Finset.filter_singleton,h,hn] at ee
    rcases both _ (Or.inl rfl) with h|h <;> rcases both _ (Or.inr rfl) with k|k
    · exact outside e em (h.symm.trans k)
    · exact ne (inj em fm (by simp [h,k]))
    · exact ne (inj em fm (by simp [h,k,min_comm,max_comm]))
    · exact outside e em (h.symm.trans k)
end RegionParity

namespace GridCount
open Finset
open scoped Classical

theorem mergeFaces {E F : Type*} [Fintype F] (l r : E → F) (M : Finset E) :
    ∃ lab : F → F, Fintype.card F ≤ (univ.image lab).card + M.card ∧
      ∀ e ∈ M, lab (l e) = lab (r e) := by
  classical
  induction M using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | @insert e M he ih =>
    obtain ⟨L, hcount, hconsistent⟩ := ih
    let A := L (l e)
    let B := L (r e)
    let join : F → F := fun x => if x = A then B else x
    let T := univ.image L
    let T' := univ.image (join ∘ L)
    have rest : T.erase A ⊆ T' := by
      intro x hx
      obtain ⟨hxa, hx⟩ := mem_erase.mp hx
      obtain ⟨y, -, hy⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨y, mem_univ _, by simp [join, hy, hxa]⟩
    have hA : A ∈ T := mem_image.mpr ⟨l e, mem_univ _, rfl⟩
    have size := card_le_card rest
    have erased := card_erase_add_one hA
    refine ⟨join ∘ L, ?_, ?_⟩
    · change Fintype.card F ≤ T'.card + (insert e M).card
      change Fintype.card F ≤ T.card + M.card at hcount
      rw [card_insert_of_notMem he]
      omega
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · change (if A = A then B else A) = (if B = A then B else B)
        simp
      · exact congrArg join (hconsistent x hx)

theorem boundaryIncidences {E F : Type*} (C : Finset E) (S : Finset F)
    (l r : E → F) :
    ∑ a ∈ S, (C.filter (fun e => ¬ (l e = a ↔ r e = a))).card ≤ 2*C.card := by
  classical
  calc
    _ = ∑ a ∈ S, ∑ e ∈ C, if ¬(l e = a ↔ r e = a) then 1 else 0 := by
      simp [card_filter]
    _ = ∑ e ∈ C, ∑ a ∈ S, if ¬(l e = a ↔ r e = a) then 1 else 0 := sum_comm
    _ ≤ ∑ _e ∈ C, 2 := by
      apply sum_le_sum
      intro e he
      rw [← card_filter]
      have h : (S.filter (fun a => ¬ (l e = a ↔ r e = a))) ⊆ {l e,r e} := by
        intro a ha
        have H := (mem_filter.mp ha).2
        by_cases p : l e = a
        · simp [p]
        · by_cases q : r e = a
          · simp [q]
          · exact False.elim (H (iff_of_false p q))
      exact (card_le_card h).trans (card_insert_le .. |>.trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

theorem sparse {E F : Type*} [Fintype E] [Fintype F]
    (l r : E → F) (outside : F) (K C : Finset E) (v c : ℕ)
    (grid : v + Fintype.card F = Fintype.card E + 2)
    (kept : v + C.card ≤ K.card + c)
    (three : ∀ U : Finset F, U.Nonempty → outside ∉ U →
      (∀ e, ¬(l e ∈ U ↔ r e ∈ U) → e ∈ K) →
      3 ≤ (C.filter (fun e => ¬(l e ∈ U ↔ r e ∈ U))).card) :
    C.card ≤ 3*c := by
  classical
  let M := univ \ K
  obtain ⟨L, sz, same⟩ := mergeFaces l r M
  let T := univ.image L
  let S := T.erase (L outside)
  have root : L outside ∈ T := mem_image.mpr ⟨outside, mem_univ _, rfl⟩
  have nS : S.card+1=T.card := card_erase_add_one root
  have low (a : F) (ha : a ∈ S) :
      3 ≤ (C.filter (fun e => ¬(L (l e) = a ↔ L (r e) = a))).card := by
    obtain ⟨hneq, hat⟩ := mem_erase.mp ha
    obtain ⟨w, _, hw⟩ := mem_image.mp hat
    let U := univ.filter fun f => L f = a
    have memU (f : F) : f ∈ U ↔ L f = a := by simp [U]
    have h₁ : U.Nonempty := ⟨w, (memU w).mpr hw⟩
    have h₂ : outside ∉ U := fun h => hneq ((memU _).mp h).symm
    have h₃ (e : E) (h : ¬(l e ∈ U ↔ r e ∈ U)) : e ∈ K := by
      by_contra hn
      have hm : e ∈ M := by simp [M, hn]
      exact h (by simp only [memU, same e hm])
    simpa only [memU] using three U h₁ h₂ h₃
  have threeS : 3*S.card ≤ 2*C.card := calc
    _ = ∑ _ ∈ S, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := (sum_le_sum low).trans (boundaryIncidences C S (L ∘ l) (L ∘ r))
  have cut : M.card + K.card = Fintype.card E := by
    simpa [M] using card_sdiff_add_card_eq_card (s := K) (t := (univ : Finset E)) (subset_univ _)
  change Fintype.card F ≤ T.card + M.card at sz
  omega

end GridCount

namespace RegionCount
open Finset
open scoped Classical

theorem selectCross {W E : Type*} {c q : ℕ} (s t : E→W) (g : W→Fin c) (u v : Fin q→W)
    (repr : ∀ j, ∃ e, (s e=u j ∧ t e=v j) ∨ (s e=v j ∧ t e=u j)) :
    let P := (univ.filter fun j => g (u j) ≠ g (v j)).image fun j =>
      (min (g (u j)) (g (v j)), max (g (u j)) (g (v j)))
    ∃ C : Finset E, C.card=P.card ∧ (∀e∈C,g (s e)≠g (t e)) ∧
      Set.InjOn (fun e => (min (g (s e)) (g (t e)),max (g (s e)) (g (t e)))) (C:Set E) := by
  classical
  intro P
  let key (e : E) := (min (g (s e)) (g (t e)),max (g (s e)) (g (t e)))
  have rep (p : P) : ∃ e, key e = p.val ∧ g (s e)≠g (t e) := by
    obtain ⟨j, hj, eq⟩ := mem_image.mp p.property
    have dif := (mem_filter.mp hj).2
    obtain ⟨e, he⟩ := repr j
    refine ⟨e,?_⟩
    rcases he with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact ⟨by simpa [key,hs,ht] using eq,by simpa [hs,ht] using dif⟩
    · exact ⟨by simpa [key,hs,ht,min_comm,max_comm] using eq,by simpa [hs,ht] using Ne.symm dif⟩
  let f := fun p : P => (rep p).choose
  have mark (p : P) : key (f p)=p.val := (rep p).choose_spec.1
  have finj : Function.Injective f := fun p p' ep => Subtype.ext (by rw [←mark p,←mark p',ep])
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · simp [card_image_of_injective _ finj]
  · intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    exact (rep p).choose_spec.2
  · intro e he d hd eq
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    obtain ⟨y, _, rfl⟩ := mem_image.mp hd
    exact congrArg f (Subtype.ext (by rw [← mark x, ← mark y]; exact eq))

end RegionCount

namespace RegionCount
open Finset
open scoped Classical
theorem pairBound {W E F : Type*} [Fintype W] [Fintype E] [Fintype F]
    {c q : ℕ}
    (s t : E→W) (l r : E→F) (o : F) (g : W→Fin c) (u v : Fin q→W)
    (repr : ∀ j, ∃ e,(s e=u j ∧ t e=v j) ∨ (s e=v j ∧ t e=u j))
    (distinct : ∀e, s e≠t e)
    (balance : Fintype.card W + Fintype.card F = Fintype.card E + 2)
    (nonempty : ∀ U : Finset F, U.Nonempty → o∉U →
      (univ.filter (fun e => ¬(l e∈U ↔ r e∈U))).Nonempty)
    (evenness : ∀ U : Finset F, o∉U → ∀ w,
      Even (((univ.filter (fun e => ¬(l e∈U ↔ r e∈U))).filter (fun e => s e=w ∨ t e=w)).card))
    (surj : Function.Surjective g)
    (conn : ∀ x y, g x=g y →
      Relation.ReflTransGen (fun a b => Forest.linked s t a b ∧ g a=g b) x y) :
    ((univ.filter fun j => g (u j)≠g (v j)).image fun j =>
      (min (g (u j)) (g (v j)), max (g (u j)) (g (v j)))).card ≤ 3*c := by
  classical
  obtain ⟨T, ht, hmono, htree⟩ := Forest.chooseTrees s t g surj conn
  obtain ⟨C, eq, unequal, inj⟩ := selectCross s t g u v repr
  rw [←eq]
  have dis : Disjoint T C := disjoint_left.mpr fun {e} et ec => unequal e ec (hmono e et)
  apply GridCount.sparse l r o (T∪C) C (Fintype.card W) c balance
  · rw [card_union_of_disjoint dis,ht]
    omega
  · intro U hU ho hK
    let B := univ.filter (fun e => ¬(l e∈U ↔ r e∈U))
    have hb (e : E) : e∈B ↔ ¬(l e∈U ↔ r e∈U) := by simp [B]
    have heven (w : W) : Even ((B.filter (fun e => s e=w ∨ t e=w)).card) := evenness U ho w
    have union (e : E) (he : e∈B) : e∈T∪C := hK e ((hb e).mp he)
    have inner (e : E) (he : e∈B) (hc : e∉C) : g (s e)=g (t e) :=
      hmono e ((mem_union.mp (union e he)).resolve_right hc)
    have cases := RegionParity.crossingBound g s t B C (fun e _ => distinct e)
      inner unequal inj heven
    have subset_not : ¬ B ⊆ T := by
      intro sub
      obtain ⟨w, one⟩ := htree B sub (nonempty U hU ho)
      have hv := heven w
      rw [one] at hv
      exact Nat.not_even_one hv
    have pos : (B ∩ C).Nonempty := by
      obtain ⟨e, eb, et⟩ := not_subset.mp subset_not
      exact ⟨e, mem_inter.mpr ⟨eb,(mem_union.mp (union e eb)).resolve_left et⟩⟩
    have hi := cases.resolve_left (Nat.ne_of_gt (card_pos.mpr pos))
    have same : B ∩ C = C.filter (fun e => ¬(l e∈U ↔ r e∈U)) := by
      ext e
      simp only [mem_inter,mem_filter,hb]
      exact and_comm
    rw [same] at hi
    exact hi
end RegionCount
end PEqualNP.Outside.L_lib_2854

open PEqualNP.Outside.L_lib_2854

theorem PEqualNP.Outside.L_lib_2854 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ c m n q k : ℕ, 0 < c →
  let W := Fin (m+1) × Fin (n+1)
  let step := fun (i j : W) =>
    (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
  let near := fun (i j : W) => step i j ∨ step j i
  ∀ (g : W → Fin c) (F : (W → ℤ) → Prop) (u v : Fin q → W) (tag : Fin q → Fin k),
    Function.Surjective g →
    (∀ i j, g i = g j →
      Relation.ReflTransGen (fun x y => near x y ∧ g x = g i ∧ g y = g i) i j) →
    (∀ e, near (u e) (v e)) →
    (∀ h, F h → ∀ e, |h (v e)-h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h i-h j) % 2 = (h' i-h' j) % 2) →
    let pairs := (Finset.univ.filter (fun e => g (u e) ≠ g (v e))).image (fun e =>
      (min (g (u e)) (g (v e)), max (g (u e)) (g (v e))))
    let fits := fun (D : Finset (Fin k)) (h : W → ℤ) =>
      F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)
    pairs.card ≤ 3*c ∧
      ∃ code : Finset (Fin k) → Fin (1+3^pairs.card), ∀ D T,
        code D = code T → ∀ h, fits D h ↔ fits T h) := by
  intro c m n q k _ W step near g F u v tag surj fiber adj jump coherent pairs fits
  classical
  let canonical := (Finset.univ.filter (fun e => g (u e)≠g (v e))).image
    (fun e => (min (g (u e)) (g (v e)),max (g (u e)) (g (v e))))
  have eq : pairs=canonical := by ext x; simp [pairs,canonical]
  rw [eq]
  let src := @PEqualNP.Outside.L_lib_2854.Grid2854.src m n
  let dst := @PEqualNP.Outside.L_lib_2854.Grid2854.dst m n
  constructor
  · apply PEqualNP.Outside.L_lib_2854.RegionCount.pairBound src dst
      (@PEqualNP.Outside.L_lib_2854.Grid2854.side₁ m n) (@PEqualNP.Outside.L_lib_2854.Grid2854.side₂ m n)
      none g u v
    · exact fun j => (PEqualNP.Outside.L_lib_2854.Grid2854.near_iff _ _).mp (adj j)
    · exact PEqualNP.Outside.L_lib_2854.Grid2854.src_ne_dst
    · exact PEqualNP.Outside.L_lib_2854.Grid2854.cardBalance m n
    · intro U hn ho
      convert! PEqualNP.Outside.L_lib_2854.Grid2854.boundaryNonempty hn ho using 1
      ext e
      simp [PEqualNP.Outside.L_lib_2854.Grid2854.boundary]
    · intro U ho w
      convert! PEqualNP.Outside.L_lib_2854.Grid2854.boundaryEven ho w using 2
      ext e
      simp [PEqualNP.Outside.L_lib_2854.Grid2854.boundary,src,dst]
    · exact surj
    · intro x y hxy
      have chain := fiber x y hxy
      induction chain with
      | refl => exact .refl
      | tail _ h ih => exact (ih h.2.1.symm).tail ⟨(PEqualNP.Outside.L_lib_2854.Grid2854.near_iff _ _).mp h.1,h.2.1.trans h.2.2.symm⟩
  · exact PEqualNP.Outside.L_lib_2854.RegionEncoding.encode g F u v tag surj jump coherent

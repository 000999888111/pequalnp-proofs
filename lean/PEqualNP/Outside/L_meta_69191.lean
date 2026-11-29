import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69191
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem len (gs : List Gate) (x : List Bool) : (gs.foldl stp x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, stp, ih]; omega

theorem getD_snoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false = if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (gs.foldl stp x).getD i false = true → (gs.foldl stp y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton gs g ih =>
    have ih := ih fun g' h => hg g' (by simp [h])
    intro i
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
    rw [getD_snoc, getD_snoc, len, len, hl]
    split_ifs
    · exact ih i
    · rcases hg g (by simp) with h | h
      · simp only [h, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
        exact fun hh a ha => ih a (hh a ha)
      · simp only [h, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
        exact fun ⟨a, ha, hh⟩ => ⟨a, ha, ih a hh⟩
    · simp


theorem oe {n m : ℕ} (u : Fin n) (v : Fin m) (w : ℕ) :
    (oneEach u v).getD w false = true ↔ (w = u.val ∨ w = n + v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

abbrev Sig := BitVec 8
def val (s : List Sig) (i : ℕ) := s.getD i 0
def andOp : GateOp → Bool
  | .and => true
  | _ => false
def comb (op : GateOp) (a b : Sig) : Sig := if andOp op then a &&& b else a ||| b
def calcG (s : List Sig) (g : Gate) : Sig :=
  match g.inputs with
  | [] => if andOp g.op then 255 else 0
  | [a] => val s a
  | a::b::_ => comb g.op (val s a) (val s b)
def advance (s : List Sig) (g : Gate) := s++[calcG s g]
def fixed (v : Sig) : Bool := v==0 || v==255
def pay (s : List Sig) (g : Gate) : Bool :=
  match g.inputs with
  | a::b::_ => !(fixed (val s a)) && !(fixed (val s b))
  | _ => false
def payments : List Sig → List Gate → ℕ
  | _, [] => 0
  | s, g::gs => (if pay s g then 1 else 0) + payments (advance s g) gs
theorem combFixed (op : GateOp) (a b : Sig) (ha : fixed a) (hb : fixed b) :
    fixed (comb op a b) := by
  simp [fixed] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> cases h : andOp op <;> simp [comb,h,fixed]
theorem getOld (s : List Sig) (g : Gate) (i : ℕ) (h : i≠s.length) :
    val (advance s g) i = val s i := by
  unfold val advance
  by_cases hi : i<s.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
  · have h₁ : s.length ≤ i := by omega
    have h₂ : (s++[calcG s g]).length ≤ i := by simp;omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h₁,List.getElem?_eq_none h₂]
theorem getNew (s : List Sig) (g : Gate) :
    val (advance s g) s.length = calcG s g := by simp [val,advance,List.getD_eq_getElem?_getD]
def cold (s : List Sig) (R : Finset ℕ) := R.filter (fun i => fixed (val s i))
def pull (n : ℕ) (g : Gate) (R : Finset ℕ) : Finset ℕ :=
  if n∈R then R.erase n ∪ g.inputs.toFinset else R
theorem coldNew (s : List Sig) (g : Gate) (R : Finset ℕ) :
    cold s (R.erase s.length) = (cold (advance s g) R).erase s.length := by
  ext i
  by_cases h : i=s.length
  · subst i; simp [cold]
  · simp [cold,h,getOld s g i h,and_assoc,and_left_comm,and_comm]
theorem coldCost (s : List Sig) (g : Gate) (R : Finset ℕ) (arity : g.inputs.length ≤ 2) :
    (cold s (pull s.length g R)).card + (if pay s g then 1 else 0)
       ≤  (cold (advance s g) R).card + 1 := by
  by_cases h : s.length∈R
  · rw [pull,if_pos h]
    have un : cold s (R.erase s.length ∪ g.inputs.toFinset) =
        cold s (R.erase s.length) ∪ cold s g.inputs.toFinset := Finset.filter_union _ _ _
    rw [un,coldNew s g R]
    have bound := Finset.card_union_le ((cold (advance s g) R).erase s.length) (cold s g.inputs.toFinset)
    have le := Finset.card_le_card (Finset.erase_subset s.length (cold (advance s g) R))
    suffices v : (cold s g.inputs.toFinset).card + (if pay s g then 1 else 0)  ≤  1 ∨
        ((cold s g.inputs.toFinset).card  ≤  2 ∧ pay s g=false ∧ fixed (calcG s g)) by
      rcases v with v|⟨v,p,c⟩
      · omega
      · have cm : s.length∈cold (advance s g) R := by simp [cold,getNew,h,c]
        have drop := Finset.card_erase_add_one cm
        rw [p];simp only [Bool.false_eq_true,if_false];omega
    rcases g with ⟨op,ins⟩
    cases ins with
    | nil => left; simp [cold,pay]
    | cons a tail =>
      cases tail with
      | nil => left; simp [cold,pay]; exact (Finset.card_filter_le _ _).trans (by simp)
      | cons b tail =>
        cases tail with
        | cons x xs => simp at arity
        | nil =>
          by_cases aC : fixed (val s a)
          · by_cases bC : fixed (val s b)
            · right
              refine ⟨?_,by simp [pay,aC],combFixed op _ _ aC bC⟩
              exact (Finset.card_filter_le _ _).trans (by simp; exact Finset.card_insert_le _ _)
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
          · by_cases bC : fixed (val s b)
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
            · left; simp [cold,pay,aC,bC,Finset.filter_insert,Finset.filter_singleton]
  · have e : cold s R = cold (advance s g) R := by
      ext i
      by_cases hi : i=s.length
      · subst i; simp [cold,h]
      · simp [cold,getOld s g i hi]
    rw [pull,if_neg h,e];split <;> omega

theorem aLen (gs : List Gate) (s : List Sig) : (gs.foldl advance s).length = s.length+gs.length := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons,ih,advance];omega
theorem paySnoc (gs : List Gate) (s : List Sig) (g : Gate) :
    payments s (gs++[g])=payments s gs+(if pay (gs.foldl advance s) g then 1 else 0) := by
  induction gs generalizing s with
  | nil => simp [payments] <;> rfl
  | cons a gs ih => simp [payments,List.foldl_cons,ih,Nat.add_assoc] <;> rfl

theorem costCone (s : List Sig) (gs : List Gate) (hg : ∀ g∈gs, g.inputs.length ≤ 2) (R : Finset ℕ) :
    ∃ S : Finset ℕ, (cold s S).card+payments s gs ≤ (cold (gs.foldl advance s) R).card+gs.length ∧
      ∀ (x y : List Bool), x.length=s.length → y.length=s.length →
      (∀ i∈S, x.getD i false=y.getD i false) →
      ∀ w∈R, (gs.foldl stp x).getD w false=(gs.foldl stp y).getD w false := by
  induction gs using List.reverseRecOn generalizing R with
  | nil => exact ⟨R,by simp [payments],fun _ _ _ _ h => h⟩
  | append_singleton gs g ih =>
    let bank := gs.foldl advance s
    let t := s.length+gs.length
    have hl : bank.length=t := aLen gs s
    let R0 := pull t g R
    obtain ⟨S,hcount,heq⟩ := ih (fun a ha => hg a (by simp [ha])) R0
    refine ⟨S,?_,?_⟩
    · have hc := coldCost bank g R (hg g (by simp))
      rw [hl] at hc
      change (cold s S).card+payments s gs ≤ (cold bank R0).card+gs.length at hcount
      change (cold bank R0).card+_ ≤ _ at hc
      rw [paySnoc]
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil]
      change (cold s S).card+(payments s gs+_) ≤ (cold (advance bank g) R).card+_
      change _+(if pay bank g then 1 else 0) ≤ _ at hc
      change (cold s S).card+(payments s gs+(if pay bank g then 1 else 0)) ≤ _ 
      omega
    · intro x y hx hy hxy w hw
      have e := heq x y hx hy hxy
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,stp]
      rw [getD_snoc,getD_snoc,len,len,hx,hy]
      split_ifs with h1 h3
      · exact e w (by simp only [R0,pull];split_ifs <;> simp_all [t] <;> omega)
      · have ht : t∈R := by simpa [t] using h3 ▸ hw
        congr 1
        exact List.map_congr_left fun i hi => e i (by simp [R0,pull,ht,hi])
      · rfl

def goalSig : Sig := 208
def safe : ℕ → List Sig → Bool
  | 0, b => !(b.contains goalSig)
  | k+1,b => !(b.contains goalSig) && b.all (fun a => b.all (fun c =>
      if fixed a || fixed c then true else safe k ((a &&& c)::b) && safe k ((a ||| c)::b)))
def base : List Sig := [0,255,49,194,84,168]
set_option maxHeartbeats 4000000 in
theorem finiteCheck : safe 3 base = true := by decide +kernel
theorem cleanBank {k : ℕ} {b : List Sig} (h : safe k b) : goalSig ∉ b := by
  cases k with
  | zero => simpa [safe] using h
  | succ k => exact (by simpa [safe] using h : goalSig ∉ b ∧ _).1
theorem takeStep {k : ℕ} {b : List Sig} (h : safe (k+1) b) {a c : Sig}
    (ha : a∈b) (hc : c∈b) (na : fixed a=false) (nc : fixed c=false) (op : GateOp) :
    safe k ((comb op a c)::b) := by
  simp only [safe,Bool.and_eq_true,List.all_eq_true] at h
  have w := h.2 a ha c hc
  simp [na,nc] at w
  cases hop : andOp op <;> simp [comb,hop,w]
theorem val_new_mem (s b : List Sig) (g : Gate) (h₀ : (0:Sig)∈b) (h₁ : (255:Sig)∈b)
    (hs : ∀ i, val s i∈b) (hp : pay s g=false) : calcG s g∈b := by
  have z : (0#8) ∈ b := h₀
  have o : (255#8) ∈ b := h₁
  have ta (x : Sig) : 255#8 &&& x = x := BitVec.allOnes_and
  have atp (x : Sig) : x &&& 255#8 = x := BitVec.and_allOnes
  have toP (x : Sig) : 255#8 ||| x = 255#8 := BitVec.allOnes_or
  have ot (x : Sig) : x ||| 255#8 = 255#8 := BitVec.or_allOnes
  rcases g with ⟨op,inputs⟩
  cases inputs with
  | nil => cases h : andOp op <;> simp [calcG,h,z,o]
  | cons a tl =>
    cases tl with
    | nil => exact hs a
    | cons c tl =>
      change comb op (val s a) (val s c)∈b
      simp [pay] at hp
      by_cases aC : fixed (val s a)
      · simp [fixed] at aC
        rcases aC with aa|aa <;> cases hop : andOp op <;> simp [comb,aa,hop,hs,z,o,ta,atp,toP,ot]
      · have cC : fixed (val s c) := by
          by_contra h
          simp [pay,aC,h] at hp
        simp [fixed] at cC
        rcases cC with cc|cc <;> cases hop : andOp op <;> simp [comb,cc,hop,hs,z,o,ta,atp,toP,ot]
theorem runSafe (gs : List Gate) (s b : List Sig) (k : ℕ) (h : safe k b)
    (h₀ : (0:Sig)∈b) (h₁ : (255:Sig)∈b) (hs : ∀ i, val s i∈b)
    (hk : payments s gs ≤ k) : ∀ i, val (gs.foldl advance s) i ≠ goalSig := by
  induction gs generalizing s b k with
  | nil =>
    intro i e
    exact cleanBank h (e ▸ hs i)
  | cons g gs ih =>
    simp only [List.foldl_cons]
    by_cases hp : pay s g
    · cases k with
      | zero => simp [payments,hp] at hk
      | succ k =>
        let v := calcG s g
        apply ih (advance s g) (v::b) k
        · rcases g with ⟨op,inputs⟩
          cases inputs with
          | nil => simp [pay] at hp
          | cons a tl =>
            cases tl with
            | nil => simp [pay] at hp
            | cons c tl =>
              simp [pay] at hp
              exact takeStep h (hs a) (hs c) hp.1 hp.2 op
        · exact List.mem_cons_of_mem _ h₀
        · exact List.mem_cons_of_mem _ h₁
        · intro i
          by_cases e : i=s.length
          · subst i; simp [getNew,v]
          · simp [getOld _ _ _ e,hs]
        · simp [payments,hp] at hk;omega
    · apply ih (advance s g) b k h h₀ h₁
      · intro i
        by_cases e : i=s.length
        · subst i;rw [getNew];exact val_new_mem _ _ _ h₀ h₁ hs (by simpa using hp)
        · rw [getOld _ _ _ e];exact hs i
      · simpa [payments,hp] using hk

def atBit (p : Fin 8) (v : Sig) := v.getLsbD p.val
theorem atZero (p : Fin 8) : atBit p 0=false := by simp [atBit]
theorem atTop (p : Fin 8) : atBit p 255=true := by
  revert p; decide +kernel
theorem readBit (p : Fin 8) (s : List Sig) (i : ℕ) :
    (s.map (atBit p)).getD i false = atBit p (val s i) := by
  simpa only [atZero,val] using List.getD_map s (0:Sig) (n:=i) (atBit p)
theorem mapAdvance (p : Fin 8) (s : List Sig) (g : Gate)
    (op : g.op=.and ∨ g.op=.or) (ar : g.inputs.length ≤ 2) :
    (advance s g).map (atBit p) = stp (s.map (atBit p)) g := by
  simp only [advance,stp,List.map_append,List.map_cons,List.map_nil]
  apply congrArg (fun v => (s.map (atBit p))++[v])
  rcases g with ⟨op,ins⟩
  cases ins with
  | nil => rcases op with rfl|rfl <;> first | exact atTop p | exact atZero p
  | cons a tl =>
    cases tl with
    | nil =>
      rcases op with rfl|rfl <;> simp only [List.map_cons,List.map_nil,readBit] <;> simp [calcG,GateOp.eval]
    | cons b tl =>
      cases tl with
      | nil => rcases op with rfl|rfl <;> simp only [List.map_cons,List.map_nil,readBit] <;> simp [calcG,comb,andOp,GateOp.eval,atBit]
      | cons c cs => simp at ar
theorem mapRun (p : Fin 8) (s : List Sig) (gs : List Gate)
    (good : ∀ g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length ≤ 2) :
    (gs.foldl advance s).map (atBit p)=gs.foldl stp (s.map (atBit p)) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih (advance s g) (by intro a ha; exact good a (by simp [ha]))]
    have h:=good g (by simp)
    rw [mapAdvance p s g h.1 h.2]
def seed : List Sig := [49,0,194,0,0,0,168,0,0,0,0,84]
def inp (p : Fin 8) := seed.map (atBit p)
def tab (u v : Fin 6) := (8632014112 : Nat).testBit (6*u.val+v.val)
def uIdx : Fin 8 → Fin 6 := ![0,2,1,0,0,0,2,2]
def vIdx : Fin 8 → Fin 6 := ![0,1,5,0,5,0,5,0]
theorem profiles : ∀ p, tab (uIdx p) (vIdx p)=atBit p goalSig := by decide +kernel
theorem pairEq : ∀ p : Fin 8, 4 ≤ p.val → inp p=oneEach (uIdx p) (vIdx p) := by decide +kernel
theorem extendsProfile : ∀ (p : Fin 8) (i : Fin 12), (inp p).getD i.val false=true →
    (oneEach (uIdx p) (vIdx p)).getD i.val false=true := by decide +kernel
theorem semantics (C : Circuit) (h : Monotone2 C) (rep : Represents tab C) :
    val (C.gates.foldl advance seed) C.output = goalSig := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let p : Fin 8 := ⟨i,hi⟩
  change atBit p _ = atBit p goalSig
  rw [←readBit,mapRun p seed C.gates (by intro g hg; exact h g hg)]
  change C.eval (inp p)=atBit p goalSig
  by_cases big : 4 ≤ p.val
  · rw [pairEq p big,rep,profiles]
  · have z : atBit p goalSig=false := (by decide +kernel : ∀ q : Fin 8, q.val<4 → atBit q goalSig=false) p (by omega)
    rw [z]
    apply Bool.eq_false_iff.mpr
    intro yes
    have le := mono C.gates (fun g hg => (h g hg).1) (inp p) (oneEach (uIdx p) (vIdx p))
            (by simp [inp,seed,oneEach]) (by
              intro j v
              by_cases hj : j<12
              · exact extendsProfile p ⟨j,hj⟩ v
              · have o : (inp p).length ≤ j := by simpa [inp,seed] using Nat.le_of_not_gt hj
                simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none o] at v) C.output yes
    change C.eval (oneEach (uIdx p) (vIdx p))=true at le
    rw [rep,profiles,z] at le
    contradiction

def rawOutside : Finset (Fin 12) := ([1,3,4,5,7,8,9,10] : List (Fin 12)).toFinset
theorem forces : ∀ k∈rawOutside, ∃ u v u' v' : Fin 6, tab u v=true ∧ tab u' v'=false ∧
    (u.val=k.val ∨ u=u') ∧ (6+v.val=k.val ∨ v=v') := by decide +kernel
theorem outsideFixed : ∀ k∈rawOutside, fixed (val seed k.val)=true := by decide +kernel
theorem impossible (C : Circuit) (hM : Monotone2 C) (hR : Represents tab C) (small : C.size ≤ 11) : False := by
  let emb : Fin 12 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
  let K := rawOutside.map emb
  have hK : ∀ k∈K, ∃ u v u' v' : Fin 6, tab u v=true ∧ tab u' v'=false ∧
      (u.val=k ∨ u=u') ∧ (6+v.val=k ∨ v=v') := by
    intro k hk
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hk
    exact forces x hx
  obtain ⟨R',hc,hR'⟩:=costCone seed C.gates (fun g hg => (hM g hg).2) {C.output}
  have hsub : K ⊆ R' := by
    intro k hk
    by_contra hk'
    obtain ⟨u, v, u', v', h1, h2, h3, h4⟩ := hK k hk
    have e1 := hR u v
    have e2 := hR u' v'
    have hx : (oneEach u v).length = seed.length := by simp [oneEach,seed]
    have hyD : ∀ i, ((oneEach u v).set k false).getD i false =
        if i = k then false else (oneEach u v).getD i false := by
      intro i
      rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
      by_cases h : k = i
      · subst h; simp only [ite_true]; split_ifs <;> rfl
      · simp [h, Ne.symm h]
    have eq := hR' (oneEach u v) ((oneEach u v).set k false) hx (by simp [hx])
      (fun i hi => by
        rw [hyD]; split_ifs with h
        · exact absurd (h ▸ hi) hk'
        · rfl) _ (Finset.mem_singleton_self _)
    have := mono C.gates (fun g hg => by simpa using (hM g hg).1) ((oneEach u v).set k false)
      (oneEach u' v') (by simp [oneEach]) (fun i hi => by
        rw [hyD] at hi
        split_ifs at hi with h
        rw [oe] at hi ⊢
        rcases hi with rfl | rfl
        · rcases h3 with h3 | rfl
          · exact absurd h3 h
          · exact Or.inl rfl
        · rcases h4 with h4 | rfl
          · exact absurd h4 h
          · exact Or.inr rfl) C.output
    simp only [Circuit.eval, Circuit.wires] at e1 e2
    change (C.gates.foldl stp _).getD _ _ = _ at e1 e2
    rw [e1, h1] at eq
    rw [e2, h2] at this
    exact absurd (this eq.symm) (by simp)

  have incl : K ⊆ cold seed R' := by
    intro k hk
    have hr := hsub hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hk
    exact Finset.mem_filter.mpr ⟨hr,outsideFixed x hx⟩
  have kr := Finset.card_le_card incl
  have kc : K.card=8 := by rw [Finset.card_map];decide +kernel
  have sig := semantics C hM hR
  have finalEmpty : cold (C.gates.foldl advance seed) {C.output}=∅ := by
    ext x
    simp only [cold,Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
    rintro rfl
    rw [sig]
    decide +kernel
  rw [finalEmpty,Finset.card_empty,zero_add] at hc
  change C.gates.length ≤ 11 at small
  have budget : payments seed C.gates ≤ 3 := by omega
  have hs : ∀ i, val seed i∈base := by
    intro i
    by_cases hi : i<12
    · exact (by decide +kernel : ∀ j : Fin 12, val seed j.val∈base) ⟨i,hi⟩
    · have far : seed.length ≤ i := by simpa [seed] using Nat.le_of_not_gt hi
      simp [val,List.getD_eq_getElem?_getD,List.getElem?_eq_none far,base]
  exact runSafe C.gates seed base 3 finiteCheck (by decide) (by decide) hs budget C.output sig

end PEqualNP.Outside.L_meta_69191

open PEqualNP.Outside.L_meta_69191 in
theorem PEqualNP.Outside.L_meta_69191 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8632014112 (6 * i.val + j.val)) C)) := by
  rintro ⟨C,h,_,small,rep⟩
  exact impossible C h rep small

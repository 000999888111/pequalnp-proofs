import PEqualNP.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_2010

inductive K where
  | leaf | free | ban (c : Fin 3)
  deriving DecidableEq

structure G (V E : Type) where
  s : E → V
  t : E → V
  k : V → K
  root : V

def cnt {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] := (Finset.univ.filter p).card

theorem cnt_congr {A : Type} [Fintype A] {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ a, p a ↔ q a) : cnt p = cnt q := by
  unfold cnt; congr 1; ext a; simp [h]

theorem cnt_sum {A B : Type} [Fintype A] [Fintype B] (p : A ⊕ B → Prop) [DecidablePred p] :
    cnt p = cnt (fun a => p (.inl a)) + cnt (fun b => p (.inr b)) := by
  unfold cnt; rw [← Finset.card_disjSum]; congr 1; ext (a|b) <;> simp

def deg {V E} [Fintype E] [DecidableEq V] (g : G V E) (v : V) := cnt fun e => g.s e = v ∨ g.t e = v

def Coloring {V E} (g : G V E) (x f : V → Fin 3) :=
  (∀ v, g.k v = .leaf → f v = x v) ∧ (∀ v, g.k v ≠ .ban (f v)) ∧ ∀ e, f (g.s e) ≠ f (g.t e)

structure OK {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (g : G V E) (r : Nat) : Prop where
  rootLeaf : g.k g.root = .leaf
  leaves : cnt (fun v => g.k v = .leaf) = r+2
  frees : cnt (fun v => g.k v = .free) = r
  verts : Fintype.card V = 6*r+5
  edges : Fintype.card E = 6*r+4
  degrees : ∀ v, deg g v = (if g.k v = .leaf then 1 else if g.k v = .free then 3 else 2)
  loops : ∀ e, g.s e ≠ g.t e
  conn : ∀ p : V → Bool, (∀ e, p (g.s e) = p (g.t e)) → ∀ v, p v = p g.root
  semantics : ∀ x, (∃ f, Coloring g x f) ↔ ∃ v, g.k v = .leaf ∧ x v ≠ 0

def base : G (Fin 5) (Fin 4) := ⟨Fin.castSucc, Fin.succ, ![.leaf,.ban 2,.ban 0,.ban 1,.leaf], 0⟩

theorem base_ok : OK base 0 := by
  constructor
  all_goals first | decide +kernel | unfold Coloring; decide +kernel

def tipS : Fin 6 → Option (Fin 6) := ![none,some 0,some 1,none,some 3,some 4]
def tipT : Fin 6 → Fin 6 := id
def tipK : Fin 6 → K := ![.ban 0,.ban 1,.leaf,.ban 0,.ban 2,.leaf]

def grow {V E} [DecidableEq V] (g : G V E) : G (V ⊕ Fin 6) (E ⊕ Fin 6) where
  s := Sum.elim (fun e => .inl (g.s e)) (fun e => (tipS e).elim (.inl g.root) Sum.inr)
  t := Sum.elim (fun e => .inl (g.t e)) (fun e => .inr (tipT e))
  k := Sum.elim (fun v => if v = g.root then .free else g.k v) tipK
  root := .inr 2

def Tip (c a b : Fin 3) (f : Fin 6 → Fin 3) :=
  f 2 = a ∧ f 5 = b ∧ (∀ i, tipK i ≠ .ban (f i)) ∧ ∀ i, (tipS i).elim c f ≠ f (tipT i)

theorem tip_spec : ∀ c a b, (∃ f, Tip c a b f) ↔ (c ≠ 1 ∨ a ≠ 0) ∧ (c ≠ 2 ∨ b ≠ 0) := by
  unfold Tip; decide +kernel

theorem tip_leaf : ∀ i, tipK i = .leaf ↔ i = 2 ∨ i = 5 := by decide +kernel

theorem tip_conn : ∀ (c : Bool) (f : Fin 6 → Bool), (∀ i, (tipS i).elim c f = f (tipT i)) → ∀ i, f i = c := by decide +kernel

section
variable {V E : Type} [DecidableEq V] (g : G V E)

theorem eval_tip {A : Type} (f : V ⊕ Fin 6 → A) (i : Fin 6) : f ((grow g).s (.inr i)) = (tipS i).elim (f (.inl g.root)) (fun j => f (.inr j)) := by
  change f ((tipS i).elim _ _) = _; cases tipS i <;> rfl

theorem splitCol (h : g.k g.root = .leaf) (x : V ⊕ Fin 6 → Fin 3) :
    (∃ f, Coloring (grow g) x f) ↔ ∃ c, (∃ f, Coloring g (Function.update (fun v => x (.inl v)) g.root c) f) ∧ ∃ t, Tip c (x (.inr 2)) (x (.inr 5)) t := by
  constructor
  · rintro ⟨f, L, B, D⟩
    refine ⟨f (.inl g.root), ⟨fun v => f (.inl v), ?_, ?_, fun e => D (.inl e)⟩, fun i => f (.inr i), L (.inr 2) rfl, L (.inr 5) rfl, fun i => B (.inr i), ?_⟩
    · intro v hv; by_cases eq : v = g.root
      · subst v; simp
      · rw [Function.update_of_ne eq]; exact L (.inl v) (by simp [grow,eq,hv])
    · intro v; by_cases eq : v = g.root
      · subst v; simp [h]
      · simpa [grow,eq] using B (.inl v)
    · intro i; have d := D (.inr i); rw [eval_tip g f i] at d; exact d
  · rintro ⟨c, ⟨f,L,B,D⟩, t, t2,t5,tB,tD⟩
    have hr : f g.root = c := by simpa using L _ h
    refine ⟨Sum.elim f t, ?_, ?_, ?_⟩
    · rintro (v|i) hv
      · by_cases eq : v = g.root
        · simp [grow,eq] at hv
        · simpa [eq] using L v (by simpa [grow,eq] using hv)
      · rcases (tip_leaf i).mp hv with rfl|rfl <;> assumption
    · rintro (v|i)
      · by_cases eq : v = g.root <;> simp [grow,eq,B]
      · exact tB i
    · rintro (e|i)
      · exact D e
      · rw [eval_tip g (Sum.elim f t) i]; change (tipS i).elim (f g.root) t ≠ t (tipT i); rw [hr]; exact tD i

theorem choose_color : ∀ a b : Fin 3, ∀ P : Bool,
    (∃ c : Fin 3, (c ≠ 0 ∨ P = true) ∧ (c ≠ 1 ∨ a ≠ 0) ∧ (c ≠ 2 ∨ b ≠ 0)) ↔ P = true ∨ a ≠ 0 ∨ b ≠ 0 := by decide +kernel

variable [Fintype V] [Fintype E] {r : Nat}

theorem grow_sem (H : OK g r) (x : V ⊕ Fin 6 → Fin 3) :
    (∃ f, Coloring (grow g) x f) ↔ ∃ v, (grow g).k v = .leaf ∧ x v ≠ 0 := by
  classical
  let P := ∃ v, v ≠ g.root ∧ g.k v = .leaf ∧ x (.inl v) ≠ 0
  have old (c : Fin 3) : (∃ v, g.k v = .leaf ∧ Function.update (fun v => x (.inl v)) g.root c v ≠ 0) ↔ c ≠ 0 ∨ P := by
    constructor
    · rintro ⟨v,hv,hn⟩; by_cases eq : v = g.root
      · subst v; exact Or.inl (by simpa using hn)
      · exact Or.inr ⟨v,eq,hv,by simpa [eq] using hn⟩
    · rintro (hc|⟨v,eq,hv,hn⟩)
      · exact ⟨_,H.rootLeaf,by simpa using hc⟩
      · exact ⟨v,hv,by simpa [eq] using hn⟩
  simp_rw [splitCol g H.rootLeaf, H.semantics, old, tip_spec]
  have ch := choose_color (x (.inr 2)) (x (.inr 5)) (decide P)
  simp only [decide_eq_true_eq] at ch
  rw [ch]; constructor
  · rintro (⟨v,eq,hv,hn⟩|hn|hn)
    · exact ⟨.inl v,by simp [grow,eq,hv],hn⟩
    · exact ⟨.inr 2,rfl,hn⟩
    · exact ⟨.inr 5,rfl,hn⟩
  · rintro ⟨v,hv,hn⟩; cases v with
    | inl v =>
      by_cases eq : v = g.root
      · simp [grow,eq] at hv
      · exact Or.inl ⟨v,eq,by simpa [grow,eq] using hv,hn⟩
    | inr i => rcases (tip_leaf i).mp hv with rfl|rfl <;> tauto

theorem grow_ok (H : OK g r) : OK (grow g) (r+1) := by
  have hl := H.leaves
  have hf := H.frees
  have hr := H.rootLeaf
  let L := Finset.univ.filter fun v => g.k v = .leaf
  let F := Finset.univ.filter fun v => g.k v = .free
  have mem : g.root ∈ L := by simp [L,hr]
  have nmem : g.root ∉ F := by simp [F,hr]
  constructor
  · rfl
  · rw [cnt_sum]; have A : (Finset.univ.filter (fun v => (grow g).k (.inl v) = .leaf)) = L.erase g.root := by
      ext v; simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,L]; by_cases eq : v = g.root <;> simp [eq,grow]
    have B : cnt (fun i => tipK i = .leaf) = 2 := by decide +kernel
    change (Finset.univ.filter _).card + cnt (fun i => tipK i = .leaf) = _
    rw [A,Finset.card_erase_of_mem mem,B]; change cnt _ - 1 + 2 = _; omega
  · rw [cnt_sum]; have A : (Finset.univ.filter (fun v => (grow g).k (.inl v) = .free)) = insert g.root F := by
      ext v; by_cases eq : v = g.root <;> simp [eq,grow,F]
    have B : cnt (fun i => tipK i = .free) = 0 := by decide +kernel
    change (Finset.univ.filter _).card + cnt (fun i => tipK i = .free) = _
    rw [A,Finset.card_insert_of_notMem nmem,B]; change cnt _ + 1 + 0 = _; omega
  · simp [H.verts]; omega
  · simp [H.edges]; omega
  · rintro (v|i)
    · unfold deg; rw [cnt_sum]
      have left : cnt (fun e => (grow g).s (.inl e) = .inl v ∨ (grow g).t (.inl e) = .inl v) = deg g v := cnt_congr (fun e => by simp [grow])
      rw [left,H.degrees]; by_cases eq : v = g.root
      · subst v; have aux := cnt_congr (p := fun e => (grow g).s (.inr e) = .inl g.root ∨ (grow g).t (.inr e) = .inl g.root) (q := fun e => tipS e = none) (fun e => by simp [grow]; cases tipS e <;> simp)
        have n : cnt (fun e => tipS e = none) = 2 := by decide +kernel
        rw [aux,n]; simp [grow,hr]
      · have aux := cnt_congr (p := fun e => (grow g).s (.inr e) = .inl v ∨ (grow g).t (.inr e) = .inl v) (q := fun _ => False) (fun e => by simp [grow]; cases tipS e <;> simp [Ne.symm eq])
        rw [aux]; simp [cnt,grow,eq]
    · unfold deg; rw [cnt_sum]
      have left := cnt_congr (p := fun e => (grow g).s (.inl e) = .inr i ∨ (grow g).t (.inl e) = .inr i) (q := fun _ => False) (fun _ => by simp [grow])
      have right := cnt_congr (p := fun e => (grow g).s (.inr e) = .inr i ∨ (grow g).t (.inr e) = .inr i) (q := fun e => tipS e = some i ∨ tipT e = i) (fun e => by simp [grow]; cases tipS e <;> simp)
      have num : ∀ i : Fin 6, cnt (fun e => tipS e = some i ∨ tipT e = i) = (if tipK i = .leaf then 1 else if tipK i = .free then 3 else 2) := by decide +kernel
      rw [left,right]; have zc : cnt (fun _ : E => False) = 0 := by simp [cnt]
      rw [zc,Nat.zero_add]; exact num i
  · rintro (e|i)
    · simpa [grow] using H.loops e
    · have h : ∀ i, tipS i ≠ some (tipT i) := by decide +kernel
      have hi := h i; simp [grow]; cases he : tipS i <;> simp_all
  · intro p e
    have old := H.conn (fun v => p (.inl v)) (fun j => e (.inl j))
    have new := tip_conn (p (.inl g.root)) (fun i => p (.inr i)) (fun i => by have hi := e (.inr i); rw [eval_tip g p i] at hi; exact hi)
    rintro (v|i)
    · exact (old v).trans (new 2).symm
    · exact (new i).trans (new 2).symm
  · exact grow_sem g H

end

theorem build (r : Nat) : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (g : G V E), OK g r := by
  induction r with
  | zero => exact ⟨_,_,inferInstance,inferInstance,inferInstance,base,base_ok⟩
  | succ r ih =>
    obtain ⟨V,E,iV,iE,dV,g,H⟩ := ih
    exact ⟨_,_,inferInstance,inferInstance,inferInstance,grow g,grow_ok g H⟩

theorem cnt_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) {p : A → Prop} {q : B → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q (e a)) : cnt p = cnt q := by
  classical
  exact (Fintype.card_subtype p).symm.trans ((Fintype.card_congr (e.subtypeEquiv h)).trans (Fintype.card_subtype q))

def banOf : K → Option (Fin 3)
  | .ban c => some c
  | _ => none

end PEqualNP.Outside.L_lib_2010

open PEqualNP.Outside.L_lib_2010 in

theorem PEqualNP.Outside.L_lib_2010 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ r : Nat, ∃ n m : Nat,
  let V := Sum (Fin (r+2)) (Fin n)
  ∃ (src dst : Fin m → V) (ban : Fin n → Option (Fin 3)),
    let adj := fun u v : V => ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
    let deg := fun v : V =>
      ((Finset.univ : Finset (Fin m)).filter (fun e => src e = v ∨ dst e = v)).card
    n ≤ 7*r+3 ∧ m ≤ 8*r+4 ∧ m+1 = r+2+n ∧
    (∀ u v : V, Relation.ReflTransGen adj u v) ∧ (∀ e, src e ≠ dst e) ∧
    ((Finset.univ : Finset (Fin n)).filter (fun v => ban v = none)).card = r ∧
    (∀ i, deg (Sum.inl i) = 1) ∧ (∀ v, deg (Sum.inr v) = (if ban v = none then 3 else 2)) ∧
    ∀ x : Fin (r+2) → Fin 3,
      (∃ f : Fin n → Fin 3, (∀ v, ban v ≠ some (f v)) ∧
        let col : V → Fin 3 := Sum.elim x f
        ∀ e, col (src e) ≠ col (dst e)) ↔ ∃ i, x i ≠ 0) := by
  classical
  intro r
  obtain ⟨V,E,iV,iE,dV,g,H⟩ := build r
  let P := fun v => g.k v = K.leaf
  have lc : Fintype.card {v // P v} = r+2 := (Fintype.card_subtype P).trans H.leaves
  let n := Fintype.card {v // ¬ P v}
  let m := Fintype.card E
  let l := (Fintype.equivFinOfCardEq lc).symm
  let b := (Fintype.equivFin {v // ¬ P v}).symm
  let z := (Fintype.equivFin E).symm
  let W := Fin (r+2) ⊕ Fin n
  let a : W ≃ V := (Equiv.sumCongr l b).trans (Equiv.sumCompl P)
  have al (i : Fin (r+2)) : g.k (a (.inl i)) = .leaf := (l i).property
  have ab (i : Fin n) : g.k (a (.inr i)) ≠ .leaf := (b i).property
  let s := fun i : Fin m => a.symm (g.s (z i))
  let t := fun i : Fin m => a.symm (g.t (z i))
  let ban := fun i : Fin n => banOf (g.k (a (.inr i)))
  have bn (i : Fin n) : ban i = none ↔ g.k (a (.inr i)) = .free := by
    have hi := ab i; unfold ban; cases hk : g.k (a (.inr i)) <;> simp_all [banOf]
  have bc (i : Fin n) (c : Fin 3) : ban i = some c ↔ g.k (a (.inr i)) = .ban c := by
    unfold ban; cases g.k (a (.inr i)) <;> simp [banOf]
  have nc : n = 6*r+5-(r+2) := (Fintype.card_subtype_compl P).trans (by rw [lc,H.verts])
  have mc : m = 6*r+4 := H.edges
  let d := fun v : W => cnt fun e => s e = v ∨ t e = v
  have dg (v : W) : d v = deg g (a v) := by
    apply cnt_equiv z; intro e; simp [s,t,Equiv.symm_apply_eq]
  let adj := fun u v : W => ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)
  refine ⟨n,m,s,t,ban,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro u v
    let R := Relation.ReflTransGen adj u
    let p := fun w : V => decide (R (a.symm w))
    have he (e : E) : p (g.s e) = p (g.t e) := by
      unfold p; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h
      · apply h.tail; exact ⟨z.symm e,Or.inl (by simp [s,t])⟩
      · apply h.tail; exact ⟨z.symm e,Or.inr (by simp [s,t])⟩
    have h := (H.conn p he (a u)).trans (H.conn p he (a v)).symm
    have hu : R u := .refl
    simpa [p,hu] using h.symm
  · intro e; exact fun h => H.loops (z e) (a.symm.injective h)
  · have eq := cnt_equiv a (p := fun v => g.k (a v) = .free) (q := fun v => g.k v = .free) (fun _ => Iff.rfl)
    rw [cnt_sum,H.frees] at eq
    have zero := cnt_congr (p := fun i : Fin (r+2) => g.k (a (.inl i)) = .free) (q := fun _ => False) (fun i => by simp [al])
    rw [zero] at eq; simp [cnt] at eq
    convert (cnt_congr bn).trans eq using 1
    congr 1; ext j; simp
  · intro i; have hi : d (.inl i) = 1 := (dg _).trans (by simp [H.degrees,al])
    convert hi using 1; dsimp only [d,cnt]; apply congrArg Finset.card; ext j; simp
  · intro i; have hi : d (.inr i) = (if ban i = none then 3 else 2) := by rw [dg,H.degrees]; simp [ab,bn]
    convert hi using 1 <;> first | (dsimp only [d,cnt]; apply congrArg Finset.card; ext j; simp) | (by_cases hb : ban i = none <;> simp [hb])
  · intro x
    let X := fun v : V => Sum.elim x (fun _ => 0) (a.symm v)
    have xl (i : Fin (r+2)) : X (a (.inl i)) = x i := by simp [X]
    have port : (∃ v, g.k v = .leaf ∧ X v ≠ 0) ↔ ∃ i, x i ≠ 0 := by
      constructor
      · rintro ⟨v,hv,hx⟩; obtain ⟨w,rfl⟩ := a.surjective v; cases w with
        | inl i => exact ⟨i,by simpa [xl] using hx⟩
        | inr i => exact (ab i hv).elim
      · rintro ⟨i,hi⟩; exact ⟨_,al i,by simpa [xl] using hi⟩
    rw [← port,← H.semantics]
    constructor
    · rintro ⟨f,B,D⟩
      let F := fun v : V => Sum.elim x f (a.symm v)
      have fl (i : Fin (r+2)) : F (a (.inl i)) = x i := by simp [F]
      have fb (i : Fin n) : F (a (.inr i)) = f i := by simp [F]
      refine ⟨F,?_,?_,?_⟩
      · intro v; obtain ⟨w,rfl⟩ := a.surjective v; cases w with
        | inl i => simp [fl,xl]
        | inr i => exact fun h => (ab i h).elim
      · intro v; obtain ⟨w,rfl⟩ := a.surjective v; cases w with
        | inl i => simp [al]
        | inr i => rw [fb]; exact fun h => B i ((bc _ _).mpr h)
      · intro e; simpa [F,s,t] using D (z.symm e)
    · rintro ⟨F,L,B,D⟩
      let f := fun i : Fin n => F (a (.inr i))
      have eq (w : W) : Sum.elim x f w = F (a w) := by
        cases w with
        | inl i => exact (xl i).symm.trans (L _ (al i)).symm
        | inr i => rfl
      refine ⟨f,fun i h => B _ ((bc i _).mp h),?_⟩
      change ∀ e, Sum.elim x f (s e) ≠ Sum.elim x f (t e); intro e; rw [eq,eq]; simpa [s,t] using D (z e)

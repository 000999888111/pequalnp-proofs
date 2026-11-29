import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2578

open Finset
open scoped Classical

-- Positive gate construction adapted from submitted L-lib-2828 and merged L-lib-2725.

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : Monotone2 ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def dep (B : Bank n) (i : Nat) : Nat := (⟨B.gates,i⟩ : Circuit).depth n

def Has (B : Bank n) (d : Nat) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, B.dep i ≤ d ∧ ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {d f}, B.Has d f → D.Has d f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [Monotone2],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has 0 (fun x => x i) := by
  refine ⟨i,i.isLt,?_,?_⟩
  · simp [dep,empty,Circuit.depth,Circuit.depths,List.getD_eq_getElem?_getD,i.isLt]
  · intro x
    simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Has.raise {B : Bank n} {a b f} (h : B.Has a f) (le : a≤b) : B.Has b f := by
  obtain ⟨i,h,d,e⟩:=h
  exact ⟨i,h,d.trans le,e⟩

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma depthLen (gs : List Gate) (n : Nat) :
    ((⟨gs,0⟩ : Circuit).depths n).length = n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.depths]
  | append_singleton gs g ih =>
    simp [Circuit.depths,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate) (d : Nat)
    (ok : g.op ∈ ({GateOp.and, .or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length)
    (bound : (g.inputs.map B.dep).foldr max 0 ≤ d) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      mono := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.mono g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hd : ((⟨D.gates,0⟩ : Circuit).depths n) =
      ((⟨B.gates,0⟩ : Circuit).depths n) ++ [(g.inputs.map B.dep).foldr max 0+1] := by
    simp [D,Circuit.depths,List.foldl_append]
    rfl
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  have dh := depthLen B.gates n
  have depthAt (C : Bank n) (i : Nat) : C.dep i = ((⟨C.gates,0⟩ : Circuit).depths n).getD i 0 := rfl
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_,?_⟩
  · intro dz f hf
    obtain ⟨i,hi,dd,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_,?_⟩
    · rwa [depthAt,hd,List.getD_append _ _ _ _ (by omega)]
    · intro x
      unfold val
      rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
      exact he x
  · rw [depthAt,hd,←dh]
    simpa [List.getD_eq_getElem?_getD] using Nat.succ_le_succ bound
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has 1 (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ 0 (by simp) (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ 0 (by simp) (by simp) (by simp)

lemma meet {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x && g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma join {B : Bank n} {d} {f g : BitFn n} (a : B.Has d f) (b : B.Has d g) :
    B.Grow 1 (fun D => D.Has (d+1) (fun x => f x || g x)) := by
  obtain ⟨i,hi,di,he⟩ := a
  obtain ⟨j,hj,dj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ d (by simp) (by simp [hi,hj]) (by simp [di,dj])

lemma collectList {α : Type} (B : Bank n) (l : List α) (cost : Nat) (P : α → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (P i)) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, P i D) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), P i D) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, P i E) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact mono e' i (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m cost : Nat) (P : Fin m → Bank n → Prop)
    (mono : ∀ {B D : Bank n}, B.Ext D → ∀ i,P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (m*cost) (fun D => ∀ i, P i D) := by
  simpa using B.collectList (List.finRange m) cost P mono (fun D e i _ => emit D e i)

def Wire (B : Bank n) (f : BitFn n) : Prop := ∃ d, B.Has d f

theorem Wire.extend {B D : Bank n} {f : BitFn n} (h : B.Wire f) (ext : B.Ext D) : D.Wire f :=
  ⟨h.choose,ext h.choose_spec⟩

theorem literal {B : Bank n} (ext : (Bank.empty n).Ext B) (i : Fin n) :
    B.Wire (fun x => x i) := ⟨0,ext (Bank.input i)⟩

theorem constant (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Wire (fun _ => b)) :=
  (B.const b).weaken le_rfl (fun _ h => ⟨1,h⟩)

theorem andWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x && g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.meet (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem orWire {B : Bank n} {f g : BitFn n} (hf : B.Wire f) (hg : B.Wire g) :
    B.Grow 1 (fun D => D.Wire (fun x => f x || g x)) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  let d := max df dg
  have w := Bank.join (hf.raise (le_max_left df dg)) (hg.raise (le_max_right df dg))
  exact w.weaken le_rfl (fun _ h => ⟨d+1,h⟩)

theorem collect {A : Type} [Fintype A] (B : Bank n) (cost : ℕ) (P : A → Bank n → Prop)
    (keep : ∀ {B D : Bank n}, B.Ext D → ∀ i, P i B → P i D)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (P i)) :
    B.Grow (Fintype.card A * cost) (fun D => ∀ i, P i D) := by
  classical
  simpa using B.collectList (Finset.univ : Finset A).toList cost P keep (fun D e i _ => emit D e i)

end Bank
namespace Bank

variable {n : ℕ}

private theorem goodAllList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.all fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant true
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      andWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def all {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.all (fun i => f i x)

theorem all_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    all f x = true ↔ ∀ a, f a x = true := by
  classical
  simp [all,List.all_eq_true]

theorem andAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (all f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).all fun g => g x) = all f := by
    funext x
    simp [all,source,List.all_map,Function.comp_def]
  rw [← e]
  simpa [source] using goodAllList B (source.map f) need
end Bank
namespace Bank

variable {n : ℕ}

private theorem anyList (B : Bank n) (l : List (BitFn n)) (w : ∀ f ∈ l, B.Wire f) :
    B.Grow (l.length + 1) (fun D => D.Wire (fun x => l.any fun f => f x)) := by
  induction l with
  | nil => simpa using B.constant false
  | cons f l ih =>
    have rest := ih (fun g hg => w g (List.mem_cons_of_mem _ hg))
    have next := rest.bind (b := 1) (fun _ e hRest =>
      orWire ((w f (List.mem_cons_self)).extend e) hRest)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next

noncomputable def any {A : Type} [Fintype A] (f : A → BitFn n) : BitFn n :=
  fun x => (Finset.univ : Finset A).toList.any (fun i => f i x)

theorem any_true {A : Type} [Fintype A] (f : A → BitFn n) (x : Fin n → Bool) :
    any f x = true ↔ ∃ a, f a x = true := by
  classical
  simp [any,List.any_eq_true]

theorem orAll {A : Type} [Fintype A] (B : Bank n) (f : A → BitFn n)
    (w : ∀ a, B.Wire (f a)) :
    B.Grow (Fintype.card A + 1) (fun D => D.Wire (any f)) := by
  classical
  let source := (Finset.univ : Finset A).toList
  have need (g : BitFn n) (hg : g ∈ source.map f) : B.Wire g := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact w i
  have e : (fun x => (source.map f).any fun g => g x) = any f := by
    funext x
    simp [any,source,List.any_map,Function.comp_def]
  rw [← e]
  simpa [source] using anyList B (source.map f) need

end Bank
abbrev PredFn (n : Nat) := (Fin n → Bool) → Prop

namespace Bank

def WireP {n} (B : Bank n) (P : PredFn n) := ∃ f, B.Wire f ∧ ∀ x, f x = true ↔ P x

theorem WireP.extend {n} {B C : Bank n} {P : PredFn n} (h : B.WireP P) (he : B.Ext C) : C.WireP P := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf.extend he,h⟩

theorem WireP.congr {n} {B : Bank n} {P Q : PredFn n} (h : B.WireP P) (eqv : ∀ x, P x ↔ Q x) : B.WireP Q := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,hf,fun x => (h x).trans (eqv x)⟩

def Build {n} (base : Bank n) (c : Nat) (P : PredFn n) := ∀ B : Bank n, base.Ext B → B.Grow c (fun C => C.WireP P)

theorem Build.weaken {n} {b : Bank n} {c d} {P Q : PredFn n} (h : b.Build c P) (hc : c ≤ d) (eqv : ∀ x, P x ↔ Q x) : b.Build d Q :=
  fun B he => (h B he).weaken hc (fun _ hh => hh.congr eqv)

theorem givenP {n} {b : Bank n} {P : PredFn n} (h : b.WireP P) : b.Build 0 P :=
  fun B he => Grow.pure B (h.extend he)

theorem literalP {n} (i : Fin n) : (empty n).Build 0 (fun x => x i = true) :=
  givenP ⟨fun x => x i, ⟨0,input i⟩, fun _ => Iff.rfl⟩

theorem staticP {n} (b : Bank n) (P : Prop) : b.Build 1 (fun _ => P) := by
  classical
  intro B _
  exact (B.constant (decide P)).weaken le_rfl (fun D h => ⟨_,h,fun _ => by simp⟩)

theorem bothP {n} {b : Bank n} {c d} {P Q : PredFn n} (h : b.Build c P) (g : b.Build d Q) :
    b.Build (c+(d+1)) (fun x => P x ∧ Q x) := by
  intro B he
  apply (h B he).bind
  rintro D e ⟨f,hf,hp⟩
  apply (g D (fun h => e (he h))).bind
  rintro E ee ⟨f',hf',hq⟩
  exact (andWire (hf.extend ee) hf').weaken le_rfl (fun C hh => ⟨_,hh,fun x => by simp [hp,hq]⟩)

theorem collectP {n} {ι : Type} [Fintype ι] {b : Bank n} {c} {P : ι → PredFn n}
    (h : ∀ i, b.Build c (P i)) (B : Bank n) (hB : b.Ext B) :
    B.Grow (Fintype.card ι*c) (fun C => ∀ i, C.WireP (P i)) :=
  B.collect c (fun i C => C.WireP (P i)) (fun he _ h => h.extend he)
    (fun D e i => h i D (fun h => e (hB h)))

theorem someP {n} {ι : Type} [Fintype ι] {b : Bank n} {c} {P : ι → PredFn n}
    (h : ∀ i, b.Build c (P i)) : b.Build (Fintype.card ι*c+(Fintype.card ι+1)) (fun x => ∃ i, P i x) := by
  classical
  intro B he
  apply (collectP h B he).bind
  intro D _ hD
  choose f hf hp using hD
  exact (D.orAll f hf).weaken le_rfl (fun C h => ⟨_,h,fun x => by simp [any_true,hp]⟩)

theorem everyP {n} {ι : Type} [Fintype ι] {b : Bank n} {c} {P : ι → PredFn n}
    (h : ∀ i, b.Build c (P i)) : b.Build (Fintype.card ι*c+(Fintype.card ι+1)) (fun x => ∀ i, P i x) := by
  classical
  intro B he
  apply (collectP h B he).bind
  intro D _ hD
  choose f hf hp using hD
  exact (D.andAll f hf).weaken le_rfl (fun C h => ⟨_,h,fun x => by simp [all_true,hp]⟩)

end Bank



end PEqualNP.Outside.L_lib_2578

namespace PEqualNP.Outside.L_lib_2578

def direction (a b : Fin 3) : Int := if (a.val+1) % 3=b.val then 1 else -1

def pathSum {V : Type*} (w : V → V → Int) (p : Nat → V) (l : Nat) : Int :=
  ∑ i ∈ Finset.range l, w (p i) (p (i+1))

private theorem stepFacts : ∀ a b : Fin 3, a≠b →
    ((b.val:Int)-(a.val:Int)-direction a b) % 3=0 ∧
    (direction a b=1 ∨ direction a b= -1) := by decide

private def diffStep {V : Type*} (f ref : V → Fin 3) (u v : V) :=
  (direction (f u) (f v)-direction (ref u) (ref v))/2

private theorem diffSpec {V : Type*} (f ref : V → Fin 3) (u v : V) :
    2*diffStep f ref u v=direction (f u) (f v)-direction (ref u) (ref v) ∧
    -1≤diffStep f ref u v ∧ diffStep f ref u v≤1 := by
  unfold diffStep direction
  split <;> split <;> decide

private theorem diffSum {V : Type*} (f ref : V → Fin 3) (p : Nat → V) (l : Nat) :
    2*pathSum (diffStep f ref) p l =
      pathSum (fun a b => direction (f a) (f b)) p l -
      pathSum (fun a b => direction (ref a) (ref b)) p l := by
  induction l with
  | zero => simp [pathSum]
  | succ l ih =>
    simp only [pathSum,Finset.sum_range_succ] at *
    have h := (diffSpec f ref (p l) (p (l+1))).1
    omega

private theorem diffBound {V : Type*} (f ref : V → Fin 3) (p : Nat → V) (l : Nat) :
    -(l:Int)≤pathSum (diffStep f ref) p l ∧ pathSum (diffStep f ref) p l≤l := by
  induction l with
  | zero => simp [pathSum]
  | succ l ih =>
    simp only [pathSum,Finset.sum_range_succ] at *
    obtain ⟨_,h1,h2⟩ := diffSpec f ref (p l) (p (l+1))
    omega

private def joinPath {V : Type*} (p q : Nat → V) (l i : Nat) :=
  if i<l then p i else q (i-l)

private theorem joinLeft {V : Type*} (p q : Nat → V) (l : Nat) (e : p l=q 0)
    (i : Nat) (h : i≤l) : joinPath p q l i=p i := by
  rcases lt_or_eq_of_le h with h|rfl
  · simp [joinPath,h]
  · simp [joinPath,e]

private theorem joinRight {V : Type*} (p q : Nat → V) (l i : Nat) :
    joinPath p q l (l+i)=q i := by simp [joinPath]

private theorem joinSum {V : Type*} (w : V → V → Int) (p q : Nat → V) (l m : Nat)
    (e : p l=q 0) : pathSum w (joinPath p q l) (l+m)=pathSum w p l+pathSum w q m := by
  unfold pathSum
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [joinLeft p q l e i (by omega),joinLeft p q l e (i+1) (by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [joinRight p q l i,Nat.add_assoc,joinRight p q l (i+1)]

private def Route {V : Type*} (E : V → V → Prop) (p : Nat → V) (l : Nat) :=
  ∀ i<l, E (p i) (p (i+1))

private theorem joinRoute {V : Type*} {E : V → V → Prop} (p q : Nat → V) (l m : Nat)
    (e : p l=q 0) (hp : Route E p l) (hq : Route E q m) :
    Route E (joinPath p q l) (l+m) := by
  intro i hi
  by_cases h : i<l
  · rw [joinLeft p q l e i (by omega),joinLeft p q l e (i+1) (by omega)]
    exact hp i h
  · have hi' : i=l+(i-l) := by omega
    have hj' : i+1=l+((i-l)+1) := by omega
    calc
      E (joinPath p q l i) (joinPath p q l (i+1)) := by
        conv_lhs => rw [hi',joinRight]
        conv_rhs => rw [hj',joinRight]
        exact hq _ (by omega)

private theorem potential {n : Nat} (E : Fin n → Fin n → Prop) (o : Fin n)
    (sym : ∀ u v, E u v → E v u)
    (conn : ∀ v, ∃ l<n, ∃ p : Nat → Fin n, p 0=o ∧ p l=v ∧ Route E p l)
    (f ref : Fin n → Fin 3)
    (loops : ∀ l (z : Nat → Fin n), z 0=z l → Route E z l →
      pathSum (fun a b => direction (f a) (f b)) z l =
      pathSum (fun a b => direction (ref a) (ref b)) z l) :
    ∃ H : Fin n → Int, (∀ v, -(n:Int)≤H v ∧ H v≤n) ∧
      ∀ u v, E u v → H v-H u=diffStep f ref u v := by
  classical
  choose len hl p start finish route using conn
  let w := diffStep f ref
  let H (v : Fin n) := pathSum w (p v) (len v)
  refine ⟨H,?_,?_⟩
  · intro v
    have hh := diffBound f ref (p v) (len v)
    have ll := hl v
    change -(n:Int)≤pathSum (diffStep f ref) (p v) (len v) ∧ _≤(n:Int)
    dsimp [H,w]
    omega
  · intro u v euv
    let back (i : Nat) := p v (len v-i)
    have sback : back 0=v := by simpa [back] using finish v
    have eback : back (len v)=o := by simpa [back] using start v
    have rback : Route E back (len v) := by
      intro i hi
      have rel := route v (len v-(i+1)) (by omega)
      have id : len v-(i+1)+1=len v-i := by omega
      rw [id] at rel
      exact sym _ _ rel
    have cancel (t : Nat → Fin n) (l : Nat) (hs : t 0=o) (he : t l=v) (hr : Route E t l) :
        pathSum w t l+pathSum w back (len v)=0 := by
      let z := joinPath t back l
      have cross := he.trans sback.symm
      have cycle : z 0=z (l+len v) := by
        rw [show z 0=t 0 from joinLeft _ _ _ cross 0 (by omega),
          show z (l+len v)=back (len v) from joinRight ..,hs,eback]
      have eq := loops (l+len v) z cycle (joinRoute _ _ _ _ cross hr rback)
      have hs' := diffSum f ref z (l+len v)
      change 2*pathSum w (joinPath t back l) (l+len v)=_ at hs'
      rw [joinSum _ _ _ _ _ cross] at hs'
      omega
    let edge (i : Nat) := if i=0 then u else v
    have cross : p u (len u)=edge 0 := by simpa [edge] using finish u
    have one : Route E edge 1 := by
      intro i hi; have h : i=0 := by omega
      simpa [h,edge] using euv
    have patched := joinRoute _ _ _ _ cross (route u) one
    have a := cancel (joinPath (p u) edge (len u)) (len u+1)
      ((joinLeft _ _ _ cross 0 (by omega)).trans (start u))
      (by rw [joinRight]; simp [edge]) patched
    rw [joinSum _ _ _ _ _ cross] at a
    have b := cancel (p v) (len v) (start v) (finish v) (route v)
    have se : pathSum w edge 1=w u v := by simp [pathSum,edge]
    rw [se] at a
    change pathSum w (p v) (len v)-pathSum w (p u) (len u)=w u v
    omega

end PEqualNP.Outside.L_lib_2578

namespace PEqualNP.Outside.L_lib_2578

abbrev StepMenu := Nat → Bool → Bool

def lower (s : StepMenu) : Nat → Nat
  | 0 => 0
  | i+1 => lower s i + (if s i false then 0 else 1)

def upper (s : StepMenu) : Nat → Nat
  | 0 => 0
  | i+1 => upper s i + (if s i true then 1 else 0)

def freeAt (s : StepMenu) (b : Nat) := ((Finset.range b).filter
  (fun i => s i false=true ∧ s i true=true)).card

def noBlank (s : StepMenu) (b : Nat) := ∀ i<b, s i false=true ∨ s i true=true

def ways (s : StepMenu) : Nat → Nat → Prop
  | 0,k => k=0
  | b+1,k => (s b false=true ∧ ways s b k) ∨
      (s b true=true ∧ 0<k ∧ ways s b (k-1))

private theorem orderWays (s : StepMenu) (b : Nat) (h : noBlank s b) : lower s b≤upper s b := by
  induction b with
  | zero => simp [lower,upper]
  | succ b ih =>
    have hh := ih (fun i hi => h i (by omega))
    have e := h b (by omega)
    cases h0 : s b false <;> cases h1 : s b true <;> simp_all [lower,upper] <;> omega

private theorem rangeWays (s : StepMenu) (b k : Nat) :
    ways s b k ↔ noBlank s b ∧ lower s b≤k ∧ k≤upper s b := by
  induction b generalizing k with
  | zero => simp [ways,noBlank,lower,upper]
  | succ b ih =>
    have nb : noBlank s (b+1) ↔ noBlank s b ∧ (s b false=true ∨ s b true=true) := by
      constructor
      · exact fun h => ⟨fun _ hi => h _ (by omega),h b (by omega)⟩
      · rintro ⟨h,c⟩ i hi
        rcases lt_or_eq_of_le (show i≤b by omega) with e|rfl
        · exact h i e
        · exact c
    by_cases h : noBlank s b
    · have ord := orderWays s b h
      simp only [ways,ih,nb,lower,upper]
      cases hn : s b false <;> cases hp : s b true <;> simp [hn,hp,h] <;> omega
    simp only [ways,ih,nb,lower,upper]
    cases hn : s b false <;> cases hp : s b true <;> simp [hn,hp,h]

private theorem widthWays (s : StepMenu) (b : Nat) (nb : noBlank s b) :
    upper s b=lower s b+freeAt s b := by
  induction b with
  | zero => simp [upper,lower,freeAt]
  | succ b ih =>
    have ht := ih (fun i hi => nb i (by omega))
    have hb := nb b (by omega)
    unfold freeAt at *
    rw [Finset.range_add_one,Finset.filter_insert]
    cases hn : s b false <;> cases hp : s b true <;>
      simp_all [upper,lower,Finset.card_insert_of_notMem] <;> omega

private theorem upperBound (s : StepMenu) (b : Nat) : upper s b≤b := by
  induction b with
  | zero => simp [upper]
  | succ b ih => simp only [upper]; split <;> omega

end PEqualNP.Outside.L_lib_2578

namespace PEqualNP.Outside.L_lib_2578.Menu

/-- If a gap between consecutive enabled labels spans at most one more than the
interval width, the integer union of all shifted intervals has no holes. -/
theorem shifted_cover {m : Nat} (enabled : Fin m → Bool) (lo hi x : Int) (width : lo ≤ hi)
    (gap : ∀ a z : Fin m, a.val < z.val → enabled a = true → enabled z = true →
      (∀ j : Fin m, a.val < j.val → j.val < z.val → enabled j = false) →
      3*((z.val : Int) - a.val) ≤ hi-lo+1) :
    (∃ k : Fin m, enabled k=true ∧ lo-3*(k.val:Int) ≤ x ∧ x ≤ hi-3*(k.val:Int)) ↔
    (∃ k : Fin m, enabled k=true ∧ lo-3*(k.val:Int) ≤ x) ∧
    (∃ k : Fin m, enabled k=true ∧ x ≤ hi-3*(k.val:Int)) := by
  classical
  constructor
  · rintro ⟨k,on,l,u⟩
    exact ⟨⟨k,on,l⟩,⟨k,on,u⟩⟩
  · rintro ⟨⟨w,won,wlo⟩,⟨v,von,vhi⟩⟩
    let left := Finset.univ.filter fun k : Fin m => enabled k=true ∧ x ≤ hi-3*(k.val:Int)
    have ls : ∀ k, k∈left ↔ enabled k=true ∧ x ≤ hi-3*(k.val:Int) := by simp [left]
    have live : left.Nonempty := ⟨v,(ls v).mpr ⟨von,vhi⟩⟩
    let a := left.max' live
    have ha := (ls a).mp (left.max'_mem live)
    by_cases inside : lo-3*(a.val:Int) ≤ x
    · exact ⟨a,ha.1,inside,ha.2⟩
    · have aw : a.val < w.val := by omega
      let right := Finset.univ.filter fun k : Fin m => enabled k=true ∧ a.val < k.val
      have rs : ∀ k, k∈right ↔ enabled k=true ∧ a.val < k.val := by simp [right]
      have nextLive : right.Nonempty := ⟨w,(rs w).mpr ⟨won,aw⟩⟩
      let z := right.min' nextLive
      have hz := (rs z).mp (right.min'_mem nextLive)
      have consecutive j (aj : a.val<j.val) (jz : j.val<z.val) : enabled j=false := by
        cases hj : enabled j with
        | false => rfl
        | true =>
          have hj' := right.min'_le j ((rs j).mpr ⟨hj,aj⟩)
          change z.val ≤ j.val at hj'
          omega
      have near := gap a z hz.2 ha.1 hz.1 consecutive
      have zhi : x ≤ hi-3*(z.val:Int) := by omega
      have weak := left.le_max' z ((ls z).mpr ⟨hz.1,zhi⟩)
      change z.val ≤ a.val at weak
      omega

end PEqualNP.Outside.L_lib_2578.Menu

namespace PEqualNP.Outside.L_lib_2578
def wordRise (c : Nat → Fin 3) (b : Nat) := pathSum direction c b

def goodSteps (s : StepMenu) (c : Nat → Fin 3) (b : Nat) :=
  ∀ i < b, c i≠c (i+1) ∧ s i (decide (direction (c i) (c (i+1))=1))=true

private def advance (a : Fin 3) (pos : Bool) : Fin 3 :=
  ⟨(a.val+(if pos then 1 else 2)) % 3,Nat.mod_lt _ (by decide)⟩

private theorem advance_spec : ∀ (a : Fin 3) (t : Bool),
    a≠advance a t ∧ direction a (advance a t)=(if t then 1 else -1) := by decide

private theorem wordMod (c : Nat → Fin 3) (b : Nat) (ok : ∀ i<b, c i≠c (i+1)) :
    ((c b).val-(c 0).val-wordRise c b : Int) % 3=0 := by
  induction b with
  | zero => simp [wordRise,pathSum]
  | succ b ih =>
    have prev := ih (fun i hi => ok i (by omega))
    have next := (stepFacts _ _ (ok b (by omega))).1
    simp only [wordRise,pathSum,Finset.sum_range_succ] at *
    omega

private theorem wordFromWays (s : StepMenu) (start : Fin 3) (b count : Nat)
    (h : ways s b count) : ∃ c : Nat → Fin 3, c 0=start ∧ goodSteps s c b ∧
      wordRise c b=2*(count:Int)-b := by
  induction b generalizing count with
  | zero =>
    change count=0 at h
    refine ⟨fun _ => start,rfl,?_,?_⟩
    · simp [goodSteps]
    · simp [wordRise,pathSum,h]
  | succ b ih =>
    have extend (j : Nat) (t : Bool) (sj : s b t=true) (hj : ways s b j)
        (kk : count=j+(if t then 1 else 0)) :
        ∃ c : Nat → Fin 3, c 0=start ∧ goodSteps s c (b+1) ∧
          wordRise c (b+1)=2*(count:Int)-(b+1 : Nat) := by
      obtain ⟨c,cc,cgood,cr⟩ := ih j hj
      let g (i : Nat) := if i≤b then c i else advance (c b) t
      have old (i : Nat) (e : i≤b) : g i=c i := by simp [g,e]
      have edge := advance_spec (c b) t
      have last : g (b+1)=advance (c b) t := by simp [g]
      refine ⟨g,(old 0 (by omega)).trans cc,?_,?_⟩
      · intro i hi
        rcases lt_or_eq_of_le (show i≤b by omega) with g1|rfl
        · rw [old _ (by omega),old _ (by omega)]
          exact cgood i g1
        · rw [old _ (by omega),last,edge.2]
          exact ⟨edge.1,by cases t <;> simpa using sj⟩
      · have prev : wordRise g b=wordRise c b := by
          unfold wordRise pathSum
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [old _ (by omega),old _ (by omega)]
        change (∑ i ∈ Finset.range (b+1), direction (g i) (g (i+1)))=_
        rw [Finset.sum_range_succ]
        change wordRise g b+direction (g b) (g (b+1))=_
        rw [prev,cr,old _ (by omega),last,edge.2]
        cases t <;> simp at kk ⊢ <;> omega
    rcases h with ⟨st,prev⟩|⟨st,hpos,prev⟩
    · exact extend count false st prev (by simp)
    · exact extend (count-1) true st prev (by simp; omega)

private theorem waysFromWord (s : StepMenu) (c : Nat → Fin 3) (b : Nat) (h : goodSteps s c b) :
    ∃ count, ways s b count ∧ wordRise c b=2*(count:Int)-b := by
  induction b with
  | zero => exact ⟨0,rfl,by simp [wordRise,pathSum]⟩
  | succ b ih =>
    obtain ⟨j,hj,eq⟩ := ih (fun i hi => h i (by omega))
    have last := h b (by omega)
    have eq' : wordRise c (b+1)=wordRise c b+direction (c b) (c (b+1)) := by
      simp [wordRise,pathSum,Finset.sum_range_succ]
    rcases (stepFacts _ _ last.1).2 with pos|neg
    · refine ⟨j+1,Or.inr ⟨by simpa [pos] using last.2,by omega,by simpa using hj⟩,?_⟩
      rw [eq',eq,pos]; omega
    · refine ⟨j,Or.inl ⟨by simpa [neg] using last.2,hj⟩,?_⟩
      rw [eq',eq,neg]; omega

theorem words_exact (s : StepMenu) (a z : Fin 3) (b : Nat) (rise : Int) :
    (∃ c : Nat → Fin 3, c 0=a ∧ c b=z ∧ goodSteps s c b ∧ wordRise c b=rise) ↔
    (((z.val:Int)-a.val-rise) % 3=0 ∧ ∃ j, ways s b j ∧ rise=2*(j:Int)-b) := by
  constructor
  · rintro ⟨c,rfl,rfl,h,rfl⟩
    exact ⟨wordMod c b (fun i hi => (h i hi).1),waysFromWord s c b h⟩
  · rintro ⟨mod,j,way,r⟩
    obtain ⟨c,first,ok,r'⟩ := wordFromWays s a b j way
    have m := wordMod c b (fun i hi => (ok i hi).1)
    rw [first,r',← r] at m
    have hc := (c b).isLt
    have hz := z.isLt
    exact ⟨c,first,Fin.ext (by omega),ok,r'.trans r.symm⟩

def shade (x : Int) : Fin 3 := ⟨(x % 3).toNat,by
  have a := Int.emod_nonneg x (by decide : (3:Int)≠0)
  have b := Int.emod_lt x (by decide : (3:Int)≠0)
  omega⟩

private theorem shade_val (x : Int) : ((shade x).val:Int)=x % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

def paint {V : Type*} (ref : V → Fin 3) (r : Fin 3) (H : V → Int) (v : V) :=
  shade (r.val+(ref v).val+2*H v)

private theorem inferStep (a b : Fin 3) (z : Int) (u : z=1 ∨ z= -1)
    (m : ((b.val:Int)-a.val-z) % 3=0) : a≠b ∧ direction a b=z := by
  rcases u with rfl|rfl <;> revert a b <;> decide

def coreEdge {V : Type*} (ref : V → Fin 3) (u v : V) (h g : Int) : Prop :=
  let z := direction (ref u) (ref v)+2*(g-h)
  z=1 ∨ z= -1

private theorem paintEdge {V : Type*} (ref : V → Fin 3) (r : Fin 3) (H : V → Int)
    (u v : V) (e : ref u≠ref v) (rel : coreEdge ref u v (H u) (H v)) :
    paint ref r H u≠paint ref r H v ∧
      direction (paint ref r H u) (paint ref r H v)=direction (ref u) (ref v)+2*(H v-H u) := by
  apply inferStep _ _ _ rel
  have step := (stepFacts _ _ e).1
  simp only [paint,shade_val]
  omega

private theorem sum_telescope {V : Type*} (f ref : V → Fin 3) (H : V → Int) (p : Nat → V)
    (l : Nat) (e : ∀ i<l, direction (f (p i)) (f (p (i+1)))=
      direction (ref (p i)) (ref (p (i+1)))+2*(H (p (i+1))-H (p i))) :
    pathSum (fun a b => direction (f a) (f b)) p l=
      pathSum (fun a b => direction (ref a) (ref b)) p l+2*(H (p l)-H (p 0)) := by
  induction l with
  | zero => simp [pathSum]
  | succ l ih =>
    have prev := ih (fun i hi => e i (by omega))
    have last := e l (by omega)
    simp only [pathSum,Finset.sum_range_succ] at *
    omega

private theorem paintExact {n : Nat} (E : Fin n → Fin n → Prop) (o : Fin n)
    (sym : ∀ u v, E u v → E v u)
    (conn : ∀ v, ∃ l<n, ∃ p : Nat → Fin n, p 0=o ∧ p l=v ∧ Route E p l)
    (f ref : Fin n → Fin 3) (ef : ∀ u v, E u v → f u≠f v)
    (er : ∀ u v, E u v → ref u≠ref v)
    (loops : ∀ l (z : Nat → Fin n), z 0=z l → Route E z l →
      pathSum (fun a b => direction (f a) (f b)) z l =
      pathSum (fun a b => direction (ref a) (ref b)) z l) :
    ∃ (r : Fin 3) (H : Fin n → Int), (∀ v, -(n:Int)≤H v ∧ H v≤n) ∧
      (∀ v, f v=paint ref r H v) ∧ ∀ u v, E u v → coreEdge ref u v (H u) (H v) := by
  obtain ⟨H,bounds,edge⟩ := potential E o sym conn f ref loops
  let off (v : Fin n) : Int := (f v).val-(ref v).val-2*H v
  have eq_on (u v : Fin n) (e : E u v) : off v % 3=off u % 3 := by
    have d := (diffSpec f ref u v).1
    have h := edge u v e
    have lf := (stepFacts _ _ (ef u v e)).1
    have lr := (stepFacts _ _ (er u v e)).1
    unfold off
    omega
  refine ⟨shade (off o),H,bounds,?_,?_⟩
  · intro v
    obtain ⟨l,_,p,hs,he,hr⟩ := conn v
    have path (i : Nat) (hi : i≤l) : off (p i) % 3=off o % 3 := by
      induction i with
      | zero => rw [hs]
      | succ i ih => exact (eq_on _ _ (hr i (by omega))).trans (ih (by omega))
    have same := path l (by omega)
    rw [he] at same
    have hv := (f v).isLt
    have h1 := shade_val (off o)
    have h2 := shade_val (((shade (off o)).val:Int)+(ref v).val+2*H v)
    apply Fin.ext
    change (f v).val=(shade (((shade (off o)).val:Int)+(ref v).val+2*H v)).val
    change (((f v).val:Int)-(ref v).val-2*H v) % 3=off o % 3 at same
    omega
  · intro u v e
    have d := (diffSpec f ref u v).1
    have h := edge u v e
    have unit := (stepFacts _ _ (ef u v e)).2
    dsimp [coreEdge]; omega

def pathOK {m : Nat} (s : StepMenu) (enabled : Fin m → Bool) (b K : Nat) (r δ : Int) :=
  ∃ (k : Fin m) (j : Nat), enabled k=true ∧ ways s b j ∧
    2*(j:Int)-(b:Int)=r+2*δ+6*((k.val:Int)-K)

def Gap {m : Nat} (enabled : Fin m → Bool) (free : Nat) :=
  ∀ a z : Fin m, a.val<z.val → enabled a=true → enabled z=true →
    (∀ j : Fin m, a.val<j.val → j.val<z.val → enabled j=false) →
    3*(z.val-a.val)≤free+1

private theorem convexPath {m : Nat} (s : StepMenu) (enabled : Fin m → Bool) (b K : Nat)
    (r l h x : Int) (gap : Gap enabled (freeAt s b)) (lx : l≤x) (xh : x≤h)
    (pl : pathOK s enabled b K r l) (ph : pathOK s enabled b K r h) :
    pathOK s enabled b K r x := by
  obtain ⟨kl,jl,al,wl,el⟩ := pl
  obtain ⟨kh,jh,ah,wh,eh⟩ := ph
  obtain ⟨nb,low,high⟩ := (rangeWays s b jl).mp wl
  obtain ⟨_,low',high'⟩ := (rangeWays s b jh).mp wh
  let offset := (jl:Int)-l-3*(kl.val:Int)
  have offset' : 2*offset=r+b-6*(K:Int) := by dsimp [offset]; omega
  have width := widthWays s b nb
  have cg (a z : Fin m) (az : a.val<z.val) (aa : enabled a=true) (zz : enabled z=true)
      (con : ∀ j : Fin m, a.val<j.val → j.val<z.val → enabled j=false) :
      3*((z.val:Int)-a.val)≤(upper s b:Int)-(lower s b:Int)+1 := by
    have := gap a z az aa zz con
    omega
  have q := Menu.shifted_cover enabled (lower s b) (upper s b) (x+offset) (by omega) cg
  obtain ⟨k,ak,lb,ub⟩ := q.mpr ⟨⟨kl,al,by omega⟩,⟨kh,ah,by omega⟩⟩
  let j := (x+offset+3*(k.val:Int)).toNat
  have jexact : (j:Int)=x+offset+3*(k.val:Int) := Int.toNat_of_nonneg (by omega)
  exact ⟨k,j,ak,(rangeWays s b j).mpr ⟨nb,by omega,by omega⟩,by omega⟩

private theorem minDiff (a b a' b' : Int) :
    min (b-a) (b'-a') ≤ min b b'-min a a' ∧ min b b'-min a a'≤max (b-a) (b'-a') := by
  omega

private theorem minPath {m : Nat} (s : StepMenu) (en : Fin m → Bool) (b K : Nat)
    (r a z a' z' : Int) (gap : Gap en (freeAt s b))
    (h : pathOK s en b K r (z-a)) (h' : pathOK s en b K r (z'-a')) :
    pathOK s en b K r (min z z'-min a a') := by
  obtain ⟨l,u⟩ := minDiff a z a' z'
  rcases le_total (z-a) (z'-a') with e|e
  · rw [min_eq_left e] at l
    rw [max_eq_right e] at u
    exact convexPath _ _ _ _ _ _ _ _ gap l u h h'
  · rw [min_eq_right e] at l
    rw [max_eq_left e] at u
    exact convexPath _ _ _ _ _ _ _ _ gap l u h' h

private theorem minCore {V : Type*} (ref : V → Fin 3) (u v : V) (a z a' z' : Int)
    (h : coreEdge ref u v a z) (h' : coreEdge ref u v a' z') :
    coreEdge ref u v (min a a') (min z z') := by
  obtain ⟨l,g⟩ := minDiff a z a' z'
  simp only [coreEdge,direction] at *
  split at * <;> omega

structure Instance (n q B K : Nat) where
  E : Fin n → Fin n → Prop
  ref : Fin n → Fin 3
  o : Fin n
  b : Fin q → Nat
  d : Fin q → Nat
  p : Fin q → Nat → Fin n

abbrev Val (n : Nat) := Fin (2*n+1)
abbrev Label (K : Nat) := Fin (2*K+1)
abbrev Asked (n q K : Nat) := Unit ⊕ ((Fin n × Fin 3) ⊕ (Fin q × Label K))

def height {n : Nat} (j : Val n) : Int := (j.val:Int)-n
private theorem height_range {n : Nat} (z : Int) (lo : -(n:Int)≤z) (hi : z≤n) :
    ∃ j : Val n, height j=z := by
  refine ⟨⟨(z+n).toNat,by omega⟩,?_⟩
  simp [height,Int.toNat_of_nonneg (by omega : 0≤z+n)]

private theorem height_min {n : Nat} (a b : Val n) :
    height (min a b)=min (height a) (height b) := by
  rcases le_total a b with h|h
  · have he : a.val≤b.val := h
    rw [min_eq_left h,min_eq_left (by unfold height; omega)]
  · have he : b.val≤a.val := h
    rw [min_eq_right h,min_eq_right (by unfold height; omega)]

def tagV {n q K : Nat} (req : Asked n q K) (v : Fin n) (c : Fin 3) : Prop :=
  match req with
  | .inr (.inl (u,a)) => v=u → c=a
  | _ => True

def tagW {n q K : Nat} (req : Asked n q K) (e : Fin q) (k : Label K) : Prop :=
  match req with
  | .inr (.inr (u,a)) => e=u → k=a
  | _ => True

noncomputable def enabled {n q K : Nat} (req : Asked n q K) (M : Fin q → Label K → Bool)
    (e : Fin q) (k : Label K) : Bool := by classical exact decide (M e k=true ∧ tagW req e k)

private theorem en_iff {n q K : Nat} (req : Asked n q K) (M : Fin q → Label K → Bool)
    (e : Fin q) (k : Label K) : enabled req M e k=true ↔ M e k=true ∧ tagW req e k := by
  classical
  simp [enabled]

private theorem restrict_gap {n q K : Nat} (req : Asked n q K) (M : Fin q → Label K → Bool)
    (e : Fin q) (f : Nat) (g : Gap (M e) f) : Gap (enabled req M e) f := by
  classical
  rcases req with _|⟨⟨u,c⟩⟩|⟨i,k⟩
  · simpa [Gap,enabled,tagW] using g
  · simpa [Gap,enabled,tagW] using g
  · by_cases h : e=i
    · intro a z az ha hz mid
      have ea := ((en_iff _ _ _ _).mp ha).2
      have ez := ((en_iff _ _ _ _).mp hz).2
      change (e=i → a=k) at ea
      change (e=i → z=k) at ez
      have l := ea h
      have r := ez h
      omega
    · simpa [Gap,enabled,tagW,h] using g

def InputStep {q B : Nat} (S : Fin q → Fin B → Fin 2 → Bool) (e : Fin q) : StepMenu :=
  fun i t => if h : i<B then S e ⟨i,h⟩ (if t then 1 else 0) else false

def startSite {n q B K} (P : Instance n q B K) (e : Fin q) := P.p e 0
def stopSite {n q B K} (P : Instance n q B K) (e : Fin q) := P.p e (P.d e)
def baseRise {n q B K} (P : Instance n q B K) (e : Fin q) :=
  pathSum (fun a b => direction (P.ref a) (P.ref b)) (P.p e) (P.d e)

def One {n q B K} (P : Instance n q B K) (req : Asked n q K) (r : Fin 3)
    (A : Fin n → Fin 3 → Bool) (v : Fin n) (j : Val n) :=
  let c := shade ((r.val:Int)+(P.ref v).val+2*height j)
  A v c=true ∧ tagV req v c

def Oriented {n q B K} (P : Instance n q B K) (req : Asked n q K)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool)
    (u v : Fin n) (a b : Val n) :=
  (P.E u v → coreEdge P.ref u v (height a) (height b)) ∧
  ∀ e, startSite P e=u → stopSite P e=v →
    pathOK (S e) (enabled req M e) (P.b e) K (baseRise P e) (height b-height a)

def Pair {n q B K} (P : Instance n q B K) (req : Asked n q K)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool)
    (u v : Fin n) (a b : Val n) :=
  Oriented P req S M u v a b ∧ Oriented P req S M v u b a

private theorem pairClosed {n q B K} (P : Instance n q B K) (req : Asked n q K)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool) (gap : ∀ e, Gap (M e) (freeAt (S e) (P.b e)))
    (u v : Fin n) (a b a' b' : Val n)
    (h : Pair P req S M u v a b) (h' : Pair P req S M u v a' b') :
    Pair P req S M u v (min a a') (min b b') := by
  have one (s t : Fin n) (i j i' j' : Val n) (c : Oriented P req S M s t i j)
      (c' : Oriented P req S M s t i' j') : Oriented P req S M s t (min i i') (min j j') := by
    unfold Oriented
    rw [height_min,height_min]
    refine ⟨fun e => minCore _ _ _ _ _ _ _ (c.1 e) (c'.1 e),?_⟩
    intro e es et
    exact minPath _ _ _ _ _ _ _ _ _ (restrict_gap req M e _ (gap e)) (c.2 e es et) (c'.2 e es et)
  exact ⟨one _ _ _ _ _ _ h.1 h'.1,one _ _ _ _ _ _ h.2 h'.2⟩

def Good {n q B K} (P : Instance n q B K) (A : Fin n → Fin 3 → Bool)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool) (f : Fin n → Fin 3) (k : Fin q → Label K) :=
  (∀ v, A v (f v)=true) ∧ (∀ u v, P.E u v → f u≠f v) ∧
  (∀ l (z : Nat → Fin n), z 0=z l → Route P.E z l →
    pathSum (fun a b => direction (f a) (f b)) z l =
    pathSum (fun a b => direction (P.ref a) (P.ref b)) z l) ∧
  ∃ c : Fin q → Nat → Fin 3, ∀ e, c e 0=f (startSite P e) ∧ c e (P.b e)=f (stopSite P e) ∧
    goodSteps (S e) (c e) (P.b e) ∧ M e (k e)=true ∧
    wordRise (c e) (P.b e)-pathSum (fun a b => direction (f a) (f b)) (P.p e) (P.d e)=6*((k e).val-(K:Int))

def Requested {n q K} (req : Asked n q K) (f : Fin n → Fin 3) (k : Fin q → Label K) :=
  (∀ v, tagV req v (f v)) ∧ ∀ e, tagW req e (k e)

def Model {n q B K} (P : Instance n q B K) (req : Asked n q K) (A : Fin n → Fin 3 → Bool)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool) :=
  ∃ (r : Fin 3) (f : Fin n → Val n), (∀ v, One P req r A v (f v)) ∧
    ∀ u v, Pair P req S M u v (f u) (f v)

private theorem model_iff {n q B K : Nat} (P : Instance n q B K)
    (sym : ∀ u v, P.E u v → P.E v u) (refE : ∀ u v, P.E u v → P.ref u≠P.ref v)
    (conn : ∀ v, ∃ l<n, ∃ p : Nat → Fin n, p 0=P.o ∧ p l=v ∧ Route P.E p l)
    (route : ∀ e, Route P.E (P.p e) (P.d e)) (req : Asked n q K) (A : Fin n → Fin 3 → Bool)
    (S : Fin q → StepMenu) (M : Fin q → Label K → Bool) :
    Model P req A S M ↔ ∃ f k, Good P A S M f k ∧ Requested req f k := by
  classical
  constructor
  · rintro ⟨r,h,one,pair⟩
    let H (v : Fin n) := height (h v)
    let f := paint P.ref r H
    have ed (u v) (e : P.E u v) := paintEdge P.ref r H u v (refE u v e) ((pair u v).1.1 e)
    have telescope (t : Nat → Fin n) (l : Nat) (e : Route P.E t l) :
        pathSum (fun a b => direction (f a) (f b)) t l=
          pathSum (fun a b => direction (P.ref a) (P.ref b)) t l+2*(H (t l)-H (t 0)) :=
      sum_telescope f P.ref H t l (fun i hi => (ed _ _ (e i hi)).2)
    have ok (e : Fin q) :=
      (pair (startSite P e) (stopSite P e)).1.2 e rfl rfl
    choose k j on way eq using ok
    let val (e : Fin q) := 2*(j e:Int)-P.b e
    have words (e : Fin q) :
        ∃ c : Nat → Fin 3, c 0=f (startSite P e) ∧ c (P.b e)=f (stopSite P e) ∧
          goodSteps (S e) c (P.b e) ∧ wordRise c (P.b e)=val e := by
      apply (words_exact _ _ _ _ _).mpr
      refine ⟨?_,j e,way e,rfl⟩
      have w := wordMod (fun i => f (P.p e i)) (P.d e)
        (fun i hi => (ed _ _ (route e i hi)).1)
      have te := telescope (P.p e) (P.d e) (route e)
      change pathSum (fun a b => direction (f a) (f b)) (P.p e) (P.d e)=
        baseRise P e+2*(H (stopSite P e)-H (startSite P e)) at te
      change (((f (stopSite P e)).val:Int)-(f (startSite P e)).val-
        pathSum (fun a b => direction (f a) (f b)) (P.p e) (P.d e)) % 3=0 at w
      have ve : val e=baseRise P e+2*(H (stopSite P e)-H (startSite P e))+6*((k e).val-(K:Int)) := eq e
      omega
    choose c cs cf csteps cr using words
    refine ⟨f,k,⟨fun v => (one v).1,fun u v e => (ed u v e).1,?_,c,?_⟩,?_,?_⟩
    · intro l z eqz rel
      simpa [eqz] using telescope z l rel
    · intro e
      refine ⟨cs e,cf e,csteps e,((en_iff _ _ _ _).mp (on e)).1,?_⟩
      have te := telescope (P.p e) (P.d e) (route e)
      change pathSum (fun a b => direction (f a) (f b)) (P.p e) (P.d e)=
        baseRise P e+2*(H (stopSite P e)-H (startSite P e)) at te
      have ve : val e=baseRise P e+2*(H (stopSite P e)-H (startSite P e))+6*((k e).val-(K:Int)) := eq e
      rw [cr e,te]; omega
    · exact fun v => (one v).2
    · exact fun e => ((en_iff _ _ _ _).mp (on e)).2
  · rintro ⟨f,k,⟨aok,proper,cycle,c,cgood⟩,tv,tw⟩
    obtain ⟨r,H,bounded,fc,edge⟩ := paintExact P.E P.o sym conn f P.ref proper refE cycle
    choose h val using fun v => height_range (H v) (bounded v).1 (bounded v).2
    refine ⟨r,h,?_,?_⟩
    · intro v
      unfold One
      rw [val v]
      change A v (paint P.ref r H v)=true ∧ tagV req v (paint P.ref r H v)
      rw [← fc v]
      exact ⟨aok v,tv v⟩
    have ori (u v : Fin n) : Oriented P req S M u v (h u) (h v) := by
      refine ⟨fun e => by rw [val u,val v]; exact edge u v e,?_⟩
      rintro e rfl rfl
      obtain ⟨_,_,ok,mm,net⟩ := cgood e
      obtain ⟨j,wj,eqj⟩ := waysFromWord (S e) (c e) (P.b e) ok
      refine ⟨k e,j,(en_iff _ _ _ _).mpr ⟨mm,tw e⟩,wj,?_⟩
      have tel := sum_telescope f P.ref H (P.p e) (P.d e) (fun i hi => by
        have ev := route e i hi
        rw [fc,fc]
        exact (paintEdge P.ref r H _ _ (refE _ _ ev) (edge _ _ ev)).2)
      change pathSum (fun a b => direction (f a) (f b)) (P.p e) (P.d e)=
        baseRise P e+2*(H (stopSite P e)-H (startSite P e)) at tel
      rw [val,val]
      omega
    exact fun u v => ⟨ori u v,ori v u⟩

end PEqualNP.Outside.L_lib_2578

namespace PEqualNP.Outside.L_lib_2578.Pack
abbrev Inputs (n q B K : Nat) := 3*n+2*q*B+q*(2*K+1)+2

private abbrev Raw (n q B K : Nat) := n*3+q*(B*2)+q*(2*K+1)+2

private theorem layout (n q B K : Nat) : Raw n q B K = Inputs n q B K := by
  unfold Raw Inputs
  ring

private def flat {a b : Nat} (f : Fin a → Fin b → Bool) (i : Fin (a*b)) : Bool :=
  f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem flat_list {a b : Nat} (f : Fin a → Fin b → Bool) :
    List.ofFn (flat f) = (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have entry : flat f (finProdFinEquiv (i,j)) = f i j := by simp [flat]
  convert entry using 2
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm])

def addrA {n q B K : Nat} (v : Fin n) (a : Fin 3) : Fin (Inputs n q B K) :=
  Fin.cast (layout ..) (Fin.castAdd 2 (Fin.castAdd (q*(2*K+1))
    (Fin.castAdd (q*(B*2)) (finProdFinEquiv (v,a)))))

def addrS {n q B K : Nat} (e : Fin q) (t : Fin B) (sign : Fin 2) : Fin (Inputs n q B K) :=
  Fin.cast (layout ..) (Fin.castAdd 2 (Fin.castAdd (q*(2*K+1))
    (Fin.natAdd (n*3) (finProdFinEquiv (e,finProdFinEquiv (t,sign))))))

def addrM {n q B K : Nat} (e : Fin q) (k : Fin (2*K+1)) : Fin (Inputs n q B K) :=
  Fin.cast (layout ..) (Fin.castAdd 2 (Fin.natAdd (n*3+q*(B*2)) (finProdFinEquiv (e,k))))

private def raw {n q B K : Nat} (A : Fin n → Fin 3 → Bool) (S : Fin q → Fin B → Fin 2 → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) : Fin (Raw n q B K) → Bool :=
  Fin.append (Fin.append (Fin.append (flat A) (flat (fun e => flat (S e)))) (flat M))
    (fun i : Fin 2 => decide (i.val=1))

def pack {n q B K : Nat} (A : Fin n → Fin 3 → Bool) (S : Fin q → Fin B → Fin 2 → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) (i : Fin (Inputs n q B K)) : Bool :=
  raw A S M (Fin.cast (layout n q B K).symm i)

variable {n q B K : Nat} (A : Fin n → Fin 3 → Bool) (S : Fin q → Fin B → Fin 2 → Bool)
  (M : Fin q → Fin (2*K+1) → Bool)

theorem pack_A (v : Fin n) (a : Fin 3) : pack A S M (addrA v a) = A v a := by
  simp [pack,raw,addrA,flat]
theorem pack_S (e : Fin q) (t : Fin B) (sign : Fin 2) :
    pack A S M (addrS e t sign) = S e t sign := by simp [pack,raw,addrS,flat]
theorem pack_M (e : Fin q) (k : Fin (2*K+1)) : pack A S M (addrM e k) = M e k := by
  simp [pack,raw,addrM,flat]

private theorem cast_list {a b : Nat} (eq : a=b) (f : Fin a → Bool) :
    List.ofFn (fun i => f (Fin.cast eq.symm i)) = List.ofFn f := by subst b; rfl

theorem pack_list : List.ofFn (pack A S M) =
    (List.ofFn (fun v => List.ofFn (A v))).flatten ++
    (List.ofFn (fun e => (List.ofFn (fun t => List.ofFn (S e t))).flatten)).flatten ++
    (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  have ends : List.ofFn (fun i : Fin 2 => decide (i.val=1))=[false,true] := by decide
  rw [show List.ofFn (pack A S M) = List.ofFn (raw A S M) from cast_list (layout ..) _]
  simp only [raw,List.ofFn_fin_append,flat_list,List.append_assoc,ends]

end PEqualNP.Outside.L_lib_2578.Pack


namespace PEqualNP.Outside.L_lib_2578.Arc

abbrev Domains (n m : Nat) := Finset (Fin n × Fin m)
abbrev Rel (n m : Nat) := Fin n → Fin n → Fin m → Fin m → Prop

noncomputable def prune {n m : Nat} (R : Rel n m) (D : Domains n m) : Domains n m := by
  classical
  exact D.filter (fun x => ∀ w, ∃ b, (w,b)∈D ∧ R x.1 w x.2 b)

theorem mem_prune {n m : Nat} (R : Rel n m) (D : Domains n m) (v : Fin n) (a : Fin m) :
    (v,a)∈prune R D ↔ (v,a)∈D ∧ ∀ w, ∃ b, (w,b)∈D ∧ R v w a b := by
  classical
  simp [prune]

noncomputable def layers {n m : Nat} (R : Rel n m) (D : Domains n m) : Nat → Domains n m
  | 0 => D
  | t+1 => prune R (layers R D t)

private theorem decreasing {n m : Nat} (R : Rel n m) (D : Domains n m) :
    prune R D⊆D := fun ⟨u,v⟩ h => ((mem_prune R D u v).mp h).1

private theorem shift_layer {n m : Nat} (R : Rel n m) (D : Domains n m) (t : Nat) :
    layers R D (t+1)=layers R (prune R D) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (prune R) ih

private theorem layers_constant {n m : Nat} (R : Rel n m) (D : Domains n m)
    (h : prune R D=D) (t : Nat) : layers R D t=D := by
  induction t with
  | zero => rfl
  | succ t ih => exact (congrArg (prune R) ih).trans h

private theorem stable {n m : Nat} (R : Rel n m) (D : Domains n m) (t : Nat) (h : D.card≤t) :
    prune R (layers R D t)=layers R D t := by
  induction t generalizing D with
  | zero =>
    have ht : D=∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    exact Finset.Subset.antisymm (decreasing ..) (Finset.empty_subset _)
  | succ t ih =>
    by_cases eq : prune R D=D
    · rw [layers_constant R D eq,eq]
    · rw [shift_layer]
      apply ih
      have hss : prune R D ⊂ D := (decreasing R D).ssubset_of_ne eq
      have hc := Finset.card_lt_card hss
      omega

def Solution {n m : Nat} (R : Rel n m) (D : Domains n m) (f : Fin n → Fin m) :=
  (∀ v, (v,f v)∈D) ∧ ∀ u v, R u v (f u) (f v)

theorem feasible {n m : Nat} (R : Rel n m) (D : Domains n m)
    (sym : ∀ u v a b, R u v a b → R v u b a)
    (closed : ∀ u v a b a' b', R u v a b → R u v a' b' →
      R u v (min a a') (min b b')) :
    (∀ v : Fin n, ∃ a, (v,a)∈layers R D (n*m)) ↔ ∃ f, Solution R D f := by
  classical
  let S := layers R D (n*m)
  have sub (t : Nat) : layers R D t⊆D := by
    induction t with
    | zero => exact fun _ h => h
    | succ t ih => exact (decreasing R _).trans ih
  constructor
  · intro h
    let dom (v : Fin n) := Finset.univ.filter fun a : Fin m => (v,a)∈S
    have char (v : Fin n) (a : Fin m) : a∈dom v ↔ (v,a)∈S := by simp [dom]
    have ne (v : Fin n) : (dom v).Nonempty := by
      obtain ⟨a,ha⟩ := h v
      exact ⟨a,(char v a).mpr ha⟩
    let f (v : Fin n) := (dom v).min' (ne v)
    have inside (v) : (v,f v)∈S := (char v _).mp ((dom v).min'_mem (ne v))
    have least (v a) (ha : (v,a)∈S) : f v≤a := (dom v).min'_le a ((char v a).mpr ha)
    have eq : prune R S=S := by
      apply stable
      simpa using Finset.card_le_univ D
    have arc (u v) : ∃ b,(v,b)∈S ∧ R u v (f u) b := by
      have p : (u,f u)∈prune R S := eq.symm ▸ inside u
      exact ((mem_prune R S _ _).mp p).2 v
    refine ⟨f,fun v => sub _ (inside v),?_⟩
    intro u v
    obtain ⟨b,hb,rb⟩ := arc u v
    obtain ⟨a,ha,ra⟩ := arc v u
    have goal := closed u v (f u) b a (f v) rb (sym v u (f v) a ra)
    simpa [min_eq_left (least u a ha),min_eq_right (least v b hb)] using goal
  · rintro ⟨f,hf,hr⟩
    have alive (t : Nat) (v : Fin n) : (v,f v)∈layers R D t := by
      induction t generalizing v with
      | zero => exact hf v
      | succ t ih => exact (mem_prune R _ _ _).mpr ⟨ih v,fun w => ⟨f w,ih w,hr v w⟩⟩
    exact fun v => ⟨f v,alive _ v⟩

end PEqualNP.Outside.L_lib_2578.Arc


namespace PEqualNP.Outside.L_lib_2578

open Finset
open scoped Classical

abbrev Unary (N n m : Nat) := Fin n → Fin m → PredFn N
abbrev Binary (N n m : Nat) := Fin n → Fin n → Fin m → Fin m → PredFn N

def arcNext {N n m : Nat} (R : Binary N n m) (U : Unary N n m) : Unary N n m :=
  fun v a x => U v a x ∧ ∀ w, ∃ b, U w b x ∧ R v w a b x

def arcLayer {N n m : Nat} (R : Binary N n m) (U : Unary N n m) : Nat → Unary N n m
  | 0 => U
  | t+1 => arcNext R (arcLayer R U t)

def arcCost (n m : Nat) := n*m*(n*(2*m+2)+2)

private theorem arcGrow {N n m : Nat} (B : Bank N) (R : Binary N n m) (U : Unary N n m)
    (hR : ∀ v w a b, B.WireP (R v w a b)) (hU : ∀ v a, B.WireP (U v a)) (t : Nat) :
    B.Grow (t*arcCost n m) (fun C => ∀ v a, C.WireP (arcLayer R U t v a)) := by
  induction t with
  | zero => simpa [arcLayer] using Bank.Grow.pure B hU
  | succ t ih =>
    have h := ih.bind (b:=arcCost n m) (fun C ext known => by
      have build (i : Fin n × Fin m) : C.Build (n*(2*m+2)+2) (arcLayer R U (t+1) i.1 i.2) := by
        have rows := Bank.everyP (fun w : Fin n =>
          Bank.someP (fun b : Fin m => Bank.bothP (Bank.givenP (known w b))
            (Bank.givenP ((hR i.1 w i.2 b).extend ext))))
        exact (Bank.bothP (Bank.givenP (known i.1 i.2)) rows).weaken
          (by simp <;> nlinarith only []) (fun _ => Iff.rfl)
      exact (Bank.collectP build C (fun h => h)).weaken
        (by simp [arcCost]) (fun _ h v a => h (v,a)))
    exact h.weaken (by rw [Nat.succ_mul]) (fun _ h => h)

private theorem wireOr {N : Nat} {P Q : PredFn N} {B : Bank N} {c d : Nat}
    (h : B.Build c P) (g : B.Build d Q) : B.Build (c+(d+1)) (fun x => P x ∨ Q x) := by
  intro C ex
  apply (h C ex).bind
  rintro D ed ⟨f,hf,pf⟩
  apply (g D (fun h => ed (ex h))).bind
  rintro E ee ⟨f',hf',pf'⟩
  exact (Bank.orWire (hf.extend ee) hf').weaken le_rfl
    (fun C w => ⟨_,w,fun x => by simp [pf,pf']⟩)

private theorem pathGrow {N B : Nat} (base : Bank N)
    (s : (Fin N → Bool) → StepMenu) (input : ∀ t (ht : t<B) (pos : Bool),
      base.Build 0 (fun x => s x t pos=true)) (b : Nat) (hb : b≤B) :
    base.Grow ((b+1)*((B+1)*4)) (fun C =>
      ∀ j : Fin (B+1), C.WireP (fun x => ways (s x) b j.val)) := by
  induction b with
  | zero =>
    have build (j : Fin (B+1)) : base.Build 1 (fun x => ways (s x) 0 j.val) :=
      Bank.staticP _ (j.val=0)
    exact (Bank.collectP build base (fun h => h)).weaken (by simp <;> omega) (fun _ h => h)
  | succ b ih =>
    have prev := ih (by omega)
    have next := prev.bind (b:=(B+1)*4) (fun C ext old => by
      have lit (t : Bool) : C.Build 0 (fun x => s x b t=true) :=
        fun D de => input b (by omega) t D (fun hh => de (ext hh))
      have mem (j : Fin (B+1)) : C.Build 4 (fun x => ways (s x) (b+1) j.val) := by
        have left := Bank.bothP (lit false) (Bank.givenP (old j))
        by_cases pos : 0<j.val
        · let j' : Fin (B+1) := ⟨j.val-1,by have := j.isLt; omega⟩
          have right := Bank.bothP (lit true) (Bank.givenP (old j'))
          exact (wireOr left right).weaken (by decide) (fun x => by simp [ways,j',pos])
        · exact left.weaken (by decide) (fun x => by simp [ways,pos])
      exact (Bank.collectP mem C (fun h => h)).weaken (by simp) (fun _ h => h))
    exact next.weaken (by nlinarith only []) (fun _ h => h)


abbrev Raw (n q B K : Nat) := Fin (Pack.Inputs n q B K) → Bool

def readA {n q B K : Nat} (x : Raw n q B K) (v : Fin n) (a : Fin 3) := x (Pack.addrA v a)
def readS {n q B K : Nat} (x : Raw n q B K) (e : Fin q) (t : Fin B) (s : Fin 2) :=
  x (Pack.addrS e t s)
def readM {n q B K : Nat} (x : Raw n q B K) (e : Fin q) (k : Label K) := x (Pack.addrM e k)

def wordCost (B : Nat) := (B+1)*((B+1)*4)
def conditionCost (B K : Nat) :=
  let keys := (2*K+1)*(B+1)
  keys*(wordCost B+5)+(keys+1)
def orientCost (q B K : Nat) := 1+(q*conditionCost B K+(q+1)+1)
def pairCost (q B K : Nat) := orientCost q B K+(orientCost q B K+1)

private theorem word_bank {n q B K : Nat} (e : Fin q) (b : Nat) (hb : b≤B) (j : Fin (B+1)) :
    (Bank.empty (Pack.Inputs n q B K)).Build (wordCost B)
      (fun x => ways (InputStep (readS x) e) b j.val) := by
  intro C ext
  have inp (t : Nat) (ht : t<B) (p : Bool) : C.Build 0
      (fun x => InputStep (readS x) e t p=true) := by
    intro D de
    have lit := Bank.literalP (Pack.addrS (n:=n) (q:=q) (B:=B) (K:=K) e ⟨t,ht⟩ (if p then 1 else 0))
    exact (lit D (fun h => de (ext h))).weaken le_rfl
      (fun _ h => h.congr (fun x => by simp [InputStep,readS,ht]))
  exact (pathGrow C _ inp b hb).weaken (Nat.mul_le_mul_right _ (by omega)) (fun _ w => w j)

private theorem path_bank {n q B K : Nat} (e : Fin q) (req : Asked n q K)
    (b : Nat) (hb : b≤B) (r δ : Int) :
    (Bank.empty (Pack.Inputs n q B K)).Build (conditionCost B K)
      (fun x => pathOK (InputStep (readS x) e) (enabled req (readM x) e) b K r δ) := by
  classical
  let base := Bank.empty (Pack.Inputs n q B K)
  have choice (w : Label K × Fin (B+1)) : base.Build (wordCost B+5) (fun x =>
      readM x e w.1=true ∧ (tagW req e w.1 ∧ 2*(w.2.val:Int)-b=r+2*δ+6*((w.1.val:Int)-K)) ∧
      ways (InputStep (readS x) e) b w.2.val) := by
    have lit := Bank.literalP (Pack.addrM (n:=n) (B:=B) e w.1)
    have fixed := Bank.staticP base (tagW req e w.1 ∧ 2*(w.2.val:Int)-b=r+2*δ+6*((w.1.val:Int)-K))
    exact (Bank.bothP lit (Bank.bothP fixed (word_bank e b hb w.2))).weaken (by omega) (fun _ => Iff.rfl)
  apply (Bank.someP choice).weaken
  · simp [conditionCost,Label]
  · intro x
    constructor
    · rintro ⟨⟨k,j⟩,hm,⟨tag,eq⟩,way⟩
      exact ⟨k,j.val,(en_iff _ _ _ _).mpr ⟨hm,tag⟩,way,eq⟩
    · rintro ⟨k,j,hm,way,eq⟩
      have high := ((rangeWays _ _ _).mp way).2.2
      have bnd := upperBound (InputStep (readS x) e) b
      exact ⟨⟨k,⟨j,by omega⟩⟩,((en_iff _ _ _ _).mp hm).1,⟨((en_iff _ _ _ _).mp hm).2,eq⟩,way⟩

private theorem orient_bank {n q B K : Nat} (P : Instance n q B K) (hb : ∀ e, P.b e≤B)
    (req : Asked n q K) (u v : Fin n) (a z : Val n) :
    (Bank.empty (Pack.Inputs n q B K)).Build (orientCost q B K) (fun x =>
      Oriented P req (InputStep (readS x)) (readM x) u v a z) := by
  classical
  let base := Bank.empty (Pack.Inputs n q B K)
  have per (e : Fin q) : base.Build (conditionCost B K) (fun x => startSite P e=u → stopSite P e=v →
      pathOK (InputStep (readS x) e) (enabled req (readM x) e) (P.b e) K (baseRise P e) (height z-height a)) := by
    by_cases hit : startSite P e=u ∧ stopSite P e=v
    · exact (path_bank e req (P.b e) (hb e) (baseRise P e) (height z-height a)).weaken le_rfl
        (fun x => by simp [hit.1,hit.2])
    · exact (Bank.staticP base True).weaken (by dsimp [conditionCost]; omega)
        (fun x => by aesop)
  exact (Bank.bothP (Bank.staticP base (P.E u v → coreEdge P.ref u v (height a) (height z)))
    (Bank.everyP per)).weaken (by simp [orientCost]) (fun _ => Iff.rfl)

private theorem pair_bank {n q B K : Nat} (P : Instance n q B K) (hb : ∀ e, P.b e≤B)
    (req : Asked n q K) (u v : Fin n) (a z : Val n) :
    (Bank.empty (Pack.Inputs n q B K)).Build (pairCost q B K) (fun x =>
      Pair P req (InputStep (readS x)) (readM x) u v a z) :=
  Bank.bothP (orient_bank P hb req u v a z) (orient_bank P hb req v u z a)

private theorem one_bank {n q B K : Nat} (P : Instance n q B K) (req : Asked n q K)
    (r : Fin 3) (v : Fin n) (a : Val n) :
    (Bank.empty (Pack.Inputs n q B K)).Build 2 (fun x => One P req r (readA x) v a) := by
  let c := shade ((r.val:Int)+(P.ref v).val+2*height a)
  exact Bank.bothP (Bank.literalP (Pack.addrA v c)) (Bank.staticP _ (tagV req v c))


def runCost (n q B K : Nat) := let m := 2*n+1
  n*n*m*m*pairCost q B K + (n*m*2 + (n*m*arcCost n m+(n*(m+1)+(n+1))))

def runBit {n q B K : Nat} (P : Instance n q B K) (req : Asked n q K) (r : Fin 3) :
    PredFn (Pack.Inputs n q B K) := fun x =>
  let R : Binary (Pack.Inputs n q B K) n (2*n+1) := fun u v a b x =>
    Pair P req (InputStep (readS x)) (readM x) u v a b
  let U : Unary (Pack.Inputs n q B K) n (2*n+1) := fun v a x => One P req r (readA x) v a
  ∀ v, ∃ a, arcLayer R U (n*(2*n+1)) v a x

private theorem run_bank {n q B K : Nat} (P : Instance n q B K) (hb : ∀ e, P.b e≤B)
    (req : Asked n q K) (r : Fin 3) :
    (Bank.empty (Pack.Inputs n q B K)).Build (runCost n q B K) (runBit P req r) := by
  classical
  let N := Pack.Inputs n q B K
  let m := 2*n+1
  let R : Binary N n m := fun u v a b x => Pair P req (InputStep (readS x)) (readM x) u v a b
  let U : Unary N n m := fun v a x => One P req r (readA x) v a
  let binder := Fin n × Fin n × Val n × Val n
  have initR (s : binder) : (Bank.empty N).Build (pairCost q B K) (R s.1 s.2.1 s.2.2.1 s.2.2.2) :=
    pair_bank P hb req _ _ _ _
  have initU (s : Fin n × Val n) : (Bank.empty N).Build 2 (U s.1 s.2) := one_bank P req r _ _
  intro C ext
  have whole := (Bank.collectP initR C ext).bind (fun D ed hr =>
    (Bank.collectP initU D (fun h => ed (ext h))).bind (fun F ef hu =>
      (arcGrow F R U (fun v w a b => (hr (v,w,a,b)).extend ef) (fun v a => hu (v,a)) (n*m)).bind
        (fun G _ known => (Bank.everyP (fun v : Fin n =>
          Bank.someP (fun a : Val n => Bank.givenP (known v a)))) G (fun h => h))))
  exact whole.weaken (by simp [binder,Fintype.card_prod,Val,runCost,m,Nat.mul_assoc])
    (fun _ h => h)

private theorem run_sem {n q B K : Nat} (P : Instance n q B K) (req : Asked n q K)
    (r : Fin 3) (x : Raw n q B K) (gap : ∀ e, Gap (readM x e) (freeAt (InputStep (readS x) e) (P.b e))) :
    runBit P req r x ↔ ∃ h : Fin n → Val n, (∀ v, One P req r (readA x) v (h v)) ∧
      ∀ u v, Pair P req (InputStep (readS x)) (readM x) u v (h u) (h v) := by
  classical
  let N := Pack.Inputs n q B K
  let m := 2*n+1
  let R : Binary N n m := fun u v a b x => Pair P req (InputStep (readS x)) (readM x) u v a b
  let U : Unary N n m := fun v a x => One P req r (readA x) v a
  let rel : Arc.Rel n m := fun u v a b => R u v a b x
  let D : Arc.Domains n m := Finset.univ.filter (fun p => U p.1 p.2 x)
  have mem (v : Fin n) (a : Val n) : (v,a)∈D ↔ U v a x := by simp [D]
  have layers (t : Nat) (v : Fin n) (a : Val n) :
      (v,a)∈Arc.layers rel D t ↔ arcLayer R U t v a x := by
    induction t generalizing v a with
    | zero => exact mem v a
    | succ t ih =>
      simp only [Arc.layers,Arc.mem_prune,ih,arcLayer,arcNext,rel]
  have feasible := Arc.feasible rel D (fun u v a b h => ⟨h.2,h.1⟩)
    (fun u v a b a' b' h h' => pairClosed P req _ _ gap u v a b a' b' h h')
  change (∀ v, ∃ a, arcLayer R U (n*m) v a x) ↔ _
  constructor
  · intro h
    have ok : ∀ v, ∃ a, (v,a)∈Arc.layers rel D (n*m) := by
      intro v; obtain ⟨a,ha⟩ := h v; exact ⟨a,(layers _ _ _).mpr ha⟩
    obtain ⟨hh,hu,hr⟩ := feasible.mp ok
    exact ⟨hh,fun v => (mem _ _).mp (hu v),hr⟩
  · rintro ⟨hh,hu,hr⟩
    have ok := feasible.mpr ⟨hh,fun v => (mem _ _).mpr (hu v),hr⟩
    intro v
    obtain ⟨a,ha⟩ := ok v
    exact ⟨a,(layers _ _ _).mp ha⟩

private theorem scalarCost (t : Nat) (ht : 0<t) :
    (1+(t*3+t*(2*t+1)))*(3*runCost t t t t+4)≤(32*t)^16 := by
  obtain ⟨w,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  subst t
  dsimp [runCost,arcCost,pairCost,orientCost,conditionCost,wordCost]
  try simp only [Nat.succ_eq_add_one]
  ring_nf
  omega

private theorem totalCost (n q B K : Nat) :
    (1+(n*3+q*(2*K+1)))*(3*runCost n q B K+4)≤(32*(n+q+B+K+2))^16 := by
  let t := n+q+B+K+2
  have hn : n≤t := by dsimp [t]; omega
  have hq : q≤t := by dsimp [t]; omega
  have hb : B≤t := by dsimp [t]; omega
  have hk : K≤t := by dsimp [t]; omega
  apply le_trans _ (scalarCost t (by dsimp [t]; omega))
  dsimp [runCost,arcCost,pairCost,orientCost,conditionCost,wordCost]
  gcongr


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem buildCircuit {n q B K : Nat} (P : Instance n q B K) (hb : ∀ e, P.b e≤B) :
    ∃ (G : Circuit) (vc : Fin n → Fin 3 → Nat) (ew : Fin q → Label K → Nat),
      Monotone2 G ∧ ReadsBack (Pack.Inputs n q B K) G ∧ G.size≤(32*(n+q+B+K+2))^16 ∧
      G.output<Pack.Inputs n q B K+G.size ∧ (∀ v a, vc v a<Pack.Inputs n q B K+G.size) ∧
      (∀ e k, ew e k<Pack.Inputs n q B K+G.size) ∧
      ∀ (A : Fin n→Fin 3→Bool) (S : Fin q→Fin B→Fin 2→Bool) (M : Fin q→Label K→Bool),
        (∀ e, Gap (M e) (freeAt (InputStep S e) (P.b e))) →
        ∀ req : Asked n q K, (G.wires (List.ofFn (Pack.pack A S M))).getD
          (match req with | .inl _ => G.output | .inr (.inl (v,a)) => vc v a | .inr (.inr (e,k)) => ew e k)
          false=true ↔ Model P req A (InputStep S) M := by
  classical
  let N := Pack.Inputs n q B K
  let base := Bank.empty N
  have make (req : Asked n q K) : base.Build (3*runCost n q B K+4)
      (fun x => ∃ r, runBit P req r x) := by
    exact (Bank.someP (fun r : Fin 3 => run_bank P hb req r)).weaken (by simp) (fun _ => Iff.rfl)
  obtain ⟨D,_,cost,hW⟩ := Bank.collectP make base (fun h => h)
  choose f hf spec using hW
  choose dep hd using hf
  choose out hout hdep hval using hd
  let G : Circuit := ⟨D.gates,out (.inl ())⟩
  have bound : G.size≤(32*(n+q+B+K+2))^16 := by
    change D.gates.length≤_
    apply le_trans cost
    simpa [base,Bank.empty,Asked,Label,Fintype.card_prod] using totalCost n q B K
  refine ⟨G,fun v a => out (.inr (.inl (v,a))),fun e k => out (.inr (.inr (e,k))),
    D.mono,D.back,bound,hout _,fun _ _ => hout _,fun _ _ => hout _,?_⟩
  intro A S M gap req
  let x := Pack.pack A S M
  have ra : readA x=A := by funext v a; exact Pack.pack_A ..
  have rs : readS x=S := by funext e t s; exact Pack.pack_S ..
  have rm : readM x=M := by funext e k; exact Pack.pack_M ..
  have gg : ∀ e, Gap (readM x e) (freeAt (InputStep (readS x) e) (P.b e)) := by simpa [rs,rm] using gap
  have verdict : D.val (out req) x=true ↔ Model P req A (InputStep S) M := by
    rw [hval,spec]
    unfold Model
    apply exists_congr
    intro r
    simpa only [ra,rs,rm] using run_sem P req r x gg
  rcases req with ⟨⟩|⟨v,a⟩|⟨e,k⟩ <;> exact verdict


private theorem free_fin {q B} (S : Fin q → Fin B → Fin 2 → Bool) (e : Fin q) (b : Nat) (hb : b≤B) :
    freeAt (InputStep S e) b =
      (Finset.univ.filter (fun t : Fin B => t.val<b ∧ S e t 0=true ∧ S e t 1=true)).card := by
  classical
  symm
  unfold freeAt
  apply Finset.card_bij (fun (t : Fin B) _ => t.val)
  · intro t ht
    obtain ⟨_,lt,neg,pos⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,by
      simpa [InputStep,t.isLt] using And.intro neg pos⟩
  · intro t _ u _ eq
    exact Fin.ext eq
  · intro i hi
    obtain ⟨bound,neg,pos⟩ := Finset.mem_filter.mp hi
    have ib := Finset.mem_range.mp bound
    have ii : i<B := by omega
    exact ⟨⟨i,ii⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ib,
      by simpa [InputStep,ii] using neg,by simpa [InputStep,ii] using pos⟩,rfl⟩

private theorem steps_fin {q B} (S : Fin q → Fin B → Fin 2 → Bool) (e : Fin q) (b : Nat)
    (hb : b≤B) (c : Nat → Fin 3) :
    goodSteps (InputStep S e) c b ↔ ∀ t : Fin B, t.val<b → c t.val≠c (t.val+1) ∧
        S e t (if direction (c t.val) (c (t.val+1))=1 then 1 else 0)=true := by
  constructor
  · intro h t ht
    obtain ⟨ne,ok⟩ := h t.val ht
    refine ⟨ne,?_⟩
    by_cases sign : direction (c t.val) (c (t.val+1))=1 <;> simpa [InputStep,t.isLt,sign] using ok
  · intro h i hi
    have ib : i<B := by omega
    obtain ⟨ne,ok⟩ := h ⟨i,ib⟩ hi
    refine ⟨ne,?_⟩
    by_cases sign : direction (c i) (c (i+1))=1 <;> simpa [InputStep,ib,sign] using ok

private theorem req_none {n q K} (f : Fin n → Fin 3) (k : Fin q → Label K) :
    Requested (.inl ()) f k ↔ True := by simp [Requested,tagV,tagW]
private theorem req_vertex {n q K} (f : Fin n → Fin 3) (k : Fin q → Label K) (v a) :
    Requested (.inr (.inl (v,a))) f k ↔ f v=a := by simp [Requested,tagV,tagW]
private theorem req_edge {n q K} (f : Fin n → Fin 3) (k : Fin q → Label K) (e l) :
    Requested (.inr (.inr (e,l))) f k ↔ k e=l := by simp [Requested,tagV,tagW]
private theorem sameIte {α : Sort u} {p : Prop} [d : Decidable p] (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

private theorem sameFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun i => Classical.propDecidable (p i)) s := by
  rw [Subsingleton.elim d (fun i => Classical.propDecidable (p i))]


end PEqualNP.Outside.L_lib_2578

open PEqualNP.Outside.L_lib_2578 in
theorem PEqualNP.Outside.L_lib_2578 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q B K : Nat, 0 < n →
  let V := Fin n
  let I := Fin q
  let J := Fin (2*K+1)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let walk := fun (c : Nat → Fin 3) (l : Nat) => ∑ i ∈ Finset.range l, step (c i) (c (i+1))
  ∀ (E : V → V → Prop) (ref : V → Fin 3) (o : V),
    (∀ u v, E u v → E v u) → (∀ u v, E u v → ref u ≠ ref v) →
    (∀ v, ∃ l < n, ∃ p : Nat → V, p 0 = o ∧ p l = v ∧ ∀ i < l, E (p i) (p (i+1))) →
    ∀ (b d : I → Nat) (p : I → Nat → V),
      (∀ e, 0 < b e ∧ b e ≤ B ∧ b e % 2 = d e % 2 ∧ ∀ i < d e, E (p e i) (p e (i+1))) →
      let N := n+q+B+K+2
      let inputs := 3*n+2*q*B+q*(2*K+1)+2
      ∃ (G : PEqualNP.CircuitLowerBounds.Circuit) (vc : V → Fin 3 → Nat) (ew : I → J → Nat),
        PEqualNP.MetaComplexity.Monotone2 G ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs G ∧
        G.size ≤ (32*N)^16 ∧ G.output < inputs+G.size ∧
        (∀ v a, vc v a < inputs+G.size) ∧ (∀ e k, ew e k < inputs+G.size) ∧
        ∀ (A : V → Fin 3 → Bool) (S : I → Fin B → Fin 2 → Bool) (M : I → J → Bool),
          let free := fun e => (Finset.univ.filter (fun t : Fin B =>
            t.val < b e ∧ S e t 0 = true ∧ S e t 1 = true)).card
          let bits := (List.ofFn (fun v => List.ofFn (A v))).flatten ++
            (List.ofFn (fun e => (List.ofFn (fun t => List.ofFn (S e t))).flatten)).flatten ++
            (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
          let wires := G.wires bits
          let good := fun (f : V → Fin 3) (k : I → J) =>
            (∀ v, A v (f v) = true) ∧ (∀ u v, E u v → f u ≠ f v) ∧
            (∀ l (z : Nat → V), z 0 = z l → (∀ i < l, E (z i) (z (i+1))) →
              walk (fun i => f (z i)) l = walk (fun i => ref (z i)) l) ∧
            ∃ c : I → Nat → Fin 3, ∀ e, c e 0 = f (p e 0) ∧ c e (b e) = f (p e (d e)) ∧
              (∀ t : Fin B, t.val < b e → c e t.val ≠ c e (t.val+1) ∧
                S e t (if step (c e t.val) (c e (t.val+1)) = 1 then 1 else 0) = true) ∧
              M e (k e) = true ∧ walk (c e) (b e) - walk (fun i => f (p e i)) (d e) =
                6*(((k e).val : Int)-(K : Int))
          (∀ e (a z : J), a.val < z.val → M e a = true → M e z = true →
            (∀ j : J, a.val < j.val → j.val < z.val → M e j = false) →
            3*(z.val-a.val) ≤ free e+1) →
          (wires.getD G.output false = true ↔ ∃ f k, good f k) ∧
          (∀ v a, wires.getD (vc v a) false = true ↔ ∃ f k, good f k ∧ f v = a) ∧
          (∀ e a, wires.getD (ew e a) false = true ↔ ∃ f k, good f k ∧ k e = a) := by
  classical
  dsimp only
  intro n q B K _hn E ref o sym refE conn b d p paths
  let P : Instance n q B K := ⟨E,ref,o,b,d,p⟩
  have hb (e) : b e≤B := (paths e).2.1
  obtain ⟨G,vc,ew,mono,back,size,out,vertices,edges,checks⟩ := buildCircuit P hb
  refine ⟨G,vc,ew,mono,back,size,out,vertices,edges,?_⟩
  intro A S M
  try dsimp only
  intro gap
  have gap' e : Gap (M e) (freeAt (InputStep S e) (b e)) := by
    rw [free_fin S e (b e) (hb e)]
    simpa only [Gap,sameFilter] using gap e
  have check (req : Asked n q K) := (checks A S M gap' req).trans
    (model_iff P sym refE conn (fun e => (paths e).2.2.2) req A (InputStep S) M)
  have phys (e : Fin q) := steps_fin S e (b e) (hb e)
  refine ⟨?_,fun v a => ?_,fun e l => ?_⟩
  · simpa only [Pack.pack_list,req_none,and_true,Good,Route,wordRise,pathSum,startSite,stopSite,P,phys,direction,sameIte]
      using check (.inl ())
  · simpa only [Pack.pack_list,req_vertex,Good,Route,wordRise,pathSum,startSite,stopSite,P,phys,direction,sameIte]
      using check (.inr (.inl (v,a)))
  · simpa only [Pack.pack_list,req_edge,Good,Route,wordRise,pathSum,startSite,stopSite,P,phys,direction,sameIte]
      using check (.inr (.inr (e,l)))




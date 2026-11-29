import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.Range
import Mathlib.Order.MinMax
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Preorder.Finite
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3055
-- Gate assembly adapted from the checked L-lib-2828 and public PR #66583.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  mono : FanInTwo ⟨gates,0⟩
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

def empty (n : Nat) : Bank n := ⟨[],by simp [FanInTwo],by simp [ReadsBack]⟩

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
    (ok : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ g.inputs.length ≤ 2)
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

namespace Bank
theorem notWire {n} {B : Bank n} {f : BitFn n} (existing : B.Wire f) :
    B.Grow 1 (fun D => D.Wire (fun x=> !(f x))) := by
  obtain ⟨d,i,hi,di,eval⟩ := existing
  have step := B.gate ⟨.not,[i]⟩ d (by simp) (by simp [hi]) (by simp [di])
  apply step.weaken le_rfl
  intro D h
  exact ⟨d+1,by simpa [GateOp.eval,eval] using h⟩

theorem notP {n} {B : Bank n} {c} {P : PredFn n} (wire : B.Build c P) :
    B.Build (c+1) (fun x => ¬P x) := by
  intro C ext
  apply (wire C ext).bind
  rintro D _ ⟨f,hf,eq⟩
  apply (notWire hf).weaken le_rfl
  intro E h
  refine ⟨_,h,?_⟩
  intro x
  have e := eq x
  cases hh : f x <;> simp_all

theorem orP {n} {B : Bank n} {c d} {P Q : PredFn n} (w : B.Build c P) (v : B.Build d Q) :
    B.Build (c+(d+1)) (fun x=>P x ∨ Q x) := by
  intro C ext
  apply (w C ext).bind
  rintro D de ⟨f,hf,ef⟩
  apply (v D (fun h=>de (ext h))).bind
  rintro E ee ⟨g,hg,eg⟩
  exact (orWire (hf.extend ee) hg).weaken le_rfl
    (fun _ h=> ⟨_,h,fun x=>by simp [ef,eg]⟩)
end Bank

private def seen {n : Nat} (order : Fin n → Fin n) (t : Nat) (x : Fin n → Bool) : Prop :=
  ∃ i : Fin n, i.val<t ∧ x (order i)=true

private theorem scan {n : Nat} (B : Bank n) (base : (Bank.empty n).Ext B) (order : Fin n → Fin n)
    (t : Nat) (lim : t≤n) : B.Grow (t+1) (fun D=>∀ q≤t,D.WireP (seen order q)) := by
  induction t with
  | zero =>
    exact ((Bank.staticP B False) B (fun h=>h)).weaken (by omega)
      (fun C h q hq=>h.congr (fun _=>by simp [seen,show q=0 by omega]))
  | succ t ih =>
    let i : Fin n := ⟨t,by omega⟩
    have lower := ih (by omega)
    have step := lower.bind (b:=1) (q:=fun D=>∀ q≤t+1,D.WireP (seen order q)) (by
      intro C ext old
      have input : C.WireP (fun x=>x (order i)=true) :=
        ⟨fun x=>x (order i), Bank.literal (fun h=>ext (base h)) (order i),fun _=>Iff.rfl⟩
      have add := Bank.orP (Bank.givenP (old t le_rfl)) (Bank.givenP input)
      obtain ⟨D,sub,cost,last⟩ := add C (fun h=>h)
      refine ⟨D,sub,by omega,?_⟩
      intro q hq
      by_cases h : q≤t
      · exact (old q h).extend sub
      · have tq : q=t+1 := by omega
        subst q
        apply last.congr
        intro x
        constructor
        · rintro (⟨j,lt,hj⟩|hj)
          · exact ⟨j,by omega,hj⟩
          · exact ⟨i,by dsimp [i];omega,hj⟩
        · rintro ⟨j,lt,hj⟩
          by_cases a : j.val<t
          · exact Or.inl ⟨j,a,hj⟩
          · have e : j=i := Fin.ext (by dsimp [i];omega)
            exact Or.inr (e ▸ hj))
    exact step

private def threshold {n : Nat} (hi : Bool) (t : Nat) (x : Fin n → Bool) : Prop :=
  if hi then seen Fin.rev (n-t) x else ¬seen id (min t n) x

private theorem threshold_spec {n} (S : Finset (Fin n)) (hne : S.Nonempty) (hi : Bool) (t : Nat) :
    threshold hi t (fun v=>decide (v∈S)) ↔ t≤(if hi then (S.max' hne).val else (S.min' hne).val) := by
  cases hi
  · simp only [threshold,Bool.false_eq_true,ite_false,seen,id_eq,decide_eq_true_eq]
    constructor
    · intro h
      by_contra! bad
      exact h ⟨S.min' hne,lt_min bad (S.min' hne).isLt,S.min'_mem _⟩
    · rintro h ⟨v,hv,hS⟩
      have lb : (S.min' hne).val≤v.val := S.min'_le _ hS
      have ht := lt_of_lt_of_le hv (min_le_left t n)
      omega
  · simp only [threshold,ite_true,seen,decide_eq_true_eq]
    constructor
    · rintro ⟨i,ib,mem⟩
      have hb : i.rev.val≤(S.max' hne).val := S.le_max' _ mem
      simp only [Fin.val_rev] at hb
      have := i.isLt
      omega
    · intro h
      refine ⟨(S.max' hne).rev,?_,by simpa using S.max'_mem hne⟩
      simp only [Fin.val_rev]
      have := (S.max' hne).isLt
      omega

private theorem thresholdBank (n : Nat) : (Bank.empty n).Grow (2*(n+1)) (fun D=>
    ∀ b t,D.Build 1 (threshold (n:=n) b t)) := by
  let E := Bank.empty n
  have a := scan E (fun h=>h) id n le_rfl
  apply (a.bind (b:=n+1) (q:=fun D=> ∀ b t,D.Build 1 (threshold (n:=n) b t)) ?_).weaken (by omega) (fun _ h=>h)
  intro C ext old
  obtain ⟨D,sub,cost,last⟩ := scan C ext Fin.rev n le_rfl
  refine ⟨D,sub,cost,?_⟩
  intro b t
  cases b
  · exact (Bank.notP (Bank.givenP ((old (min t n) (min_le_right ..)).extend sub))).weaken
      (by omega) (fun _=>Iff.rfl)
  · exact (Bank.givenP (last (n-t) (by omega))).weaken (by omega) (fun _=>Iff.rfl)

private def addrBit {n : Nat} (hi : Bool) (j : Nat) (x : Fin n → Bool) : Prop :=
  ∃ q : Fin (n/2^j+1), q.val % 2=1 ∧
    threshold hi (q.val*2^j) x ∧ ¬threshold hi ((q.val+1)*2^j) x

private theorem addr_spec {n} (S : Finset (Fin n)) (hne : S.Nonempty) (hi : Bool) (j : Nat) :
    addrBit hi j (fun v=>decide (v∈S)) ↔
      (if hi then (S.max' hne).val else (S.min' hne).val).testBit j=true := by
  let value := if hi then (S.max' hne).val else (S.min' hne).val
  have lt : value<n := by cases hi <;> simp only [value,ite_true,Bool.false_eq_true,ite_false] <;> exact Fin.isLt _
  have pos : 0<2^j := by positivity
  simp only [addrBit,threshold_spec S hne hi,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  change (∃ q : Fin (n/2^j+1), q.val % 2=1 ∧ q.val*2^j≤value ∧ ¬(q.val+1)*2^j≤value) ↔ value/2^j % 2=1
  constructor
  · rintro ⟨q,odd,lo,hi⟩
    have a : q.val≤value/2^j := (Nat.le_div_iff_mul_le pos).mpr lo
    have b : value/2^j<q.val+1 := (Nat.div_lt_iff_lt_mul pos).mpr (not_le.mp hi)
    have z : value/2^j=q.val := by omega
    rwa [z]
  · intro odd
    refine ⟨⟨value/2^j,Nat.lt_succ_of_le (Nat.div_le_div_right lt.le)⟩,odd,Nat.div_mul_le_self _ _,?_⟩
    exact not_le.mpr ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))

private def bCost (n j : Nat) := 10*(n/2^j+1)

private theorem buildBit {n} (B : Bank n) (h : ∀ b t,B.Build 1 (threshold (n:=n) b t))
    (b : Bool) (j : Nat) : B.Build (bCost n j) (addrBit b j) := by
  let single (q : Fin (n/2^j+1)) := Bank.bothP (Bank.staticP B (q.val % 2=1))
    (Bank.bothP (h b (q.val*2^j)) (Bank.notP (h b ((q.val+1)*2^j))))
  apply (Bank.someP single).weaken (d:=bCost n j)
  · simp only [Fintype.card_fin,bCost]
    change (n/2^j+1)*6+((n/2^j+1)+1)≤10*(n/2^j+1)
    generalize n/2^j = z
    omega
  · exact fun _=>Iff.rfl

private theorem geometrical (n d : Nat) :
    (∑ j ∈ Finset.range d, n/2^j) ≤ 2*n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    have term (j : Nat) : n/2^(j+1)=(n/2)/2^j := by rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 2]
    simp only [term,pow_zero,Nat.div_one]
    have := ih (n/2)
    omega

private theorem allBits {n} (B : Bank n) (flags : ∀ b t,B.Build 1 (threshold (n:=n) b t))
    (d : Nat) : B.Grow (2*(∑ j∈Finset.range d, bCost n j))
      (fun D=>∀ j<d,∀ b,D.WireP (addrBit b j)) := by
  induction d with
  | zero => simpa using Bank.Grow.pure B (p:=fun D=>∀ j<0,∀ b,D.WireP (addrBit b j)) (by simp)
  | succ d ih =>
    have step := ih.bind (b:=2*bCost n d) (q:=fun D=>∀ j<d+1,∀ b,D.WireP (addrBit b j)) (by
      intro C ec full
      have more := Bank.collectP (fun b : Bool => buildBit B flags b d) C ec
      obtain ⟨D,cd,cost,hnew⟩ := more
      refine ⟨D,cd,by simpa using cost,?_⟩
      intro j hj b
      by_cases h : j<d
      · exact (full j h b).extend cd
      · have e : j=d := by omega
        exact e ▸ hnew b)
    exact step.weaken (by rw [Finset.sum_range_succ,Nat.mul_add]) (fun _ h=>h)

private theorem encoder (n d : Nat) (hn : 0<n) (hd : d≤n) :
    ∃ (enc : Circuit) (tap : Fin (2*d)→Fin (n+enc.size)), FanInTwo enc ∧ ReadsBack n enc ∧
    enc.size ≤ 64*n ∧ ∀ (S : Finset (Fin n)) (hne : S.Nonempty) (j : Fin (2*d)),
      (enc.wires (List.ofFn (fun v : Fin n=>decide (v∈S)))).getD (tap j).val false =
        (if j.val<d then (S.min' hne).val.testBit j.val else (S.max' hne).val.testBit (j.val-d)) := by
  classical
  obtain ⟨B,_,hb,flags⟩ := thresholdBank n
  obtain ⟨D,_,hh,wires⟩ := allBits B flags d
  have co : (∑ j∈Finset.range d,bCost n j)=10*((∑ j∈Finset.range d,n/2^j)+d) := by
    simp [bCost,Finset.mul_sum,Finset.sum_add_distrib,Nat.mul_add]
    exact Nat.mul_comm _ _
  have old : (Bank.empty n).gates.length=0 := rfl
  have cap := geometrical n d
  have size : D.gates.length≤64*n := by omega
  let E : Circuit := ⟨D.gates,0⟩
  have out (j : Fin (2*d)) : ∃ i : Fin (n+E.size), ∀ (S : Finset (Fin n)) (hne : S.Nonempty),
      D.val i (fun v=>decide (v∈S))=
        if j.val<d then (S.min' hne).val.testBit j.val else (S.max' hne).val.testBit (j.val-d) := by
    let high := decide (d≤j.val)
    let off := if j.val<d then j.val else j.val-d
    have ho : off<d := by dsimp [off]; have := j.isLt; split <;> omega
    obtain ⟨f,⟨z,i,ib,_,ev⟩,correct⟩ := wires off ho high
    refine ⟨⟨i,ib⟩,?_⟩
    intro S hne
    rw [ev]
    have eq := (correct (fun v=>decide (v∈S))).trans (addr_spec S hne high off)
    by_cases hj : j.val<d
    · have highF : high=false := by simp [high,not_le.mpr hj]
      simpa [highF,off,hj] using Bool.eq_iff_iff.mpr eq
    · have highT : high=true := by simp [high,Nat.le_of_not_lt hj]
      simpa [highT,off,hj] using Bool.eq_iff_iff.mpr eq
  choose tap proof using out
  exact ⟨E,tap,D.mono,D.back,size,fun S h j=>proof j S h⟩


end PEqualNP.Outside.L_lib_3055

namespace PEqualNP.Outside.L_lib_3055.SortNet
abbrev Gate := Nat × Nat
abbrev Network := List Gate

def compareAt {α : Type} [LinearOrder α] (x : Nat → α) (g : Gate) (i : Nat) :=
  if i=g.1 then min (x g.1) (x g.2) else if i=g.2 then max (x g.1) (x g.2) else x i

def run {α : Type} [LinearOrder α] (P : Network) (x : Nat → α) : Nat → α := P.foldl compareAt x
def mapped (e : Nat → Nat) (P : Network) : Network := P.map (fun g => (e g.1,e g.2))
@[simp] theorem run_append {α : Type} [LinearOrder α] (P Q : Network) (x : Nat → α) :
    run (P++Q) x = run Q (run P x) := List.foldl_append

theorem onMapped {α : Type} [LinearOrder α] (e : Nat → Nat) (inj : Function.Injective e)
    (P : Network) (x : Nat → α) (i : Nat) : run (mapped e P) x (e i) = run P (x ∘ e) i := by
  induction P generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change run (mapped e gs) (compareAt x (e g.1,e g.2)) (e i) = run gs (compareAt (x ∘ e) g) i
    rw [ih]
    congr 1
    funext a
    simp [compareAt,Function.comp_def,inj.eq_iff]

theorem offMapped {α : Type} [LinearOrder α] (e : Nat → Nat) (P : Network) (x : Nat → α)
    (i : Nat) (outside : ∀ a, e a ≠ i) : run (mapped e P) x i = x i := by
  induction P generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change run (mapped e gs) (compareAt x (e g.1,e g.2)) i = x i
    rw [ih]
    simp [compareAt,Ne.symm (outside g.1),Ne.symm (outside g.2)]

def evenIx (j : Nat) := 2*j
def oddIx (j : Nat) := 2*j+1
def boundary (N : Nat) : Network := (List.range (N-1)).map (fun j => (2*j+1,2*j+2))

def merge : Nat → Network
  | 0 => [(0,1)]
  | d+1 => mapped evenIx (merge d) ++ mapped oddIx (merge d) ++ boundary (2^(d+1))

def sort : Nat → Network
  | 0 => []
  | d+1 => sort d ++ mapped (· + 2^d) (sort d) ++ merge d

@[simp] theorem mapped_length (e : Nat → Nat) (P : Network) : (mapped e P).length=P.length := by simp [mapped]
@[simp] theorem boundary_length (N : Nat) : (boundary N).length = N-1 := by simp [boundary]

theorem merge_cost (d : Nat) : (merge d).length ≤ 2^d*(d+1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [merge,List.length_append,mapped_length,boundary_length]
    rw [pow_succ]
    nlinarith only [ih,Nat.sub_le (2^d*2) 1]

theorem sort_cost (d : Nat) : (sort d).length ≤ 2^d*(d+1)^2 := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [sort,List.length_append,mapped_length]
    rw [pow_succ]
    nlinarith only [ih,merge_cost d,Nat.zero_le (2^d*d),Nat.zero_le (2^d:Nat)]
end PEqualNP.Outside.L_lib_3055.SortNet
namespace PEqualNP.Outside.L_lib_3055.SortNet

private def steps (m : Nat) : Network := (List.range m).map fun j => (2*j+1,2*j+2)
private theorem steps_spec {α : Type} [LinearOrder α] (m : Nat) (x : Nat → α) :
    (∀ j<m, run (steps m) x (2*j+1)=min (x (2*j+1)) (x (2*j+2)) ∧
             run (steps m) x (2*j+2)=max (x (2*j+1)) (x (2*j+2))) ∧
    (∀ t, t=0 ∨ 2*m<t → run (steps m) x t=x t) := by
  induction m with
  | zero => simp [steps,run]
  | succ m ih =>
    have app : steps (m+1) = steps m ++ [(2*m+1,2*m+2)] := by simp [steps,List.range_succ]
    have lastStep (t : Nat) : run (steps (m+1)) x t = compareAt (run (steps m) x) (2*m+1,2*m+2) t := by rw [app,run_append]; rfl
    constructor
    · intro j hj
      by_cases h : j=m
      · subst j
        simp only [lastStep,compareAt,ite_true]
        have neq : 2*m+2 ≠ 2*m+1 := by omega
        simp [neq,ih.2 _ (.inr (by omega : 2*m<2*m+1)),ih.2 _ (.inr (by omega : 2*m<2*m+2))]
      · have jj : j<m := by omega
        have a : 2*j+1≠2*m+1 := by omega
        have b : 2*j+1≠2*m+2 := by omega
        have c : 2*j+2≠2*m+1 := by omega
        have d : 2*j+2≠2*m+2 := by omega
        simpa only [lastStep,compareAt,a,b,c,d,ite_false] using ih.1 j jj
    · intro t ht
      have a : t≠2*m+1 := by omega
      have b : t≠2*m+2 := by omega
      simp only [lastStep,compareAt,a,b,ite_false]
      exact ih.2 _ (by omega)

private theorem finish {N E O : Nat} (Npos : 0<N) (eh : E≤N) (oh : O≤N) (oe : O≤E) (eo : E≤O+2)
    (x : Nat → Bool) (even : ∀ j<N, x (2*j) = decide (E≤j)) (odd : ∀ j<N, x (2*j+1) = decide (O≤j)) :
    ∀ t<2*N, run (boundary N) x t = decide (E+O≤t) := by
  intro t ht
  have st := steps_spec (N-1) x
  change run (steps (N-1)) x t = _
  by_cases z : t=0
  · subst t
    rw [st.2 0 (Or.inl rfl),show x 0=decide (E≤0) from even 0 Npos]
    simp only [decide_eq_decide]; omega
  by_cases last : t=2*N-1
  · have e : t=2*(N-1)+1 := by omega
    rw [st.2 _ (Or.inr (by omega)),e,odd _ (by omega)]
    simp only [decide_eq_decide]; omega
  by_cases parity : t%2=1
  · let j := (t-1)/2
    have a : t=2*j+1 := by dsimp [j]; omega
    have bound : j<N-1 := by omega
    rw [a,(st.1 j bound).1,odd _ (by omega),show 2*j+2=2*(j+1) by omega,even _ (by omega)]
    rw [show decide (E+O≤2*j+1) = decide (O≤j ∧ E≤j+1) from by simp only [decide_eq_decide]; omega]
    by_cases ho : O≤j <;> by_cases he : E≤j+1 <;> simp [ho,he] <;> decide
  · let j := (t-2)/2
    have a : t=2*j+2 := by dsimp [j]; omega
    have bound : j<N-1 := by omega
    rw [a,(st.1 j bound).2,odd _ (by omega),show 2*j+2=2*(j+1) by omega,even _ (by omega)]
    rw [show decide (E+O≤2*(j+1)) = decide (O≤j ∨ E≤j+1) from by simp only [decide_eq_decide]; omega]
    by_cases ho : O≤j <;> by_cases he : E≤j+1 <;> simp [ho,he] <;> decide

private theorem merge_sorted (d : Nat) (l r : Nat) (lb : l≤2^d) (rb : r≤2^d)
    (x : Nat → Bool) (left : ∀ j<2^d, x j=decide (l≤j))
    (right : ∀ j<2^d, x (2^d+j)=decide (r≤j)) :
    ∀ t<2*(2^d), run (merge d) x t = decide (l+r≤t) := by
  induction d generalizing l r x with
  | zero =>
    simp only [pow_zero] at *
    intro t ht
    have h0 := left 0 (by decide)
    have h1 := right 0 (by decide)
    simp only [Nat.add_zero] at h1
    interval_cases l <;> interval_cases r <;> interval_cases t <;>
      simp_all [merge,run,compareAt]
  | succ d ih =>
    let N := 2^d
    have Npos : 0<N := pow_pos (by decide) _
    have size : 2^(d+1) = 2*N := by dsimp [N]; rw [pow_succ,Nat.mul_comm]
    rw [size] at lb rb left right
    let f := run (mapped evenIx (merge d)) x
    let y := run (mapped oddIx (merge d)) f
    have ev (j : Nat) : y (2*j)=run (merge d) (x ∘ evenIx) j := by
      change run (mapped oddIx (merge d)) f (evenIx j) = _
      rw [offMapped oddIx _ _ _ (fun a => by dsimp [oddIx,evenIx]; omega)]
      exact onMapped evenIx (fun _ _ e => by dsimp [evenIx] at e; omega) _ _ _
    have od (j : Nat) : y (2*j+1)=run (merge d) (x ∘ oddIx) j := by
      change run (mapped oddIx (merge d)) f (oddIx j) = _
      rw [onMapped oddIx (fun _ _ e => by dsimp [oddIx] at e; omega)]
      congr 1
      funext a
      exact offMapped evenIx (merge d) x _ (fun z => by dsimp [oddIx,evenIx]; omega)
    have evenSorted := ih ((l+1)/2) ((r+1)/2) (by change _≤N; omega) (by change _≤N; omega) (x ∘ evenIx)
      (by
        intro j hj; change j<N at hj
        change x (2*j)=_
        rw [left _ (by omega)]
        simp only [decide_eq_decide]; omega)
      (by
        intro j hj; change j<N at hj
        change x (2*(N+j))=_
        rw [show 2*(N+j)=2*N+2*j by omega,right _ (by omega)]
        simp only [decide_eq_decide]; omega)
    have oddSorted := ih (l/2) (r/2) (by change _≤N; omega) (by change _≤N; omega) (x ∘ oddIx)
      (by
        intro j hj; change j<N at hj
        change x (2*j+1)=_
        rw [left _ (by omega)]
        simp only [decide_eq_decide]; omega)
      (by
        intro j hj; change j<N at hj
        change x (2*(N+j)+1)=_
        rw [show 2*(N+j)+1=2*N+(2*j+1) by omega,right _ (by omega)]
        simp only [decide_eq_decide]; omega)
    have endSort := finish (N:=2*N) (E:=(l+1)/2+(r+1)/2) (O:=l/2+r/2) (by omega)
      (by omega) (by omega) (by omega) (by omega) y
      (fun j hj => (ev j).trans (evenSorted j hj)) (fun j hj => (od j).trans (oddSorted j hj))
    intro t ht
    rw [size] at ht
    simp only [merge,run_append]
    change run (boundary (2^(d+1))) y t = _
    rw [size,endSort t ht]
    simp only [decide_eq_decide]; omega

def inside (P : Network) (N : Nat) : Prop := ∀ g ∈ P, g.1<N ∧ g.2<N

private theorem goesUnder {P : Network} {m n : Nat} (e : Nat → Nat) (h : inside P m) (f : ∀ j<m,e j<n) :
    inside (mapped e P) n := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨f _ (h _ ha).1,f _ (h _ ha).2⟩

theorem merge_inside (d : Nat) : inside (merge d) (2*2^d) := by
  induction d with
  | zero => intro g h; simp [merge] at h; subst g; decide
  | succ d ih =>
    intro g hg
    simp only [merge,List.mem_append] at hg
    rcases hg with (a|a)|a
    · exact goesUnder evenIx ih (fun j hj => by dsimp [evenIx]; rw [pow_succ]; omega) _ a
    · exact goesUnder oddIx ih (fun j hj => by dsimp [oddIx]; rw [pow_succ]; omega) _ a
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
      simp only [List.mem_range] at hj
      dsimp; omega

theorem sort_inside (d : Nat) : inside (sort d) (2^d) := by
  induction d with
  | zero => simp [sort,inside]
  | succ d ih =>
    intro g hg
    simp only [sort,List.mem_append] at hg
    rcases hg with (a|a)|a
    · have hb := ih _ a; rw [pow_succ]; omega
    · exact goesUnder (·+2^d) ih (fun j hj => by rw [pow_succ]; omega) _ a
    · simpa [pow_succ,Nat.mul_comm] using merge_inside d g a

private theorem afterEnd {α : Type} [LinearOrder α] (P : Network) (x : Nat → α) (N i : Nat)
    (good : inside P N) (hi : N≤ i) : run P x i = x i := by
  induction P generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change run gs (compareAt x g) i = _
    rw [ih _ (fun p h => good _ (List.mem_cons_of_mem _ h))]
    have h := good g List.mem_cons_self
    simp [compareAt,show i≠g.1 by omega,show i≠g.2 by omega]

private theorem threshold_output (d : Nat) (x : Nat → Bool) :
    ∃ z ≤ 2^d, ∀ j<2^d,run (sort d) x j = decide (z≤j) := by
  induction d generalizing x with
  | zero =>
    cases ex : x 0
    · refine ⟨1,by decide,?_⟩
      intro j h
      have hj : j=0 := by simpa using h
      subst j
      simpa [sort,run] using ex
    · refine ⟨0,by decide,?_⟩
      intro j h
      have hj : j=0 := by simpa using h
      subst j
      simpa [sort,run] using ex
  | succ d ih =>
    let N := 2^d
    let f := run (sort d) x
    let y := run (mapped (·+N) (sort d)) f
    obtain ⟨l,hl,hleft⟩ := ih x
    obtain ⟨r,hr,hright⟩ := ih (f ∘ (·+N))
    have yl (j : Nat) (hj : j<N) : y j=decide (l≤j) := by
      change run (mapped (·+N) (sort d)) f j=_
      rw [offMapped _ _ _ _ (fun a => by omega)]
      exact hleft _ hj
    have yr (j : Nat) (hj : j<N) : y (N+j)=decide (r≤j) := by
      change run (mapped (·+N) (sort d)) f (N+j)=_
      rw [Nat.add_comm N j,onMapped (·+N) (fun a b h => Nat.add_right_cancel h)]
      exact hright _ hj
    have merged := merge_sorted d l r hl hr y yl yr
    have hs : 2^(d+1)=2*N := by simp [N,pow_succ,Nat.mul_comm]
    refine ⟨l+r,by change l≤N at hl; change r≤N at hr; rw [hs]; omega,?_⟩
    intro j hj
    change run (sort d ++ mapped (·+N) (sort d) ++ merge d) x j=_
    rw [run_append,run_append]
    exact merged _ (hs ▸ hj)

private theorem threshold_run {α : Type} [LinearOrder α] (P : Network) (x : Nat → α) (v : α) :
    ∀ i, decide (v≤run P x i) = run P (fun t => decide (v≤x t)) i := by
  induction P generalizing x with
  | nil => intro i; rfl
  | cons g gs ih =>
    intro i
    change decide (v≤run gs (compareAt x g) i)=run gs (compareAt (fun t => decide (v≤x t)) g) i
    rw [ih]
    congr 1
    funext t
    unfold compareAt
    by_cases a : t=g.1
    · rw [if_pos a, if_pos a]
      by_cases u : v≤x g.1 <;> by_cases w : v≤x g.2 <;> simp [u,w,le_min_iff]
    · rw [if_neg a, if_neg a]
      by_cases b : t=g.2
      · rw [if_pos b, if_pos b]
        by_cases u : v≤x g.1 <;> by_cases w : v≤x g.2 <;> simp [u,w,le_max_iff]
      · rw [if_neg b, if_neg b]

theorem sort_ascending {α : Type} [LinearOrder α] (d : Nat) (x : Nat → α) {i j : Nat}
    (le : i≤j) (hi : j<2^d) : run (sort d) x i ≤ run (sort d) x j := by
  let v := run (sort d) x i
  obtain ⟨z,_,h⟩ := threshold_output d (fun t => decide (v≤x t))
  have hs (a : Nat) (ha : a<2^d) := (threshold_run (sort d) x v a).trans (h a ha)
  have zi : z≤ i := by have p := hs i (by omega); simpa [v] using p.symm
  have zj : z≤j := le_trans zi le
  have p := hs j hi
  simpa [zj,v] using p

end PEqualNP.Outside.L_lib_3055.SortNet



namespace PEqualNP.Outside.L_lib_3055
abbrev NatFn (n : Nat) := (Fin n→Bool)→Nat
private def Word {n} (B : Bank n) (w : Nat) (a : NatFn n) :=
  (∀ x,a x<2^w) ∧ ∀ i<w, B.WireP (fun x=>(a x).testBit i=true)

private theorem word_ext {n B C w a} (h : Word (n:=n) B w a) (ext : B.Ext C) : Word C w a :=
  ⟨h.1,fun i hi=>(h.2 i hi).extend ext⟩

private theorem word_congr {n B w} {a b : NatFn n} (h : Word B w a) (e : ∀ x,a x=b x) : Word B w b := by
  obtain rfl := funext e
  exact h

private theorem word_half {n w} {B : Bank n} {a : NatFn n} (h : Word B (w+1) a) :
    Word B w (fun x=>a x/2) := by
  refine ⟨fun x => (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h.1 x),?_⟩
  intro j hj
  exact (h.2 (j+1) (by omega)).congr (fun x => by rw [Nat.testBit_div_two])

private theorem word_compare {n w} (B : Bank n) (a b : NatFn n) (ha : Word B w a) (hb : Word B w b) :
    B.Grow (12*w+2) (fun C=>C.WireP (fun x=>a x<b x) ∧ C.WireP (fun x=>a x=b x)) := by
  induction w generalizing B a b with
  | zero =>
    obtain ⟨C,bc,c,falseW⟩ := (Bank.staticP B False) B (fun h=>h)
    obtain ⟨D,cd,d,trueW⟩ := (Bank.staticP C True) C (fun h=>h)
    have az (x) : a x=0 := by have := ha.1 x; simpa using this
    have bz (x) : b x=0 := by have := hb.1 x; simpa using this
    exact ⟨D,(fun h=>cd (bc h)),by omega,(falseW.extend cd).congr (fun x=>by simp [az,bz]),
      trueW.congr (fun x=>by simp [az,bz])⟩
  | succ w ih =>
    have higher := ih B (fun x=>a x/2) (fun x=>b x/2) (word_half ha) (word_half hb)
    apply (higher.bind (b:=12) (q:=fun C=>C.WireP (fun x=>a x<b x) ∧ C.WireP (fun x=>a x=b x)) ?_).weaken (by omega) (fun _ h=>h)
    intro C ext hi
    have aw := Bank.givenP ((ha.2 0 (by omega)).extend ext)
    have bw := Bank.givenP ((hb.2 0 (by omega)).extend ext)
    have diff := Bank.bothP (Bank.notP aw) bw
    have same := Bank.orP (Bank.bothP aw bw) (Bank.bothP (Bank.notP aw) (Bank.notP bw))
    have lt := Bank.orP (Bank.givenP hi.1) (Bank.bothP (Bank.givenP hi.2) diff)
    have eq := Bank.bothP (Bank.givenP hi.2) same
    obtain ⟨D,cd,cost1,less⟩ := lt C (fun h=>h)
    obtain ⟨E,de,cost2,equal⟩ := eq D cd
    refine ⟨E,fun h=>de (cd h),by omega,(less.extend de).congr ?_,equal.congr ?_⟩
    · intro x
      simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
      omega
    · intro x
      simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_true_eq]
      omega

private theorem mux {n} {B : Bank n} {P A D : PredFn n} (p : B.WireP P)
    (a : B.WireP A) (d : B.WireP D) : B.Build 4 (fun x=> (P x ∧ A x) ∨ (¬P x ∧ D x)) :=
  Bank.orP (Bank.bothP (Bank.givenP p) (Bank.givenP a))
    (Bank.bothP (Bank.notP (Bank.givenP p)) (Bank.givenP d))

private theorem minmax {n w} (B : Bank n) (a b : NatFn n) (ha : Word B w a) (hb : Word B w b) :
    B.Grow (24*(w+1)) (fun C=>Word C w (fun x=>min (a x) (b x)) ∧ Word C w (fun x=>max (a x) (b x))) := by
  have comp := word_compare B a b ha hb
  apply (comp.bind (b:=8*w) (q:=fun C=>Word C w (fun x=>min (a x) (b x)) ∧ Word C w (fun x=>max (a x) (b x))) ?_).weaken (by omega) (fun _ h=>h)
  intro C ext what
  let val (t : Fin w × Bool) (x : Fin n→Bool) := if t.2 then max (a x) (b x) else min (a x) (b x)
  have pick (t : Fin w × Bool) : C.Build 4 (fun x=>(val t x).testBit t.1.val=true) := by
    obtain ⟨i,k⟩ := t
    have wa := (ha.2 i.val i.isLt).extend ext
    have wb := (hb.2 i.val i.isLt).extend ext
    cases k
    · apply (mux what.1 wa wb).weaken le_rfl
      intro x; by_cases h : a x<b x
      · simp [val,h,min_eq_left h.le]
      · simp [val,h,min_eq_right (le_of_not_gt h)]
    · apply (mux what.1 wb wa).weaken le_rfl
      intro x; by_cases h : a x<b x
      · simp [val,h,max_eq_right h.le]
      · simp [val,h,max_eq_left (le_of_not_gt h)]
  obtain ⟨D,cd,cost,all⟩ := Bank.collectP pick C (fun h=>h)
  refine ⟨D,cd,by simpa [Nat.mul_comm,Nat.mul_assoc] using cost,
    ⟨fun x=>(min_le_left ..).trans_lt (ha.1 x),fun i hi=>all (⟨i,hi⟩,false)⟩,
    ⟨fun x=>max_lt (ha.1 x) (hb.1 x),fun i hi=>all (⟨i,hi⟩,true)⟩⟩

private theorem netCompile {n w} (P : SortNet.Network) (B : Bank n) (a : Nat→NatFn n)
    (input : ∀ i, Word B w (a i)) : B.Grow (P.length*(24*(w+1)))
      (fun D=>∀ i,Word D w (fun x=> SortNet.run P (fun t=>a t x) i)) := by
  induction P generalizing B a with
  | nil => simpa [SortNet.run] using Bank.Grow.pure B input
  | cons g gs ih =>
    have cmp := minmax B (a g.1) (a g.2) (input _) (input _)
    have stages := cmp.bind (b:=gs.length*(24*(w+1))) (q:=fun D=>∀ i,Word D w
      (fun x=>SortNet.run (g::gs) (fun t=>a t x) i)) (by
      intro C ext h
      let after (i : Nat) (x : Fin n→Bool) := SortNet.compareAt (fun t=>a t x) g i
      have words (i : Nat) : Word C w (after i) := by
        by_cases lo : i=g.1
        · exact word_congr h.1 (by intro x; simp [after,SortNet.compareAt,lo])
        by_cases hi : i=g.2
        · exact word_congr h.2 (by intro x; simp only [after,SortNet.compareAt,if_neg lo,if_pos hi])
        · exact word_congr (word_ext (input i) ext) (by intro x; simp [after,SortNet.compareAt,lo,hi])
      exact ih C after words)
    exact stages.weaken (by simp [Nat.succ_mul,Nat.add_comm]) (fun _ h=>h)

private theorem runPerm {α : Type} [LinearOrder α] (P : SortNet.Network) (N : Nat)
    (inside : ∀ g∈P,g.1<N ∧ g.2<N) (a : Nat→α) :
    ∃ p : Equiv.Perm (Fin N), ∀ i : Fin N, SortNet.run P a i.val=a (p i).val := by
  classical
  induction P generalizing a with
  | nil => exact ⟨Equiv.refl _,fun _=>rfl⟩
  | cons g gs ih =>
    have ig := inside g List.mem_cons_self
    let l : Fin N := ⟨g.1,ig.1⟩
    let r : Fin N := ⟨g.2,ig.2⟩
    let next := SortNet.compareAt a g
    obtain ⟨q,eq⟩ := ih (fun g hg=>inside g (List.mem_cons_of_mem _ hg)) next
    have rearr : ∃ e : Equiv.Perm (Fin N), ∀ i : Fin N,next i.val=a (e i).val := by
      by_cases sorted : a g.1≤a g.2
      · refine ⟨Equiv.refl _,?_⟩
        intro i
        by_cases h : i.val=g.1
        · simp [next,SortNet.compareAt,h,min_eq_left sorted]
        by_cases he : i.val=g.2
        · change SortNet.compareAt a g i.val=a i.val
          unfold SortNet.compareAt
          rw [if_neg h,if_pos he,max_eq_right sorted,he]
        · simp [next,SortNet.compareAt,h,he]
      · have rev := le_of_not_ge sorted
        have lr : l≠r := fun h=> sorted (le_of_eq (congrArg a (congrArg Fin.val h)))
        refine ⟨Equiv.swap l r,?_⟩
        intro i
        by_cases h : i=l
        · subst i; simp [next,SortNet.compareAt,l,r,min_eq_right rev]
        have neq : i.val≠g.1 := fun e=>h (Fin.ext e)
        by_cases h' : i=r
        · subst i
          have gne : g.2≠g.1 := neq
          rw [Equiv.swap_apply_right]
          simp [next,SortNet.compareAt,r,l,gne,max_eq_left rev]
        have neq' : i.val≠g.2 := fun e=>h' (Fin.ext e)
        simp [next,SortNet.compareAt,neq,neq',Equiv.swap_apply_of_ne_of_ne h h']
    obtain ⟨e,em⟩ := rearr
    exact ⟨q.trans e,fun i=>(eq i).trans (em (q i))⟩

private def lookup (P : SortNet.Network) (w : Nat) (arg data : Nat→Nat) (i : Nat) : Nat :=
  let N := 2^w
  let first := SortNet.run P (fun i=>N*arg i+(i % N))
  let second := SortNet.run P (fun i=>N*(first i % N)+data i)
  second i % N

private theorem keys_fix {N : Nat} (key : Fin N→Fin N) (mono : Monotone key)
    (inj : Function.Injective key) (i : Fin N) : key i=i :=
  congrFun (mono.strictMono_of_injective inj).eq_id i

private theorem lookup_ok (P : SortNet.Network) (w : Nat)
    (inside : ∀ g∈P,g.1<2^w ∧ g.2<2^w)
    (sorted : ∀ a : Nat→Nat, Monotone (fun i : Fin (2^w)=>SortNet.run P a i.val))
    (arg data : Nat→Nat) (q : Equiv.Perm (Fin (2^w))) (qa : ∀ i : Fin (2^w), arg i.val=(q i).val)
    (bd : ∀ i : Fin (2^w),data i.val<2^w) (i : Fin (2^w)) :
    lookup P w arg data i.val=data (arg i.val) := by
  let N := 2^w
  have np : 0<N := Nat.two_pow_pos _
  let a (j : Nat) := N*arg j+j % N
  let first := SortNet.run P a
  obtain ⟨p,pe⟩ := runPerm P N inside a
  have rec1 (j : Fin N) : first j.val=N*(q (p j)).val+(p j).val := by
    rw [show first j.val=a (p j).val from pe j]
    simp [a,qa,Nat.mod_eq_of_lt (p j).isLt]
  have key1 (j : Fin N) : first j.val/N=(q (p j)).val := by
    rw [rec1]; simp [Nat.mul_add_div np,Nat.div_eq_of_lt (p j).isLt]
  have fixed1 (j : Fin N) : q (p j)=j := by
    apply keys_fix (fun j=>q (p j)) _ (q.injective.comp p.injective)
    intro u v le
    change (q (p u)).val≤(q (p v)).val
    rw [←key1,←key1]
    exact Nat.div_le_div_right (sorted a le)
  have output1 (j : Fin N) : first j.val % N=(p j).val := by
    rw [rec1]; simp [Nat.mod_eq_of_lt (p j).isLt]
  let a' (j : Nat) := N*(first j % N)+data j
  let second := SortNet.run P a'
  obtain ⟨z,ze⟩ := runPerm P N inside a'
  have rec2 (j : Fin N) : second j.val=N*(p (z j)).val+data (z j).val := by
    rw [show second j.val=a' (z j).val from ze j]; simp [a',output1]
  have key2 (j : Fin N) : second j.val/N=(p (z j)).val := by
    have small : data (z j).val<N := bd (z j)
    rw [rec2]; simp [Nat.mul_add_div np,Nat.div_eq_of_lt small,small]
  have fixed2 (j : Fin N) : p (z j)=j := by
    apply keys_fix (fun j=>p (z j)) _ (p.injective.comp z.injective)
    intro u v le
    change (p (z u)).val≤(p (z v)).val
    rw [←key2,←key2]
    exact Nat.div_le_div_right (sorted a' le)
  have zi : q i=z i := by simpa [fixed2] using fixed1 (z i)
  change second i.val % N=data (arg i.val)
  rw [rec2,qa,zi]
  have small : data (z i).val<N := bd (z i)
  simp [Nat.mod_eq_of_lt small]

private theorem word_pair {n} {B : Bank n} {h w} {a b : NatFn n} (hi : Word B h a) (lo : Word B w b) :
    Word B (w+h) (fun x=>2^w*a x+b x) := by
  have np : 0<2^w := Nat.two_pow_pos _
  refine ⟨?_,?_⟩
  · intro x
    calc
      2^w*a x+b x < 2^w*a x+2^w := Nat.add_lt_add_left (lo.1 x) _
      _ = 2^w*(a x+1) := (Nat.mul_succ ..).symm
      _ ≤ 2^w*2^h := Nat.mul_le_mul_left _ (hi.1 x)
      _ = _ := (pow_add ..).symm
  · intro j hj
    by_cases inside : j<w
    · exact (lo.2 j inside).congr (fun x=>by rw [Nat.testBit_two_pow_mul_add _ (lo.1 x),if_pos inside])
    · exact (hi.2 (j-w) (by omega)).congr (fun x=>by rw [Nat.testBit_two_pow_mul_add _ (lo.1 x),if_neg inside])

private theorem word_low {n} {B : Bank n} {N w} {a : NatFn n} (all : Word B N a) (le : w≤N) :
    Word B w (fun x=>a x % 2^w) :=
  ⟨fun _=>Nat.mod_lt _ (Nat.two_pow_pos _),fun j hj=>(all.2 j (by omega)).congr
    (fun x=>by simp [Nat.testBit_mod_two_pow,hj])⟩

private def constants {n} (B : Bank n) := ∀ p : Prop,B.WireP (fun _=>p)

private theorem constWord {n B} (ready : constants (n:=n) B) {a w : Nat} (bound : a<2^w) :
    Word B w (fun _=>a) := ⟨fun _=>bound,fun i _=>ready _⟩

private theorem lookCompile {n} (P : SortNet.Network) (w : Nat) (B : Bank n) (ready : constants B)
    (a d : Nat→NatFn n) (ha : ∀ i,Word B w (a i)) (hd : ∀ i,Word B w (d i)) :
    B.Grow (2*(P.length*(24*(w+w+1)))) (fun C=>∀ i,
      Word C w (fun x=>lookup P w (fun k=>a k x) (fun k=>d k x) i)) := by
  let N := 2^w
  let row (i : Nat) (x : Fin n→Bool) := N*a i x+i % N
  have r (i) : Word B (w+w) (row i) := word_pair (ha i) (constWord ready (Nat.mod_lt _ (Nat.two_pow_pos w)))
  have first := netCompile P B row r
  apply (first.bind (b:=P.length*(24*(w+w+1))) ?_).weaken (by omega) (fun _ h=>h)
  intro C ext rec
  let row' (i : Nat) (x : Fin n→Bool) := N*(SortNet.run P (fun j=>row j x) i % N)+d i x
  have r' (i) : Word C (w+w) (row' i) := word_pair (word_low (rec i) (by omega)) (word_ext (hd i) ext)
  apply (netCompile P C row' r').weaken le_rfl
  intro D out i
  exact word_low (out i) (by omega)

private def nearIndex (N : Nat) (key : Nat→Nat) (i : Nat) : Nat :=
  if 0< i ∧ key (i-1)=key i then i-1 else
  if i+1<N ∧ key (i+1)=key i then i+1 else i

private theorem near_ok {N} (key : Nat→Nat) (mono : Monotone (fun i : Fin N=>key i.val))
    (p : Fin N→Fin N)
    (two : ∀ i j : Fin N,key j.val=key i.val ↔ j=i ∨ j=p i) (i : Fin N) :
    nearIndex N key i.val=(p i).val := by
  have a := (p i).isLt
  have b := i.isLt
  have equal := (two i (p i)).mpr (Or.inr rfl)
  have lower (h : (p i).val< i.val) : (p i).val+1=i.val := by
    let j : Fin N := ⟨(p i).val+1,by omega⟩
    have lo : p i≤j := by change (p i).val≤(p i).val+1; omega
    have hi : j≤ i := by change (p i).val+1≤ i.val;omega
    have ej := (two i j).mp (le_antisymm (mono hi) (by rw [←equal]; exact mono lo))
    rcases ej with e|e <;> have v := congrArg Fin.val e <;> dsimp [j] at v <;> omega
  have upper (h : i.val<(p i).val) : i.val+1=(p i).val := by
    let j : Fin N := ⟨i.val+1,by omega⟩
    have lo : i≤j := by change i.val≤ i.val+1;omega
    have hi : j≤p i := by change i.val+1≤(p i).val;omega
    have ej := (two i j).mp (le_antisymm (by rw [←equal];exact mono hi) (mono lo))
    rcases ej with e|e <;> have v := congrArg Fin.val e <;> dsimp [j] at v <;> omega
  by_cases l : (p i).val< i.val
  · have eq := lower l
    have sub : i.val-1=(p i).val := by omega
    simp [nearIndex,show 0< i.val by omega,sub,equal]
  · have neg : ¬(0< i.val ∧ key (i.val-1)=key i.val) := by
      rintro ⟨pos,h⟩
      let j : Fin N := ⟨i.val-1,by omega⟩
      rcases (two i j).mp h with e|e <;> have v := congrArg Fin.val e <;> dsimp [j] at v <;> omega
    rw [nearIndex,if_neg neg]
    by_cases h : i.val<(p i).val
    · have u := upper h
      simp [u,a,equal]
    · have same : i.val=(p i).val := by omega
      have no : ¬(i.val+1<N ∧ key (i.val+1)=key i.val) := by
        rintro ⟨lt,e⟩
        let j : Fin N := ⟨i.val+1,lt⟩
        rcases (two i j).mp e with eq|eq <;> have v := congrArg Fin.val eq <;> dsimp [j] at v <;> omega
      rw [if_neg no,same]

private def partnerMap (P : SortNet.Network) (w : Nat) (key : Nat→Nat) (i : Nat) :=
  let N := 2^w
  let out := SortNet.run P (fun j=>N*key j+(j % N))
  let near (j : Nat) := nearIndex N (fun h=>out h/N) j
  let send (j : Nat) := N*(out j % N)+(out (near (j % N)) % N)
  SortNet.run P send i % N

private theorem partner_ok (P : SortNet.Network) (w : Nat)
    (inside : ∀ g∈P,g.1<2^w ∧ g.2<2^w)
    (sorted : ∀ a : Nat→Nat,Monotone (fun i : Fin (2^w)=>SortNet.run P a i.val))
    (key : Nat→Nat) (p : Fin (2^w)→Fin (2^w))
    (two : ∀ i j : Fin (2^w),key j.val=key i.val ↔ j=i ∨ j=p i) (i : Fin (2^w)) :
    partnerMap P w key i.val=(p i).val := by
  let N := 2^w
  have np : 0<N := Nat.two_pow_pos _
  let input (j : Nat) := N*key j+(j % N)
  let out := SortNet.run P input
  obtain ⟨e,oe⟩ := runPerm P N inside input
  have rec1 (j : Fin N) : out j.val=N*key (e j).val+(e j).val := by
    rw [show out j.val=input (e j).val from oe j];simp [input,Nat.mod_eq_of_lt (e j).isLt]
  have hi (j : Fin N) : out j.val/N=key (e j).val := by
    rw [rec1];simp [Nat.mul_add_div np,Nat.div_eq_of_lt (e j).isLt]
  have lo (j : Fin N) : out j.val % N=(e j).val := by
    rw [rec1];simp [Nat.mod_eq_of_lt (e j).isLt]
  let mate (j : Fin N) := e.symm (p (e j))
  let order (j : Nat) := out j/N
  have asc : Monotone (fun i : Fin N=>order i.val) := fun _ _ h=>Nat.div_le_div_right (sorted input h)
  have distinct (j k : Fin N) : order k.val=order j.val ↔ k=j ∨ k=mate j := by
    change out k.val/N=out j.val/N ↔ _
    rw [hi,hi,two]
    simp [mate,Equiv.eq_symm_apply]
  let send (j : Nat) := N*(out j % N)+(out (nearIndex N order (j % N)) % N)
  have rec2 (j : Fin N) : send j.val=N*(e j).val+(p (e j)).val := by
    unfold send
    rw [lo,Nat.mod_eq_of_lt j.isLt,near_ok order asc mate distinct,lo]
    simp [mate]
  obtain ⟨f,fe⟩ := runPerm P N inside send
  have sortedKey (j : Fin N) : (SortNet.run P send j.val)/N=(e (f j)).val := by
    have small : (p (e (f j))).val<N := (p (e (f j))).isLt
    rw [fe,rec2];simp [Nat.mul_add_div np,Nat.div_eq_of_lt small,small]
  have fixed (j : Fin N) : e (f j)=j := by
    apply keys_fix (fun j=>e (f j)) _ (e.injective.comp f.injective)
    intro a b le
    change (e (f a)).val≤(e (f b)).val
    rw [←sortedKey,←sortedKey]
    exact Nat.div_le_div_right (sorted send le)
  change SortNet.run P send i.val % N=(p i).val
  rw [fe,rec2,fixed]
  have small : (p i).val<N := (p i).isLt
  simp [Nat.mod_eq_of_lt small]

private theorem word_high {n} {B : Bank n} {w h} {a : NatFn n} (all : Word B (w+h) a) :
    Word B h (fun x=>a x/2^w) := by
  refine ⟨fun x => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr (by simpa [pow_add,Nat.mul_comm] using all.1 x),?_⟩
  intro j hj
  exact (all.2 (j+w) (by omega)).congr (fun x=>by rw [Nat.testBit_div_two_pow])

private theorem chooseWord {n w} {B : Bank n} {a b : NatFn n} {P : PredFn n} [DecidablePred P]
    (cond : B.WireP P) (ha : Word B w a) (hb : Word B w b) :
    B.Grow (4*w) (fun C=>Word C w (fun x=>if P x then a x else b x)) := by
  let build (i : Fin w) := mux cond (ha.2 _ i.isLt) (hb.2 _ i.isLt)
  apply (Bank.collectP build B (fun h=>h)).weaken (by simp [Nat.mul_comm])
  intro C h
  refine ⟨fun x=>by by_cases h : P x <;> simp only [h,ite_true,ite_false] <;> first | exact ha.1 x | exact hb.1 x,?_⟩
  intro j hj
  exact (h ⟨j,hj⟩).congr (fun x=>by by_cases t : P x <;> simp [t])

private theorem neighborWord {n w} (B : Bank n) (out : Nat→NatFn n)
    (ho : ∀ i,Word B (w+(w+1)) (out i)) (c : constants B) (i : Nat) :
    B.Grow (40*(w+1)) (fun C=>Word C w
      (fun x=>out (nearIndex (2^w) (fun j=>out j x/2^w) i) x % 2^w)) := by
  classical
  let N := 2^w
  let key (j : Nat) (x : Fin n→Bool) := out j x/N
  let val (j : Nat) (x : Fin n→Bool) := out j x % N
  have kw (j) : Word B (w+1) (key j) := word_high (ho j)
  have pw (j) : Word B w (val j) := word_low (ho j) (by omega)
  obtain ⟨A,ea,ca,pre⟩ := word_compare B (key (i-1)) (key i) (kw _) (kw _)
  obtain ⟨D,ed,cd,nex⟩ := word_compare A (key (i+1)) (key i) (word_ext (kw _) ea) (word_ext (kw _) ea)
  have ext : B.Ext D := fun h=>ed (ea h)
  have ahead : D.WireP (fun x=>i+1<N ∧ key (i+1) x=key i x) := by
    by_cases bound : i+1<N
    · exact nex.2.congr (fun _=>by simp [bound])
    · exact ((c False).extend ext).congr (fun _=>by simp [bound])
  obtain ⟨E,de,ce,next⟩ := chooseWord ahead (word_ext (pw (i+1)) ext) (word_ext (pw i) ext)
  have behind : E.WireP (fun x=>0< i ∧ key (i-1) x=key i x) := by
    by_cases bound : 0< i
    · exact ((pre.2.extend ed).extend de).congr (fun _=>by simp [bound])
    · exact (((c False).extend ext).extend de).congr (fun _=>by simp [bound])
  obtain ⟨F,ef,cf,outw⟩ := chooseWord behind (word_ext (pw (i-1)) (fun h=>de (ext h))) next
  refine ⟨F,(fun h=>ef (de (ext h))),by omega,word_congr outw ?_⟩
  intro x
  change (if 0< i ∧ key (i-1) x=key i x then val (i-1) x else
    if i+1<N ∧ key (i+1) x=key i x then val (i+1) x else val i x) =
      val (nearIndex N (fun j=>key j x) i) x
  unfold nearIndex
  split_ifs <;> rfl

private def partnerCost (P : SortNet.Network) (w : Nat) :=
  P.length*(24*(w+(w+1)+1)) + 2^w*(40*(w+1)) + P.length*(24*(w+w+1))

private theorem partnerCompile {n} (P : SortNet.Network) (w : Nat) (B : Bank n) (ready : constants B)
    (key : Nat→NatFn n) (h : ∀ i,Word B (w+1) (key i)) :
    B.Grow (partnerCost P w) (fun C=>∀ i,Word C w (fun x=>partnerMap P w (fun j=>key j x) i)) := by
  let N := 2^w
  let row (j : Nat) (x : Fin n→Bool) := N*key j x+(j % N)
  let out (j : Nat) (x : Fin n→Bool) := SortNet.run P (fun a=>row a x) j
  have rows j : Word B (w+(w+1)) (row j) := word_pair (h j) (constWord ready (Nat.mod_lt _ (Nat.two_pow_pos w)))
  obtain ⟨A,ba,ca,prior⟩ := netCompile P B row rows
  have cur i : Word A (w+(w+1)) (out i) := prior i
  let near (i : Nat) (x : Fin n→Bool) := out (nearIndex N (fun j=>out j x/N) i) x % N
  have per (i : Fin N) (C : Bank n) (ac : A.Ext C) : C.Grow (40*(w+1)) (fun D=>Word D w (near i.val)) :=
    neighborWord C out (fun j=>word_ext (cur j) ac) (fun p=>(ready p).extend (fun hh=>ac (ba hh))) i.val
  obtain ⟨D,ad,cd,neighbors⟩ := A.collectFin N (40*(w+1)) (fun i D=>Word D w (near i))
    (fun ext _ h=>word_ext h ext) (fun C ac i=>per i C ac)
  let send (i : Nat) (x : Fin n→Bool) := N*(out i x % N)+near (i % N) x
  have message (i) : Word D (w+w) (send i) := word_pair
    (word_ext (word_low (cur i) (by omega)) ad) (neighbors ⟨i % N,Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  obtain ⟨E,de,ce,answer⟩ := netCompile P D send message
  refine ⟨E,(fun hh=>de (ad (ba hh))),?_,fun i=>word_low (answer i) (by omega)⟩
  unfold partnerCost
  dsimp [N] at cd
  omega

private def powTable (P : SortNet.Network) (w : Nat) (source : Nat→Nat) : Nat→Nat→Nat→Nat
  | 0,_ => fun j=> j % 2^w
  | k+1,m =>
    let half := powTable P w source k (m/2)
    let full := lookup P w half half
    if m % 2=1 then lookup P w full source else full

private def powered {N} (p : Equiv.Perm (Fin N)) : Nat→Nat→Equiv.Perm (Fin N)
  | 0,_ => Equiv.refl _
  | k+1,m =>
    let half := powered p k (m/2)
    let full := half.trans half
    if m % 2=1 then full.trans p else full

private theorem pow_ok (P : SortNet.Network) (w : Nat)
    (inside : ∀ g∈P,g.1<2^w ∧ g.2<2^w)
    (sorted : ∀ a : Nat→Nat, Monotone (fun i : Fin (2^w)=>SortNet.run P a i.val))
    (data : Nat→Nat) (p : Equiv.Perm (Fin (2^w))) (whereAt : ∀ i : Fin (2^w), data i.val=(p i).val)
    (k m : Nat) (i : Fin (2^w)) : powTable P w data k m i.val=(powered p k m i).val := by
  induction k generalizing m i with
  | zero => simp [powTable,powered,Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    let h := powTable P w data k (m/2)
    let lower := powered p k (m/2)
    have hspec (j : Fin (2^w)) : h j.val=(lower j).val := ih (m/2) j
    have square (j : Fin (2^w)) : lookup P w h h j.val=((lower.trans lower) j).val := by
      rw [lookup_ok P w inside sorted h h lower hspec (fun q=> by rw [hspec]; exact (lower q).isLt),hspec,hspec]
      rfl
    by_cases b : m % 2=1
    · simp only [powTable,powered,if_pos b]
      rw [lookup_ok P w inside sorted (lookup P w h h) data (lower.trans lower) square
        (fun q=> by rw [whereAt];exact (p q).isLt),square,whereAt]
      rfl
    · simpa only [powTable,powered,if_neg b] using square i

private theorem power_value {N} (p : Equiv.Perm (Fin N)) (k m : Nat) (bound : m<2^k)
    (i : Fin N) : powered p k m i = (p^[m]) i := by
  induction k generalizing m i with
  | zero => have zero : m=0 := by simpa using bound
            simp [zero,powered]
  | succ k ih =>
    have half : m/2<2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using bound)
    by_cases h : m % 2=1
    · have eq : m=m/2+m/2+1 := by omega
      conv_rhs => rw [eq,Function.iterate_succ_apply',Function.iterate_add_apply]
      simp only [powered,if_pos h,Equiv.trans_apply,ih _ half]
    · have eq : m=m/2+m/2 := by omega
      conv_rhs => rw [eq,Function.iterate_add_apply]
      simp only [powered,if_neg h,Equiv.trans_apply,ih _ half]

private def lookCost (P : SortNet.Network) (w : Nat) := 2*(P.length*(24*(w+w+1)))

private theorem powCompile {n} (P : SortNet.Network) (w : Nat) (B : Bank n) (ready : constants B)
    (source : Nat→NatFn n) (data : ∀ i,Word B w (source i)) (k m : Nat) :
    B.Grow (2*k*lookCost P w) (fun C=>∀ i,Word C w (fun x=>powTable P w (fun j=>source j x) k m i)) := by
  induction k generalizing m with
  | zero =>
    simpa [powTable] using Bank.Grow.pure B (p:=fun C=>∀ i : Nat, Word C w (fun _=>i % 2^w))
      (fun i=>constWord ready (Nat.mod_lt _ (Nat.two_pow_pos w)))
  | succ k ih =>
    obtain ⟨C,bc,cost,prev⟩ := ih (m/2)
    let h (i : Nat) (x : Fin n→Bool) := powTable P w (fun j=>source j x) k (m/2) i
    have readyC : constants C := fun q=>(ready q).extend bc
    obtain ⟨D,cd,ds,square⟩ := lookCompile P w C readyC h h prev prev
    let ext : B.Ext D := fun proof=>cd (bc proof)
    change D.gates.length≤C.gates.length+lookCost P w at ds
    by_cases bit : m % 2=1
    · obtain ⟨E,de,es,answer⟩ := lookCompile P w D (fun q=>(ready q).extend ext)
        (fun i x=>lookup P w (fun j=>h j x) (fun j=>h j x) i) source square (fun j=>word_ext (data j) ext)
      change E.gates.length≤D.gates.length+lookCost P w at es
      refine ⟨E,(fun proof=>de (ext proof)),?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_mul];omega
      · simpa only [powTable,if_pos bit,h] using answer
    · refine ⟨D,ext,?_,?_⟩
      · rw [Nat.mul_succ,Nat.add_mul];omega
      · simpa only [powTable,if_neg bit,h] using square

noncomputable def rowName {n : Nat} (D : Finset (Fin n × Fin n)) (i : Nat) (high : Bool) : Nat := by
  classical
  exact if hi : i<n then
    let row := Finset.univ.filter (fun v : Fin n => (⟨i,hi⟩,v)∈D)
    if h : row.Nonempty then if high then (row.max' h).val else (row.min' h).val else 0
  else 0

def slotCol (row : Nat→Bool→Nat) (i : Nat) := row (i/2) (decide (i % 2=1))
def slotLive (n : Nat) (row : Nat→Bool→Nat) (i : Nat) :=
  i<2*n ∧ (i % 2=0 ∨ row (i/2) false≠row (i/2) true)
noncomputable def slotKey (right : Bool) (N n : Nat) (row : Nat→Bool→Nat) (i : Nat) : Nat := by
  classical
  exact if slotLive n row i then if right then slotCol row i else i/2 else N+i

private def field {n d : Nat} (i : Fin n) (b : Bool) (j : Fin d) : Fin (n*(2*d)) :=
  ⟨i.val*(2*d)+(if b then d else 0)+j.val,by
    have h := Nat.mul_le_mul_right (2*d) (show i.val+1≤n from i.isLt)
    rw [Nat.succ_mul] at h
    have := j.isLt
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

private def readNat (f : Nat→Bool) : Nat→Nat
  | 0 => 0
  | j+1 => 2^j*(f j).toNat+readNat f j

private theorem readNat_lt (f : Nat→Bool) (d : Nat) : readNat f d<2^d := by
  induction d with
  | zero => simp [readNat]
  | succ d ih =>
    cases bit : f d <;> simp [readNat,bit,pow_succ] <;> omega

private theorem readNat_bit (f : Nat→Bool) (d j : Nat) (hj : j<d) :
    (readNat f d).testBit j=f j := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [readNat,Nat.testBit_two_pow_mul_add _ (readNat_lt f d)]
    by_cases h : j<d
    · simpa [h] using ih h
    · obtain rfl : j=d := by omega
      cases bit : f j <;> simp [bit]

private def rawRow {n d : Nat} (x : Fin (n*(2*d))→Bool) (i : Nat) (b : Bool) : Nat :=
  if hi : i<n then readNat (fun j=>if hj : j<d then x (field ⟨i,hi⟩ b ⟨j,hj⟩) else false) d else 0

private theorem rowWord {n d : Nat} {B : Bank (n*(2*d))} (ext : (Bank.empty _).Ext B)
    (ready : constants B) (i : Nat) (b : Bool) : Word B d (fun x=>rawRow x i b) := by
  by_cases hi : i<n
  · refine ⟨fun _=>by simp only [rawRow,dif_pos hi]; apply readNat_lt,?_⟩
    intro j hj
    exact (show B.WireP (fun x=>x (field ⟨i,hi⟩ b ⟨j,hj⟩)=true) from
      ⟨_,Bank.literal ext _,fun _=>Iff.rfl⟩).congr (fun x=>by simp [rawRow,hi,readNat_bit _ _ _ hj,hj])
  · exact word_congr (constWord ready (Nat.two_pow_pos d)) (fun _=>by simp [rawRow,hi])

private theorem word_expand {n d} {B : Bank n} (ready : constants B) {a : NatFn n} (h : Word B d a) :
    Word B (d+1) a :=
  word_congr (word_pair (constWord (w:=1) ready (a:=0) (by decide)) h) (fun _=>by simp)

private theorem makeReady {n} (B : Bank n) : B.Grow 2 (fun C=>constants C) := by
  obtain ⟨C,bc,c,t⟩ := (Bank.staticP B True) B (fun h=>h)
  obtain ⟨D,cd,d,f⟩ := (Bank.staticP C False) C (fun h=>h)
  refine ⟨D,fun h=>cd (bc h),by omega,?_⟩
  intro q
  by_cases b : q
  · exact (t.extend cd).congr (fun _=>by simp [b])
  · exact f.congr (fun _=>by simp [b])

private noncomputable def keyAt {n d : Nat} (right : Bool) (i : Nat) (x : Fin (n*(2*d))→Bool) :=
  slotKey right (2^(d+1)) n (rawRow x) (i % 2^(d+1))

private theorem keyWord {n d : Nat} {B : Bank (n*(2*d))} (ext : (Bank.empty _).Ext B) (ready : constants B)
    (right : Bool) (i : Fin (2^(d+1))) : B.Grow (24*(d+2))
      (fun C=> Word C (d+1+1) (fun x=>slotKey right (2^(d+1)) n (rawRow x) i.val)) := by
  classical
  let w := d+1
  let N := 2^w
  have sentinel : Word B (w+1) (fun _=>N+i.val) := constWord ready (by
    have : i.val<N := i.isLt
    change N+i.val<2^(w+1)
    have poweq : 2^(w+1)=N*2 := pow_succ _ _
    omega)
  have named : Word B (w+1) (fun x=>if right then slotCol (rawRow x) i.val else i.val/2) := by
    cases right
    · simp only [Bool.false_eq_true,ite_false]
      apply constWord ready
      have bound : i.val<2^w := i.isLt
      have poweq : 2^(w+1)=2^w*2 := pow_succ _ _
      omega
    · exact word_expand ready (word_expand ready (rowWord ext ready (i.val/2) _))
  by_cases valid : i.val<2*n
  · by_cases even : i.val % 2=0
    · exact ⟨B,fun h=>h,by omega,word_congr named (fun x=>by simp [slotKey,slotLive,valid,even])⟩
    obtain ⟨C,bc,cost,eqs⟩ := word_compare B _ _ (rowWord ext ready (i.val/2) false) (rowWord ext ready (i.val/2) true)
    obtain ⟨D,cd,cost',word⟩ := chooseWord eqs.2 (word_ext sentinel bc) (word_ext named bc)
    refine ⟨D,fun h=>cd (bc h),by dsimp [w] at cost';omega,word_congr word ?_⟩
    intro x
    by_cases b : rawRow x (i.val/2) false=rawRow x (i.val/2) true <;> simp [slotKey,slotLive,even,valid,b,N,w]
  · exact ⟨B,fun h=>h,by omega,word_congr sentinel (fun x=>by simp [slotKey,slotLive,valid,N,w])⟩

private theorem keyTable {n d : Nat} {B : Bank (n*(2*d))} (ext : (Bank.empty _).Ext B) (ready : constants B)
    (right : Bool) : B.Grow (2^(d+1)*(24*(d+2))) (fun C=>∀ i,Word C (d+1+1) (keyAt right i)) := by
  let N := 2^(d+1)
  obtain ⟨C,bc,cost,all⟩ := B.collectFin N (24*(d+2))
    (fun i C=>Word C (d+1+1) (fun x=>slotKey right N n (rawRow x) i.val))
    (fun ex _ h=>word_ext h ex) (fun C bc i=>keyWord (fun hh=>bc (ext hh)) (fun p=>(ready p).extend bc) right i)
  exact ⟨C,bc,cost,fun i=>all ⟨i % N,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

private noncomputable def mate {n d : Nat} (P : SortNet.Network) (right : Bool) (x : Fin (n*(2*d))→Bool) :=
  partnerMap P (d+1) (fun j=>keyAt right j x)

private noncomputable def stepTable {n d : Nat} (P : SortNet.Network) (x : Fin (n*(2*d))→Bool) :=
  lookup P (d+1) (mate P true x) (mate P false x)

private def columnAt {n d : Nat} (x : Fin (n*(2*d))→Bool) (i : Nat) :=
  slotCol (rawRow x) (i % 2^(d+1))

private noncomputable def terminal {n d : Nat} (P : SortNet.Network) (m : Nat) (x : Fin (n*(2*d))→Bool) :=
  lookup P (d+1) (powTable P (d+1) (stepTable P x) d m) (columnAt x)

private theorem terminal_ok {n d : Nat} (P : SortNet.Network) (m : Nat) (mh : m<2^d)
    (inside : ∀ g∈P,g.1<2^(d+1) ∧ g.2<2^(d+1))
    (sorted : ∀ a : Nat→Nat, Monotone (fun i : Fin (2^(d+1))=>SortNet.run P a i.val))
    (x : Fin (n*(2*d))→Bool) (L R : Equiv.Perm (Fin (2^(d+1))))
    (pairs : ∀ (b : Bool) (i j : Fin (2^(d+1))),
      slotKey b (2^(d+1)) n (rawRow x) j.val=slotKey b (2^(d+1)) n (rawRow x) i.val ↔
        j=i ∨ j=(if b then R else L) i)
    (i : Fin (2^(d+1))) :
    terminal P m x i.val=slotCol (rawRow x) (((R.trans L)^[m]) i).val := by
  let N := 2^(d+1)
  let p := R.trans L
  have paired (b : Bool) (j : Fin N) : mate P b x j.val=((if b then R else L) j).val := by
    apply partner_ok P (d+1) inside sorted
    intro u v
    simpa only [keyAt,Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] using pairs b u v
  have right (j : Fin N) : mate P true x j.val=(R j).val := paired true j
  have left (j : Fin N) : mate P false x j.val=(L j).val := paired false j
  have stepOK (j : Fin N) : stepTable P x j.val=(p j).val := by
    unfold stepTable
    rw [lookup_ok P (d+1) inside sorted _ _ R right (fun q=>by rw [left];exact (L q).isLt),right,left]
    rfl
  have iter (j : Fin N) := pow_ok P (d+1) inside sorted _ p stepOK d m j
  have cb (j : Fin N) : columnAt x j.val<N := by
    unfold columnAt slotCol rawRow
    split
    · apply lt_of_lt_of_le (readNat_lt _ d)
      dsimp [N];rw [pow_succ];omega
    · exact Nat.two_pow_pos _
  unfold terminal
  rw [lookup_ok P (d+1) inside sorted _ _ (powered p d m) iter cb,iter,power_value _ d m mh]
  exact congrArg (slotCol (rawRow x)) (Nat.mod_eq_of_lt ((p^[m]) i).isLt)

private def coreCost (P : SortNet.Network) (d : Nat) :=
  2+2*(2^(d+1)*(24*(d+2)))+2*partnerCost P (d+1)+(2*d+2)*lookCost P (d+1)+12*(d+1)+3

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private theorem decoder (P : SortNet.Network) (n d m start stop : Nat) (bound : stop<2^(d+1)) :
    ∃ dec : Circuit, FanInTwo dec ∧ ReadsBack (n*(2*d)) dec ∧
      dec.output<n*(2*d)+dec.size ∧ dec.size≤coreCost P d ∧
      ∀ x : Fin (n*(2*d))→Bool, dec.eval (List.ofFn x)=true ↔ terminal P m x start≠stop := by
  classical
  let B := Bank.empty (n*(2*d))
  obtain ⟨C,bc,c,rc⟩ := makeReady B
  obtain ⟨D,cd,dk,kL⟩ := keyTable bc rc false
  have bd : B.Ext D := fun h=>cd (bc h)
  obtain ⟨E,de,ek,kR⟩ := keyTable bd (fun q=>(rc q).extend cd) true
  have ce : C.Ext E := fun h=>de (cd h)
  obtain ⟨F,ef,fp,mL⟩ := partnerCompile P _ E (fun q=>(rc q).extend ce) (keyAt false)
    (fun i=>word_ext (kL i) de)
  have cf : C.Ext F := fun h=>ef (ce h)
  obtain ⟨G,fg,gp,mR⟩ := partnerCompile P _ F (fun q=>(rc q).extend cf) (keyAt true)
    (fun i=>word_ext (kR i) ef)
  have cg : C.Ext G := fun h=>fg (cf h)
  obtain ⟨H,gh,hl,st⟩ := lookCompile P (d+1) G (fun q=>(rc q).extend cg)
    (fun i x=>mate P true x i) (fun i x=>mate P false x i) mR (fun i=>word_ext (mL i) fg)
  have ch : C.Ext H := fun h=>gh (cg h)
  obtain ⟨I,hi,ip,pow⟩ := powCompile P (d+1) H (fun q=>(rc q).extend ch)
    (fun i x=>stepTable P x i) st d m
  have ci : C.Ext I := fun h=>hi (ch h)
  have readyI : constants I := fun q=>(rc q).extend ci
  have cols (j : Nat) : Word I (d+1) (fun x=>columnAt x j) :=
    word_expand readyI (rowWord (fun h=>ci (bc h)) readyI _ _)
  obtain ⟨J,ij,jl,term⟩ := lookCompile P (d+1) I readyI _ (fun i x=>columnAt x i) pow cols
  obtain ⟨K,jk,kc,cmp⟩ := word_compare J (fun x=>terminal P m x start) (fun _=>stop)
    (term start) (constWord (fun q=>(readyI q).extend ij) bound)
  obtain ⟨T,_,last,ne⟩ := (Bank.notP (Bank.givenP cmp.2)) K (fun h=>h)
  obtain ⟨f,⟨_,out,hout,_,ev⟩,corr⟩ := ne
  refine ⟨⟨T.gates,out⟩,T.mono,T.back,hout,?_,fun x=>?_⟩
  · change T.gates.length≤coreCost P d
    change H.gates.length≤G.gates.length+lookCost P (d+1) at hl
    change J.gates.length≤I.gates.length+lookCost P (d+1) at jl
    have base : B.gates.length=0 := rfl
    unfold coreCost
    rw [Nat.add_mul]
    omega
  · exact (congrArg (·=true) (ev x)) ▸ corr x

private def packed {n p : Nat} (hp : 0<p) (f : Fin n→Fin p→Bool) (z : Fin (n*p)) : Bool :=
  f ⟨z.val/p,(Nat.div_lt_iff_lt_mul hp).mpr z.isLt⟩ ⟨z.val % p,Nat.mod_lt _ hp⟩

private theorem packed_at {n p : Nat} (hp : 0<p) (f : Fin n→Fin p→Bool) (i : Fin n) (j : Fin p)
    (h : i.val*p+j.val<n*p) : packed hp f ⟨i.val*p+j.val,h⟩=f i j := by
  unfold packed
  congr 1
  · apply Fin.ext
    change (i.val*p+j.val)/p=i.val
    rw [Nat.mul_comm i.val,Nat.mul_add_div hp,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  · exact Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

private theorem packed_list {n p : Nat} (hp : 0<p) (f : Fin n→Fin p→Bool) :
    List.ofFn (packed hp f)=(List.ofFn (fun i=>List.ofFn (f i))).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact packed_at hp f i j _

private theorem readNat_given (f : Nat→Bool) (d value : Nat) (hv : value<2^d)
    (bits : ∀ j<d,f j=value.testBit j) : readNat f d=value := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<d
  · rw [readNat_bit f d j h,bits j h]
  · have bigger : 2^d≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((readNat_lt f d).trans_le bigger),Nat.testBit_lt_two_pow (hv.trans_le bigger)]

private theorem packed_row {n d : Nat} (hd : 0<d) (cap : n≤2^d)
    (D : Finset (Fin n × Fin n))
    (nonempty : ∀ i : Fin n, (Finset.univ.filter (fun v : Fin n=>(i,v)∈D)).Nonempty)
    (bits : Fin n→Fin (2*d)→Bool)
    (spec : ∀ (i : Fin n) (j : Fin (2*d)),
      let row := Finset.univ.filter (fun v : Fin n=>(i,v)∈D)
      bits i j=if j.val<d then (row.min' (nonempty i)).val.testBit j.val
        else (row.max' (nonempty i)).val.testBit (j.val-d)) :
    rawRow (packed (by omega : 0<2*d) bits)=rowName D := by
  classical
  funext i b
  by_cases hi : i<n
  · let v : Fin n := ⟨i,hi⟩
    let row := Finset.univ.filter (fun a : Fin n=>(v,a)∈D)
    have nr : row.Nonempty := nonempty v
    have rhs : rowName D i b=(if b then (row.max' nr).val else (row.min' nr).val) := by
      unfold rowName
      rw [dif_pos hi]
      change (if h : row.Nonempty then if b then (row.max' h).val else (row.min' h).val else 0)=_
      rw [dif_pos nr]
    rw [rhs]
    simp only [rawRow,dif_pos hi]
    apply readNat_given
    · cases b <;> exact (Fin.isLt _).trans_le cap
    intro j hj
    simp only [dif_pos hj]
    let off := (if b then d else 0)+j
    have ho : off<2*d := by cases b <;> dsimp [off] <;> omega
    have fe : field v b ⟨j,hj⟩=⟨v.val*(2*d)+off,by
      have h := Nat.mul_le_mul_right (2*d) v.isLt
      rw [Nat.succ_mul] at h
      omega⟩ := Fin.ext (by simp [field,off,Nat.add_assoc])
    change packed _ bits (field v b ⟨j,hj⟩)=_
    rw [fe,packed_at (f:=bits) _ _ ⟨off,ho⟩]
    have h := spec v ⟨off,ho⟩
    cases b
    · simpa [off,hj,row,v] using h
    · have ng : ¬d+j<d := by omega
      simpa [off,ng,row,v] using h
  · simp [rawRow,rowName,hi]

private theorem logPow {n : Nat} (hn : 1<n) :
    2^(Nat.clog 2 n+1)≤4*n := by
  have pos := Nat.clog_pos (by decide : 1<2) hn
  have less := Nat.pow_pred_clog_lt_self 2 hn
  change 2^(Nat.clog 2 n-1)<n at less
  have plus : Nat.clog 2 n-1+1=Nat.clog 2 n := by omega
  have twice : 2^(Nat.clog 2 n-1)*2=2^(Nat.clog 2 n) := by rw [←pow_succ,plus]
  rw [pow_succ]
  omega

private theorem polylog {n : Nat} (hn : 1<n) : (Nat.clog 2 n+1)^4≤160000*n := by
  let d := Nat.clog 2 n
  change (d+1)^4≤_
  by_cases large : 20≤d
  · have high (k : Nat) : (20+k+1)^4≤2^(20+k) := by
      induction k with
      | zero => decide
      | succ k ih =>
        have ds : (20+(k+1)+1)^4≤(20+k+1)^4*2 := by
          ring_nf
          omega
        apply ds.trans
        change (20+k+1)^4*2≤2^((20+k)+1)
        rw [pow_succ 2 (20+k)]
        exact Nat.mul_le_mul_right 2 ih
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le large
    have sheet : (d+1)^4≤2^d := by simpa only [hk] using high k
    have env := logPow hn
    change 2^(d+1)≤4*n at env
    rw [pow_succ] at env
    omega
  · have upper := Nat.pow_le_pow_left (by omega : d+1≤20) 4
    norm_num at upper
    omega

private theorem coreBound (P : SortNet.Network) {n d : Nat} (hn : 0<n)
    (Nle : 2^(d+1)≤4*n) (size : P.length≤2^(d+1)*(d+1+1)^2) :
    coreCost P d≤100000*n*(d+1)^4 := by
  let cap := 4*n*(d+1+1)^2
  have plen : P.length≤cap := size.trans (Nat.mul_le_mul_right _ Nle)
  unfold coreCost partnerCost lookCost
  calc
    _ ≤ 2+2*(4*n*(24*(d+2)))+
        2*(cap*(24*(d+1+(d+1+1)+1))+4*n*(40*(d+1+1))+cap*(24*(d+1+(d+1)+1)))+
        (2*d+2)*(2*(cap*(24*(d+1+(d+1)+1))))+12*(d+1)+3 := by gcongr
    _ ≤ _ := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      dsimp [cap]
      ring_nf
      omega

private theorem sameDecide (p : Prop) [d : Decidable p] :
    @decide p d = @decide p (Classical.propDecidable p) := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

private theorem sameIte {α : Sort u} {p : Prop} [d : Decidable p] (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

private theorem sameFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun i => Classical.propDecidable (p i)) s := by
  rw [Subsingleton.elim d (fun i => Classical.propDecidable (p i))]

end PEqualNP.Outside.L_lib_3055
namespace PEqualNP.Outside.L_lib_3055
open Finset
-- Chart certificates and terminal coloring are adapted from ekv24, L-lib-3043, PR #66899.

namespace ChartPath
abbrev Len (m : ℕ) := 2*m+1
abbrev V (m : ℕ) := Fin (Len m+1)
abbrev E (m : ℕ) := V m × V m
abbrev Pos (m : ℕ) := Fin 2 × Fin (Len m+1)
abbrev Slot (m : ℕ) := Fin 2 × Fin (Len m)
abbrev Frame (m : ℕ) := Pos m ≃ (V m ⊕ V m)
abbrev Cuts (m : ℕ) := Fin (m/2) × (Fin (m/2) × Fin (m/2))

def edgeAt {m : ℕ} (f : Frame m) (s : Slot m) : E m :=
  match f (s.1, s.2.castSucc), f (s.1, s.2.succ) with
  | .inl u, .inr v => (u,v)
  | .inr v, .inl u => (u,v)
  | _, _ => (0,0)

def graph {m : ℕ} (f : Frame m) : Finset (E m) := Finset.univ.image (edgeAt f)

def shore {m : ℕ} (x : V m ⊕ V m) : ℕ := x.elim (fun _ => 0) (fun _ => 1)

def alternating {m : ℕ} (f : Frame m) : Prop := ∀ (j : Fin 2) (i : Fin (Len m+1)),
  shore (f (j,i)) = i.val % 2

def starts {m : ℕ} (s l : V m) (f : Frame m) : Prop :=
  f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l

def ends {m : ℕ} (t r : V m) (f : Frame m) : Prop :=
  (f (0,Fin.last (Len m)) = Sum.inr t ∧ f (1,Fin.last (Len m)) = Sum.inr r) ∨
  (f (0,Fin.last (Len m)) = Sum.inr r ∧ f (1,Fin.last (Len m)) = Sum.inr t)

def frameGood {m : ℕ} (t : V m) (f : Frame m) : Prop :=
  f (0,Fin.last (Len m)) ≠ Sum.inr t

def pairFits {m : ℕ} (s t : V m) (D : Finset (E m)) : Prop :=
  ∃ (c p : Fin 3) (left right : V m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
def edgeEndpoints {m : ℕ} (x y : V m ⊕ V m) (e : E m) : Prop :=
  (x = Sum.inl e.1 ∧ y = Sum.inr e.2) ∨
  (x = Sum.inr e.2 ∧ y = Sum.inl e.1)

theorem edgeAt_eq_iff {m : ℕ} {f : Frame m} (ha : alternating f)
    (s : Slot m) (e : E m) :
    edgeAt f s = e ↔ edgeEndpoints (f (s.1, s.2.castSucc)) (f (s.1, s.2.succ)) e := by
  have hleft := ha s.1 s.2.castSucc
  have hright := ha s.1 s.2.succ
  change shore (f (s.1, s.2.castSucc)) = s.2.val % 2 at hleft
  change shore (f (s.1, s.2.succ)) = (s.2.val + 1) % 2 at hright
  have hne : shore (f (s.1, s.2.castSucc)) ≠ shore (f (s.1, s.2.succ)) := by
    intro h
    omega
  rcases e with ⟨u, v⟩
  cases hl : f (s.1, s.2.castSucc) with
  | inl a =>
    cases hr : f (s.1, s.2.succ) with
    | inl b => exact False.elim (hne (by simp [hl, hr, shore]))
    | inr b => simp [edgeAt, edgeEndpoints, hl, hr]
  | inr a =>
    cases hr : f (s.1, s.2.succ) with
    | inl b => simp [edgeAt, edgeEndpoints, hl, hr, and_comm]
    | inr b => exact False.elim (hne (by simp [hl, hr, shore]))

theorem mem_graph_iff {m : ℕ} {f : Frame m} (ha : alternating f) (e : E m) :
    e ∈ graph f ↔ ∃ s : Slot m,
      edgeEndpoints (f (s.1, s.2.castSucc)) (f (s.1, s.2.succ)) e := by
  unfold graph
  constructor
  · intro he
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp he
    exact ⟨s, (edgeAt_eq_iff ha s e).mp hs⟩
  · rintro ⟨s, hs⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (edgeAt_eq_iff ha s e).mpr hs⟩

private theorem positions_match {m : ℕ} {f : Frame m} {p q p' q' : Pos m} {e : E m}
    (hp : edgeEndpoints (f p) (f q) e) (hp' : edgeEndpoints (f p') (f q') e) :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  unfold edgeEndpoints at hp hp'
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · exact Or.inl ⟨f.injective (hp.1.trans hp'.1.symm), f.injective (hp.2.trans hp'.2.symm)⟩
  · exact Or.inr ⟨f.injective (hp.1.trans hp'.2.symm), f.injective (hp.2.trans hp'.1.symm)⟩
  · exact Or.inr ⟨f.injective (hp.1.trans hp'.2.symm), f.injective (hp.2.trans hp'.1.symm)⟩
  · exact Or.inl ⟨f.injective (hp.1.trans hp'.1.symm), f.injective (hp.2.trans hp'.2.symm)⟩

theorem edgeAt_injective {m : ℕ} {f : Frame m} (ha : alternating f) :
    Function.Injective (edgeAt f) := by
  intro a b hab
  have h₁ := (edgeAt_eq_iff ha a (edgeAt f b)).mp hab
  have h₂ := (edgeAt_eq_iff ha b (edgeAt f b)).mp rfl
  rcases positions_match (f := f) h₁ h₂ with h | h
  · have hrow := congrArg Prod.fst h.1
    have hcol := congrArg (fun p : Pos m => p.2.val) h.1
    exact Prod.ext hrow (Fin.ext hcol)
  · have hleft := congrArg (fun p : Pos m => p.2.val) h.1
    have hright := congrArg (fun p : Pos m => p.2.val) h.2
    change a.2.val = b.2.val + 1 at hleft
    change a.2.val + 1 = b.2.val at hright
    omega

theorem card_graph {m : ℕ} {f : Frame m} (ha : alternating f) :
    (graph f).card = 2 * Len m := by
  rw [graph, Finset.card_image_of_injective _ (edgeAt_injective ha), Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]

private theorem starts_at_zero {m : ℕ} {s l : V m} {f : Frame m}
    (hs : starts s l f) (j : Fin 2) : f (j, 0) = Sum.inl (if j = 0 then s else l) := by
  fin_cases j
  · simpa using hs.1
  · simpa using hs.2

def FrameCertificate {m : ℕ} (s l t r : V m) (D : Finset (E m)) : Prop :=
  D.card = 2 * Len m ∧ ∃ f : Frame m,
    f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
    ((f (0, Fin.last (Len m)) = Sum.inr t ∧ f (1, Fin.last (Len m)) = Sum.inr r) ∨
     (f (0, Fin.last (Len m)) = Sum.inr r ∧ f (1, Fin.last (Len m)) = Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (Len m)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

theorem frame_certificate_iff {m : ℕ} (s l t r : V m) (D : Finset (E m)) :
    FrameCertificate s l t r D ↔
      ∃ f : Frame m, alternating f ∧ starts s l f ∧ ends t r f ∧ graph f = D := by
  unfold FrameCertificate
  constructor
  · rintro ⟨hc, f, hs, hl, ht, he⟩
    have hstart : starts s l f := ⟨hs, hl⟩
    have ha : alternating f := by
      intro j i
      induction i using Fin.induction with
      | zero => simp [starts_at_zero hstart j, shore]
      | succ i ih =>
        obtain ⟨e, _, h | h⟩ := he j i
        · have hmod : 0 = i.val % 2 := by simpa [h.1, shore] using ih
          have hsucc : 1 = (i.val + 1) % 2 := by omega
          change shore (f (j, i.succ)) = (i.val + 1) % 2
          simpa [h.2, shore] using hsucc
        · have hmod : 1 = i.val % 2 := by simpa [h.1, shore] using ih
          have hsucc : 0 = (i.val + 1) % 2 := by omega
          change shore (f (j, i.succ)) = (i.val + 1) % 2
          simpa [h.2, shore] using hsucc
    refine ⟨f, ha, hstart, ht, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro e hmem
      obtain ⟨⟨j, i⟩, hslot⟩ := (mem_graph_iff ha e).mp hmem
      obtain ⟨e', he', hslot'⟩ := he j i
      have heq := ((edgeAt_eq_iff ha (j, i) e).mpr hslot).symm.trans
        ((edgeAt_eq_iff ha (j, i) e').mpr hslot')
      rwa [heq]
    · exact (hc.trans (card_graph ha).symm).le
  · rintro ⟨f, ha, hstart, ht, rfl⟩
    refine ⟨card_graph ha, f, hstart.1, hstart.2, ht, ?_⟩
    intro j i
    let e := edgeAt f (j, i)
    have hslot := (edgeAt_eq_iff ha (j, i) e).mp rfl
    exact ⟨e, (mem_graph_iff ha e).mpr ⟨(j, i), hslot⟩, hslot⟩
private theorem palette_toggle :
    ∀ c a x y : Fin 3, a ≠ c → x ≠ c → y ≠ c → x ≠ y →
      (y = a ↔ x ≠ a) := by
  intro c a x y
  fin_cases c <;> fin_cases a <;> fin_cases x <;> fin_cases y <;> decide

private theorem integration_last_odd (m : ℕ) :
    (Fin.last (Len m)).val % 2 = 1 := by
  change (2*m+1) % 2 = 1
  omega

private def integrationPaint {m : ℕ} (x : Pos m) : Fin 3 :=
  if x.1 = 0 then
    if x.2.val % 2 = 0 then 1 else 0
  else
    if x.2.val % 2 = 0 then 0 else 1

private theorem integrationPaint_ne_two {m : ℕ} (x : Pos m) :
    integrationPaint x ≠ 2 := by
  unfold integrationPaint
  split_ifs <;> decide

private theorem integrationPaint_step {m : ℕ} (j : Fin 2) (i : Fin (Len m)) :
    integrationPaint (j,i.castSucc) ≠ integrationPaint (j,i.succ) := by
  change (if j = 0 then (if i.val % 2 = 0 then 1 else 0)
                else (if i.val % 2 = 0 then 0 else 1) : Fin 3) ≠
         (if j = 0 then (if (i.val+1) % 2 = 0 then 1 else 0)
                else (if (i.val+1) % 2 = 0 then 0 else 1) : Fin 3)
  by_cases hj : j = 0 <;> by_cases hi : i.val % 2 = 0
  all_goals
    have hs : ((i.val+1) % 2 = 0) ↔ ¬ i.val % 2 = 0 := by omega
    simp [hj, hi, hs]

theorem pairFits_graph_iff_frameGood {m : ℕ} {s l t r : V m} {f : Frame m}
    (hf : alternating f) (hstart : starts s l f) (hend : ends t r f) :
    pairFits s t (graph f) ↔ frameGood t f := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hsp, htp, hav, hproper⟩
    let color : V m ⊕ V m → Fin 3 := Sum.elim left right
    have hav' (x : V m ⊕ V m) : color x ≠ c := by
      cases x with
      | inl i => exact (hav i).1
      | inr i => exact (hav i).2
    have hstep (j : Fin 2) (i : Fin (Len m)) :
        color (f (j,i.castSucc)) ≠ color (f (j,i.succ)) := by
      have hm : edgeAt f (j,i) ∈ graph f :=
        Finset.mem_image.mpr ⟨(j,i), Finset.mem_univ _, rfl⟩
      have hne := hproper _ hm
      rcases (edgeAt_eq_iff hf (j,i) (edgeAt f (j,i))).mp rfl with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · change f (j,i.castSucc) = _ at h₀
        change f (j,i.succ) = _ at h₁
        rw [h₀,h₁]
        exact hne
      · change f (j,i.castSucc) = _ at h₀
        change f (j,i.succ) = _ at h₁
        rw [h₀,h₁]
        exact hne.symm
    have along (j : Fin 2) (i : Fin (Len m+1)) :
        color (f (j,i)) = color (f (j,0)) ↔ i.val % 2 = 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        change color (f (j,i.succ)) = color (f (j,0)) ↔ (i.val+1) % 2 = 0
        rw [palette_toggle c (color (f (j,0))) _ _
          (hav' _) (hav' _) (hav' _) (hstep j i)]
        change (¬ color (f (j,i.castSucc)) = color (f (j,0))) ↔ (i.val+1) % 2 = 0
        rw [ih]
        change (¬ i.val % 2 = 0) ↔ (i.val+1) % 2 = 0
        omega
    intro ht
    have hlast := along 0 (Fin.last (Len m))
    rw [ht, hstart.1] at hlast
    have hdiff : left s ≠ right t := by
      intro he
      have h := hlast.mp he.symm
      have ho := integration_last_odd m
      change Len m % 2 = 1 at ho
      change Len m % 2 = 0 at h
      omega
    exact htp ((palette_toggle c p (left s) (right t)
      hcp.symm (hav s).1 (hav t).2 hdiff).mpr hsp)
  · intro hgood
    have hright : f (1,Fin.last (Len m)) = Sum.inr t :=
      hend.elim (fun h => (hgood h.1).elim) And.right
    refine ⟨2, 0, fun i => integrationPaint (f.symm (.inl i)),
      fun i => integrationPaint (f.symm (.inr i)), by decide, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [← hstart.1, f.symm_apply_apply]
      simp [integrationPaint]
    · dsimp only
      rw [← hright, f.symm_apply_apply]
      have hi : (Fin.last (Len m)).val % 2 ≠ 0 := by
        rw [integration_last_odd]
        decide
      have hj : (1 : Fin 2) ≠ 0 := by decide
      simp only [integrationPaint, ite_eq_right hj, ite_eq_right hi]
      decide
    · intro i
      exact ⟨integrationPaint_ne_two _, integrationPaint_ne_two _⟩
    · intro e he
      obtain ⟨⟨j,i⟩, he⟩ := (mem_graph_iff hf e).mp he
      dsimp only
      rcases he with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
      · rw [← h₀, ← h₁, f.symm_apply_apply, f.symm_apply_apply]
        exact integrationPaint_step j i
      · rw [← h₀, ← h₁, f.symm_apply_apply, f.symm_apply_apply]
        exact (integrationPaint_step j i).symm

end ChartPath

namespace ChartPath
open Finset
private def node {m : Nat} (b : Bool) (z : Slot m) : Pos m :=
  (z.1,if z.2.val % 2=b.toNat then z.2.castSucc else z.2.succ)
private def vertex {m : Nat} (b : Bool) (e : E m) : V m := if b then e.2 else e.1
private def tag {m : Nat} (b : Bool) (v : V m) : V m ⊕ V m := if b then .inr v else .inl v
private lemma node_val {m} (b : Bool) (z : Slot m) :
    (node b z).2.val=z.2.val ∨ (node b z).2.val=z.2.val+1 := by
  unfold node
  split <;> simp
private lemma at_node {m} {f : Frame m} (alt : alternating f) (b : Bool) (z : Slot m) :
    f (node b z)=tag b (vertex b (edgeAt f z)) := by
  have par := alt z.1 z.2.castSucc
  have ends := (edgeAt_eq_iff alt z (edgeAt f z)).mp rfl
  change shore (f (z.1,z.2.castSucc)) = z.2.val % 2 at par
  rcases ends with ⟨u,v⟩|⟨v,u⟩
  · rw [u] at par
    change 0 = z.2.val % 2 at par
    cases b <;> simp [node,tag,vertex,par.symm,u,v]
  · rw [v] at par
    change 1 = z.2.val % 2 at par
    cases b <;> simp [node,tag,vertex,par.symm,u,v]
private lemma same_node {m} {f : Frame m} (alt : alternating f) (b : Bool) (x y : Slot m) :
    vertex b (edgeAt f x)=vertex b (edgeAt f y) ↔ node b x=node b y := by
  constructor
  · intro h
    exact f.injective ((at_node alt b x).trans ((congrArg (tag b) h).trans (at_node alt b y).symm))
  · intro h
    have z := (at_node alt b x).symm.trans ((congrArg f h).trans (at_node alt b y))
    cases b <;> simpa [tag,vertex] using z
private lemma node_triple {m} (b : Bool) (x y z : Slot m) (a : node b x=node b y) (c : node b x=node b z) :
    x=y ∨ x=z ∨ y=z := by
  have p1 : x.1=y.1 := congrArg (fun q : Pos m => q.1) a
  have p2 : x.1=z.1 := congrArg (fun q : Pos m => q.1) c
  have q1 := congrArg (fun u : Pos m => u.2.val) a
  have q2 := congrArg (fun u : Pos m => u.2.val) c
  have hx := node_val b x
  have hy := node_val b y
  have hz := node_val b z
  by_cases t : x.2.val=y.2.val
  · exact Or.inl (Prod.ext p1 (Fin.ext t))
  by_cases u : x.2.val=z.2.val
  · exact Or.inr (Or.inl (Prod.ext p2 (Fin.ext u)))
  exact Or.inr (Or.inr (Prod.ext (p1.symm.trans p2) (Fin.ext (by omega))))
private lemma edge_triple {m} {f : Frame m} (alt : alternating f) (b : Bool) {x y z : E m}
    (hx : x∈graph f) (hy : y∈graph f) (hz : z∈graph f)
    (xy : vertex b x=vertex b y) (xz : vertex b x=vertex b z) : x=y ∨ x=z ∨ y=z := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  rcases node_triple b i j k ((same_node alt b i j).mp xy) ((same_node alt b i k).mp xz) with eq|eq|eq <;> simp [eq]
private def neigh {n : Nat} (D : Finset (Fin n × Fin n)) (v : Fin n) := univ.filter (fun w => (v,w)∈D)
private lemma mem_neigh {n} {D : Finset (Fin n × Fin n)} {v w : Fin n} : w ∈ neigh D v ↔ (v,w) ∈ D := by simp [neigh]
private lemma row_nonempty {m} {f : Frame m} (alt : alternating f) (v : V m) : (neigh (graph f) v).Nonempty := by
  let p := f.symm (.inl v)
  have fp : f p=Sum.inl v := f.apply_symm_apply _
  have par := alt p.1 p.2
  change shore (f p)=p.2.val % 2 at par
  rw [fp] at par
  change 0=p.2.val % 2 at par
  have hb : p.2.val < Len m := by have := p.2.isLt; simp only [Len] at *; omega
  let z : Slot m := (p.1,⟨p.2.val,hb⟩)
  have nz : node false z=p := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [node,z,par.symm]
  have ax := at_node alt false z
  rw [nz,fp] at ax
  have left : v=(edgeAt f z).1 := Sum.inl.inj ax
  exact ⟨(edgeAt f z).2,mem_neigh.mpr (left ▸ mem_image.mpr ⟨z,mem_univ _,rfl⟩)⟩
private lemma only_start {m} {f : Frame m} (alt : alternating f) {s l : V m} (hs : starts s l f)
    {z : Slot m} (he : (edgeAt f z).1=s) : z=(0,0) := by
  have ex := at_node alt false z
  change f (node false z)=Sum.inl (edgeAt f z).1 at ex
  rw [he] at ex
  have ie : node false z=(0,0) := f.injective (ex.trans hs.1.symm)
  have r : z.1=0 := congrArg Prod.fst ie
  have c : (node false z).2.val=0 := congrArg (fun p : Pos m => p.2.val) ie
  have opt := node_val false z
  exact Prod.ext r (Fin.ext (by change z.2.val=0; omega))
end ChartPath

namespace ChartPath
open Finset
private lemma names {n : Nat} (D : Finset (Fin n × Fin n)) (v : Fin n) (hn : (neigh D v).Nonempty) :
    rowName D v.val false=((neigh D v).min' hn).val ∧ rowName D v.val true=((neigh D v).max' hn).val := by
  classical
  have h : (univ.filter (fun w : Fin n => (v,w)∈D)).Nonempty := hn
  simp [rowName,v.isLt,h,neigh]
private lemma endpoints_row {m} {f : Frame m} (alt : alternating f) {e : E m} (he : e∈graph f) :
    e.2.val=rowName (graph f) e.1.val false ∨ e.2.val=rowName (graph f) e.1.val true := by
  classical
  let D := graph f
  let A := neigh D e.1
  have ha : A.Nonempty := row_nonempty alt e.1
  obtain ⟨hl,hr⟩ := names D e.1 ha
  have a := (A.min'_mem ha)
  have b := (A.max'_mem ha)
  have m0 := mem_neigh.mp a
  have m1 := mem_neigh.mp b
  have cases3 := edge_triple alt false he m0 m1 rfl rfl
  rcases cases3 with eq|eq|eq
  · exact Or.inl ((congrArg (fun w : E m => w.2.val) eq).trans hl.symm)
  · exact Or.inr ((congrArg (fun w : E m => w.2.val) eq).trans hr.symm)
  · have hh := congrArg (fun w : E m => w.2.val) eq
    have mem : e.2∈A := mem_neigh.mpr he
    have x : (A.min' ha).val ≤ e.2.val := A.min'_le _ mem
    have y : e.2.val ≤ (A.max' ha).val := A.le_max' _ mem
    change (A.min' ha).val=(A.max' ha).val at hh
    exact Or.inl ((le_antisymm (y.trans_eq hh.symm) x).trans hl.symm)
private noncomputable def encodeEdge {n N} (D : Finset (Fin n × Fin n)) (cap : 2*n≤N) (e : Fin n × Fin n) : Fin N :=
  ⟨2*e.1.val+(if e.2.val=rowName D e.1.val false then 0 else 1),by have := e.1.isLt; split <;> omega⟩
private lemma code_data {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N) {e : E m} (he : e∈graph f) :
    let i := encodeEdge (graph f) cap e
    slotLive (Len m+1) (rowName (graph f)) i.val ∧ i.val/2=e.1.val ∧ slotCol (rowName (graph f)) i.val=e.2.val := by
  classical
  dsimp only
  have h := endpoints_row alt he
  have v := e.1.isLt
  by_cases lo : e.2.val=rowName (graph f) e.1.val false
  · have val : (encodeEdge (graph f) cap e).val=2*e.1.val := by simp [encodeEdge,lo]
    simp only [val,slotLive,slotCol]
    have md : 2*e.1.val % 2=0 := by omega
    have div : 2*e.1.val/2=e.1.val := by omega
    simp [md,div,lo] <;> omega
  · have high := h.resolve_left lo
    have val : (encodeEdge (graph f) cap e).val=2*e.1.val+1 := by simp [encodeEdge,lo]
    simp only [val,slotLive,slotCol]
    have md : (2*e.1.val+1) % 2=1 := by omega
    have div : (2*e.1.val+1)/2=e.1.val := by omega
    have ne : rowName (graph f) e.1.val false≠rowName (graph f) e.1.val true := fun eq => lo (high.trans eq.symm)
    simp [md,div,ne,high]
    omega
private lemma code_inj {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N)
    {e g : E m} (he : e∈graph f) (hg : g∈graph f) (eq : encodeEdge (graph f) cap e=encodeEdge (graph f) cap g) : e=g := by
  obtain ⟨_,ra,ca⟩ := code_data alt cap he
  obtain ⟨_,rb,cb⟩ := code_data alt cap hg
  rw [eq] at ra ca
  exact Prod.ext (Fin.ext (ra.symm.trans rb)) (Fin.ext (ca.symm.trans cb))
private lemma live_decode {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N) (i : Fin N)
    (live : slotLive (Len m+1) (rowName (graph f)) i.val) :
    ∃ e∈graph f, encodeEdge (graph f) cap e=i := by
  classical
  let D := graph f
  let v : V m := ⟨i.val/2,by have := live.1; omega⟩
  let A := neigh D v
  have ha : A.Nonempty := row_nonempty alt v
  obtain ⟨hl,hr⟩ := names D v ha
  by_cases h : i.val % 2=0
  · let w := A.min' ha
    refine ⟨(v,w),mem_neigh.mp (A.min'_mem ha),Fin.ext ?_⟩
    have eq : w.val=rowName D v.val false := hl.symm
    change 2*v.val+(if w.val=rowName D v.val false then 0 else 1)=i.val
    rw [ite_eq_left eq]
    dsimp [v]; omega
  · let w := A.max' ha
    refine ⟨(v,w),mem_neigh.mp (A.max'_mem ha),Fin.ext ?_⟩
    have ne := live.2.resolve_left h
    have eq : w.val≠rowName D v.val false := fun z => ne (z.symm.trans hr.symm)
    change 2*v.val+(if w.val=rowName D v.val false then 0 else 1)=i.val
    rw [ite_eq_right eq]
    dsimp [v]; omega
private lemma key_code {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N) (b : Bool)
    {e : E m} (he : e∈graph f) : slotKey b N (Len m+1) (rowName (graph f)) (encodeEdge (graph f) cap e).val=(vertex b e).val := by
  obtain ⟨live,r,c⟩ := code_data alt cap he
  cases b <;> simp [slotKey,live,r,c,vertex]
end ChartPath

namespace ChartPath
open Finset
private lemma perm_of_triples {a : Type*} [DecidableEq a] (K : a → Nat)
    (three : ∀ x y z, K x=K y → K x=K z → x=y ∨ x=z ∨ y=z) :
    ∃ p : Equiv.Perm a, ∀ i j, K j=K i ↔ j=i ∨ j=p i := by
  classical
  let f (i : a) := if h : ∃ j, j≠i ∧ K j=K i then h.choose else i
  have char (i j) : K j=K i ↔ j=i ∨ j=f i := by
    by_cases ex : ∃ w, w≠i ∧ K w=K i
    · have hf : f i=ex.choose := dite_eq_left ex
      have nz : f i≠i := hf ▸ ex.choose_spec.1
      have eq : K (f i)=K i := hf ▸ ex.choose_spec.2
      constructor
      · intro good
        rcases three i j (f i) good.symm eq.symm with e|e|e
        · exact Or.inl e.symm
        · exact False.elim (nz e.symm)
        · exact Or.inr e
      · rintro (rfl|rfl)
        · rfl
        · exact eq
    · have hf : f i=i := dite_eq_right ex
      rw [hf,or_self]
      exact ⟨fun h => by by_contra ne; exact ex ⟨j,ne,h⟩,fun h => congrArg K h⟩
  have inv (i) : f (f i)=i := by
    by_cases fixed : f i=i
    · rw [fixed,fixed]
    have key := (char i (f i)).mpr (Or.inr rfl)
    exact (((char (f i) i).mp key.symm).resolve_left (Ne.symm fixed)).symm
  exact ⟨⟨f,f,inv,inv⟩,char⟩
private lemma class_perm {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N) (b : Bool) :
    ∃ p : Equiv.Perm (Fin N), ∀ i j : Fin N,
      slotKey b N (Len m+1) (rowName (graph f)) j.val=slotKey b N (Len m+1) (rowName (graph f)) i.val ↔ j=i ∨ j=p i := by
  classical
  let K (i : Fin N) := slotKey b N (Len m+1) (rowName (graph f)) i.val
  have classify (i : Fin N) : (∃ e∈graph f, encodeEdge (graph f) cap e=i ∧ K i=(vertex b e).val ∧ K i<N) ∨ K i=N+i.val := by
    by_cases hi : slotLive (Len m+1) (rowName (graph f)) i.val
    · obtain ⟨e,he,h⟩ := live_decode alt cap i hi
      have k := key_code alt cap b he
      rw [h] at k
      refine Or.inl ⟨e,he,h,k,?_⟩
      have size := (vertex b e).isLt
      change K i=(vertex b e).val at k
      omega
    · exact Or.inr (by simp [K,slotKey,hi])
  apply perm_of_triples K
  intro i j k ij ik
  rcases classify i with ⟨a,ha,ai,ka,small⟩|big
  · rcases classify j with ⟨g,hg,gj,kg,smj⟩|bigj
    · rcases classify k with ⟨h,hh,hk,kh,smk⟩|bigk
      · have ag : vertex b a=vertex b g := Fin.ext (ka.symm.trans (ij.trans kg))
        have ah : vertex b a=vertex b h := Fin.ext (ka.symm.trans (ik.trans kh))
        rcases edge_triple alt b ha hg hh ag ah with p|p|p
        · exact Or.inl (ai.symm.trans ((congrArg (encodeEdge _ cap) p).trans gj))
        · exact Or.inr (Or.inl (ai.symm.trans ((congrArg (encodeEdge _ cap) p).trans hk)))
        · exact Or.inr (Or.inr (gj.symm.trans ((congrArg (encodeEdge _ cap) p).trans hk)))
      · omega
    · omega
  · rcases classify j with ⟨_,_,_,_,small⟩|bigj
    · omega
    · exact Or.inl (Fin.ext (by omega))
end ChartPath

namespace ChartPath
open Finset
private lemma slot_mem {m} (f : Frame m) (z : Slot m) : edgeAt f z ∈ graph f := mem_image.mpr ⟨z,mem_univ _,rfl⟩
private def position {m : Nat} (i : Nat) (hi : i<Len m) : Slot m := (0,⟨i,hi⟩)
private lemma neighboring {m} (i : Nat) (hi : i+1<Len m) :
    let b := decide (i % 2=0)
    node b (position i (by omega))=node b (position (i+1) hi) := by
  dsimp only
  apply Prod.ext
  · rfl
  · apply Fin.ext
    by_cases h : i % 2=0
    · have h1 : (i+1) % 2=1 := by omega
      simp [node,position,h,h1]
    · have h0 : i % 2=1 := by omega
      have h1 : (i+1) % 2=0 := by omega
      simp [node,position,h0,h1]
private lemma start_edge {m N} {f : Frame m} (alt : alternating f) (cap : 2*(Len m+1)≤N)
    {s l : V m} (hs : starts s l f) :
    encodeEdge (graph f) cap (edgeAt f (0,0)) = ⟨2*s.val,by have := s.isLt; omega⟩ := by
  classical
  let e := edgeAt f (0,0)
  have np : node false ((0,0) : Slot m)=(0,0) := by simp [node]
  have a := at_node alt false ((0,0) : Slot m)
  rw [np,hs.1] at a
  have left : s=e.1 := Sum.inl.inj a
  let A := neigh (graph f) s
  have non : A.Nonempty := row_nonempty alt s
  have hm := mem_neigh.mp (A.min'_mem non)
  obtain ⟨z,_,hz⟩ := mem_image.mp hm
  have edge1 : (edgeAt f z).1=s := congrArg (fun w : E m => w.1) hz
  have eq := only_start alt hs edge1
  rw [eq] at hz
  have edge2 : e.2=A.min' non := congrArg (fun w : E m => w.2) hz
  have low := (names (graph f) s non).1
  have val : e.2.val=rowName (graph f) e.1.val false := by rw [←left,low]; exact congrArg Fin.val edge2
  apply Fin.ext
  change 2*e.1.val+(if e.2.val=rowName (graph f) e.1.val false then 0 else 1)=2*s.val
  rw [ite_eq_left val,←left,Nat.add_zero]

theorem slot_chart {m N : Nat} (s l t r : V m) (D : Finset (E m)) (hD : FrameCertificate s l t r D) (cap : 2*(Len m+1)≤N) :
    (∀ v : V m, (univ.filter (fun w : V m => (v,w)∈D)).Nonempty) ∧
    ∃ left right : Equiv.Perm (Fin N),
      (∀ i j : Fin N, slotKey false N (Len m+1) (rowName D) j.val=slotKey false N (Len m+1) (rowName D) i.val ↔ j=i ∨ j=left i) ∧
      (∀ i j : Fin N, slotKey true N (Len m+1) (rowName D) j.val=slotKey true N (Len m+1) (rowName D) i.val ↔ j=i ∨ j=right i) ∧
      (pairFits s t D ↔ slotCol (rowName D) (((right.trans left : Equiv.Perm (Fin N))^[m]) (⟨2*s.val,by have := s.isLt; omega⟩ : Fin N)).val ≠ t.val) := by
  classical
  obtain ⟨f,alt,hs,hend,rfl⟩ := (frame_certificate_iff _ _ _ _ _).mp hD
  obtain ⟨left,lp⟩ := class_perm alt cap false
  obtain ⟨right,rp⟩ := class_perm alt cap true
  refine ⟨row_nonempty alt,left,right,lp,rp,?_⟩
  let D := graph f
  let code (z : Slot m) := encodeEdge D cap (edgeAt f z)
  have inj : Function.Injective code := fun x y h => edgeAt_injective alt (code_inj alt cap (slot_mem f x) (slot_mem f y) h)
  let key (b : Bool) (z : Fin N) := slotKey b N (Len m+1) (rowName D) z.val
  have kc (b : Bool) (z : Slot m) : key b (code z)=(vertex b (edgeAt f z)).val := key_code alt cap b (slot_mem f z)
  have step (j : Nat) (hj : j+1<Len m) :
      (if j % 2=0 then right else left) (code (position j (by omega)))=code (position (j+1) hj) := by
    let x := position (m:=m) j (by omega)
    let y := position (m:=m) (j+1) hj
    let b := decide (j % 2=0)
    have neq : code y ≠ code x := by
      intro eq
      have w := congrArg (fun q : Slot m => q.2.val) (inj eq)
      change j+1=j at w
      omega
    have eq := (same_node alt b x y).mpr (neighboring j hj)
    have k : key b (code y) = key b (code x) := (kc b y).trans ((congrArg Fin.val eq.symm).trans (kc b x).symm)
    by_cases par : j % 2=0
    · have g : key true (code y)=key true (code x) := by simpa [b,par] using k
      exact (ite_eq_left par) ▸ (((rp _ _).mp g).resolve_left neq).symm
    · have g : key false (code y)=key false (code x) := by simpa [b,par] using k
      exact (ite_eq_right par) ▸ (((lp _ _).mp g).resolve_left neq).symm
  let startIndex : Fin N := ⟨2*s.val,by have := s.isLt; omega⟩
  have trace (j : Nat) (hj : j≤m) : ((right.trans left : Equiv.Perm (Fin N))^[j]) startIndex = code (position (2*j) (by dsimp [Len]; omega)) := by
    induction j with
    | zero => exact (start_edge alt cap hs).symm
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have h0 := step (2*j) (by dsimp [Len]; omega)
      have h1 := step (2*j+1) (by dsimp [Len]; omega)
      rw [ite_eq_left (show 2*j % 2=0 by omega)] at h0
      rw [ite_eq_right (show ¬(2*j+1) % 2=0 by omega)] at h1
      change left (right _) = _
      rw [h0,h1]
      apply congrArg code
      apply Prod.ext
      · rfl
      · apply Fin.ext; change 2*j+1+1=2*(j+1); omega
  let z := position (m:=m) (2*m) (by dsimp [Len]; omega)
  have last : node true z=(0,Fin.last (Len m)) := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      simp [node,z,position,Len]
  have near := at_node alt true z
  rw [last] at near
  have finish := (code_data alt cap (slot_mem f z)).2.2
  rw [pairFits_graph_iff_frameGood alt hs hend]
  change frameGood t f ↔ slotCol (rowName D) (((right.trans left : Equiv.Perm (Fin N))^[m]) startIndex).val≠t.val
  rw [trace m le_rfl]
  change _ ↔ slotCol (rowName D) (code z).val≠t.val
  rw [show slotCol (rowName D) (code z).val=(edgeAt f z).2.val from finish]
  unfold frameGood
  change f (0,Fin.last (Len m)) = Sum.inr (edgeAt f z).2 at near
  rw [near]
  simp [Fin.ext_iff]
end ChartPath

end PEqualNP.Outside.L_lib_3055
open PEqualNP.Outside.L_lib_3055 in
theorem PEqualNP.Outside.L_lib_3055 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∃ K : ℕ, 0 < K ∧ ∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  let d := Nat.clog 2 n
  let arity := n*(2*d)
  ∃ (enc dec : PEqualNP.CircuitLowerBounds.Circuit)
    (tap : Fin (2*d) → Fin (n+enc.size)),
    PEqualNP.MetaComplexity.FanInTwo enc ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack n enc ∧
    PEqualNP.MetaComplexity.FanInTwo dec ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack arity dec ∧
    dec.output < arity + dec.size ∧ enc.size ≤ K*n ∧
    dec.size ≤ K*n*(d+1)^4 ∧ n*enc.size + dec.size ≤ K*n^2 ∧
    let bits := fun (S : Finset V) => List.ofFn (fun j : Fin (2*d) =>
      (enc.wires (List.ofFn (fun v : V => decide (v ∈ S)))).getD (tap j).val false)
    (∀ (S : Finset V) (hne : S.Nonempty) (j : Fin (2*d)),
      (bits S).getD j.val false =
        (if j.val < d then (S.min' hne).val.testBit j.val
         else (S.max' hne).val.testBit (j.val-d))) ∧
    ∀ D ∈ F,
      let input := (List.ofFn (fun i : V =>
        bits (Finset.univ.filter (fun v : V => (i,v) ∈ D)))).flatten
      (dec.eval input = true ↔ good D) := by
  classical
  refine ⟨16000000064,by decide,?_⟩
  intro m
  dsimp only
  intro s l t r hs ht
  let n := 2*m+2
  let d := Nat.clog 2 n
  let w := d+1
  let N := 2^w
  let P := SortNet.sort w
  have hn : 1<n := by dsimp [n];omega
  have hd : 0<d := Nat.clog_pos (by decide : 1<2) hn
  have cap : n≤2^d := Nat.le_pow_clog (by decide : 1<2) n
  have dsmall : d≤n := Nat.clog_le_of_le_pow (show n<2^n from Nat.lt_two_pow_self).le
  have nslot : 2*n≤N := by dsimp [N,w];rw [pow_succ];omega
  have msmall : m<2^d := by dsimp [n] at cap;omega
  have termBound : t.val<N := by have h : t.val<n := t.isLt;omega
  have startBound : 2*s.val<N := by have h : s.val<n := s.isLt;omega
  obtain ⟨enc,tap,fanE,backE,sizeE,spec⟩ := encoder n d (by omega) dsmall
  obtain ⟨dec,fanD,backD,outD,costD,evalD⟩ := decoder P n d m (2*s.val) t.val termBound
  have sizeD := costD.trans (coreBound P (by omega : 0<n) (logPow hn) (SortNet.sort_cost w))
  have coarse := polylog hn
  change (d+1)^4≤160000*n at coarse
  refine ⟨enc,dec,tap,fanE,backE,fanD,backD,outD,?_,?_,?_,?_,?_⟩
  · exact sizeE.trans (Nat.mul_le_mul_right n (by decide))
  · exact sizeD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n (by decide)))
  · calc
      n*enc.size+dec.size ≤ n*(64*n)+(100000*n)*(160000*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left n sizeE) (sizeD.trans (Nat.mul_le_mul_left _ coarse))
      _ = 16000000064*n^2 := by ring
  · intro S h j
    simpa [List.getD_eq_getElem?_getD,j.isLt,sameDecide,sameIte] using spec S h j
  · intro D hD
    have cert : ChartPath.FrameCertificate s l t r D := by
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,ChartPath.FrameCertificate] using hD
    obtain ⟨rows,L,R,leftKeys,rightKeys,path⟩ := ChartPath.slot_chart s l t r D cert nslot
    let bits (i : Fin n) (j : Fin (2*d)) :=
      (enc.wires (List.ofFn (fun v : Fin n=>decide (v∈Finset.univ.filter (fun v : Fin n=>(i,v)∈D))))).getD
        (tap j).val false
    let x := packed (by omega : 0<2*d) bits
    have raw : rawRow x=rowName D := packed_row hd cap D rows bits (fun i j=>spec _ (rows i) j)
    suffices test : dec.eval ((List.ofFn (fun i : Fin n=>List.ofFn (bits i))).flatten)=true ↔ ChartPath.pairFits s t D by
      simpa only [bits,ChartPath.pairFits,sameFilter,sameDecide] using test
    rw [←packed_list (by omega : 0<2*d),evalD]
    have pairs (b : Bool) (i j : Fin N) :
        slotKey b N n (rawRow x) j.val=slotKey b N n (rawRow x) i.val ↔ j=i ∨ j=(if b then R else L) i := by
      rw [raw]
      cases b
      · exact leftKeys i j
      · exact rightKeys i j
    have sorted (a : Nat→Nat) : Monotone (fun i : Fin N=>SortNet.run P a i.val) :=
      fun _ j le=>SortNet.sort_ascending w a le j.isLt
    have endpoint := terminal_ok P m msmall (SortNet.sort_inside w) sorted x L R pairs ⟨2*s.val,startBound⟩
    change terminal P m x (2*s.val)≠t.val ↔ _
    rw [endpoint,raw]
    exact path.symm

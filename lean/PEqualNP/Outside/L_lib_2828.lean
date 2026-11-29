import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn
import PEqualNP.Defs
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

namespace PEqualNP.Outside.L_lib_2828

open Finset
open scoped Classical

/- Metric height extension and the monotone gate bank below adapt L-lib-2725, PR 66583. -/
namespace HeightExtension

def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem bit_step {a b : Bool} (e : a ≠ b) :
    bitInt b - bitInt a = 1 ∨ bitInt b - bitInt a = -1 := by
  cases a <;> cases b <;> norm_num [bitInt] at *

variable {V : Type*} {G : SimpleGraph V}

theorem walk_parity (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    {a b : V} (p : G.Walk a b) :
    ((p.length : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w near p ih =>
    have e := bit_step (bip u v near)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_parity (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b) (a b : V) :
    ((G.dist a b : ℤ) - (bitInt (side b) - bitInt (side a))) % 2 = 0 := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_parity side bip p

theorem walk_limit (H : V → ℤ) (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    {a b : V} (p : G.Walk a b) : H b-H a ≤ (p.length:ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have upper := neg_le_abs (H u-H v)
    rw [slope u v e] at upper
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem dist_limit (connected : G.Connected) (H : V → ℤ)
    (slope : ∀ a b, G.Adj a b → |H a-H b|=1) (a b : V) :
    H b-H a ≤ (G.dist a b:ℤ) := by
  obtain ⟨p,e⟩ := connected.exists_walk_length_eq_dist a b
  rw [← e]
  exact walk_limit H slope p

theorem walk_height_parity (H : V → ℤ) (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    {a b : V} (p : G.Walk a b) : (H b - H a - (p.length:ℤ)) % 2 = 0 := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have dv := slope u v e
    rcases (abs_eq_abs.mp (show |H u-H v| = |(1:ℤ)| by simpa using dv)) with a | a
    · simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
      omega

theorem height_parity (connected : G.Connected) (H : V → ℤ)
    (slope : ∀ a b, G.Adj a b → |H a-H b|=1)
    (side : V → Bool) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    {a b : V} (same : side a = side b) : (H b-H a) % 2=0 := by
  obtain ⟨p,_⟩ := connected.exists_walk_length_eq_dist a b
  have u := walk_parity side bip p
  have v := walk_height_parity H slope p
  rw [same,sub_self,sub_zero] at u
  omega

theorem extend [Fintype V] (connected : G.Connected) (side : V → Bool)
    (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (pin : V → Prop) (value : V → ℤ)
    (parity : ∀ a, pin a → (value a-bitInt (side a)) % 2=0)
    (bounded : ∀ a b, pin a → pin b → value b-value a ≤ (G.dist a b:ℤ)) :
    ∃ H : V → ℤ, (∀ a, pin a → H a = value a) ∧
      ∀ a b, G.Adj a b → |H a-H b|=1 := by
  classical
  by_cases occupied : ∃ a, pin a
  · let pins := (Finset.univ : Finset V).filter pin
    let score (a b : V) : ℤ := value a+(G.dist a b:ℤ)
    let values (b : V) := pins.image (fun a => score a b)
    have nonempty (b : V) : (values b).Nonempty := by
      obtain ⟨a,h⟩ := occupied
      exact ⟨score a b,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
    let H (b : V) := (values b).min' (nonempty b)
    have minimize (a b : V) (ha : pin a) : H b ≤ score a b :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩)
    have attainable (b : V) : ∃ a, pin a ∧ H b = score a b := by
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp (Finset.min'_mem (values b) (nonempty b))
      exact ⟨a,(Finset.mem_filter.mp ha).2,e.symm⟩
    have exactPins (b : V) (hb : pin b) : H b = value b := by
      have top := minimize b b hb
      have low : value b ≤ H b := by
        obtain ⟨a,ha,e⟩ := attainable b
        rw [e]
        have u := bounded a b ha hb
        dsimp [score]
        omega
      simp [score] at top
      exact le_antisymm top low
    have edgeUpper (a b : V) (e : G.Adj a b) : H b ≤ H a+1 := by
      obtain ⟨s,hs,eq⟩ := attainable a
      have upper := minimize s b hs
      have tri := connected.dist_triangle (u:=s) (v:=a) (w:=b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr e] at tri
      dsimp [score] at upper eq
      omega
    have heightPar (a : V) : (H a-bitInt (side a)) % 2=0 := by
      obtain ⟨s,hs,e⟩ := attainable a
      have p := parity s hs
      have pd := dist_parity connected side bip s a
      dsimp [score] at e
      omega
    refine ⟨H,exactPins,fun a b e => ?_⟩
    have u := edgeUpper a b e
    have v := edgeUpper b a e.symm
    have pa := heightPar a
    have pb := heightPar b
    rcases bit_step (bip a b e) with w | w
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
    · have k : H a-H b=1 ∨ H a-H b= -1 := by omega
      rcases k with x | x <;> norm_num [x]
  · refine ⟨fun a => bitInt (side a),fun a ha => (occupied ⟨a,ha⟩).elim,?_⟩
    intro a b e
    rcases bit_step (bip b a e.symm) with h | h <;> norm_num [h]

end HeightExtension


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

abbrev RelFn (n : Nat) (I J : Type) := I → I → J → J → PredFn n

def nextRel {n I J} (R : RelFn n I J) (m : I) : RelFn n I J := fun i j a b x =>
  R i j a b x ∧ ∃ z, R i m a z x ∧ R m j z b x ∧ R m m z z x

theorem sweep {n : Nat} {I J : Type} [Fintype I] [Fintype J] (ms : List I) (B : Bank n) (R : RelFn n I J)
    (hh : ∀ i j a b, B.WireP (R i j a b)) :
    B.Grow (ms.length * (Fintype.card (I×I×J×J) * (4*Fintype.card J+2)))
      (fun C => ∀ i j a b, C.WireP ((ms.foldl nextRel R) i j a b)) := by
  induction ms generalizing B R with
  | nil => simpa using (Bank.Grow.pure B hh)
  | cons m ms ih =>
    let T := I×I×J×J
    let W := fun p : T => nextRel R m p.1 p.2.1 p.2.2.1 p.2.2.2
    have build (p : T) : B.Build (4*Fintype.card J+2) (W p) := by
      rcases p with ⟨i,j,a,b⟩
      exact (Bank.bothP (Bank.givenP (hh i j a b)) (Bank.someP (fun z : J =>
        Bank.bothP (Bank.givenP (hh i m a z)) (Bank.bothP (Bank.givenP (hh m j z b)) (Bank.givenP (hh m m z z)))))).weaken
        (by omega) (fun _ => Iff.rfl)
    have step := Bank.collectP build B (fun h => h)
    have rest := step.bind (fun C _ hC => ih C (nextRel R m) (fun i j a b => hC (i,j,a,b)))
    exact rest.weaken (by simp [T, Nat.succ_mul, Nat.add_comm]) (fun _ h => h)


theorem linear_term (x y n : Nat) : x^(n+1) + (n+1)*y*x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (x^(n+1)+(n+1)*y*x^n)*(x+y) := by
        simp only [pow_succ]
        nlinarith only [Nat.zero_le (n*y*y*x^n), Nat.zero_le (y*y*x^n)]
      _ ≤ _ := by simpa only [pow_succ (x+y) (n+1)] using Nat.mul_le_mul_right (x+y) ih

theorem cover_lengths (t : Nat) : ∃ M : Nat,
    M ≤ (4*(t+1)*3^t+2^t-1)/2^t ∧ 3^t*(3^t-2^t)^M < (3^t)^M := by
  let A := 2^t
  let Q := 3^t
  let B := Q-A
  let m := (Q+A-1)/A
  let blocks := 2*(t+1)
  have hp : 0 < A := pow_pos (by decide) _
  have hq : 0 < Q := pow_pos (by decide) _
  have haq : A ≤ Q := Nat.pow_le_pow_left (by decide) _
  have hba : B + A = Q := Nat.sub_add_cancel haq
  have hma : m*A ≤ 2*Q := (Nat.div_mul_le_self _ _).trans (by omega)
  have ham : Q ≤ m*A := by
    have h := Nat.mod_lt (Q+A-1) hp
    have he := Nat.mod_add_div (Q+A-1) A
    change Q ≤ ((Q+A-1)/A)*A
    rw [Nat.mul_comm]
    omega
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at ham; exact (Nat.not_le_of_lt hq) ham)
  have hblock : 2*B^m ≤ Q^m := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hh := linear_term B A l
    rw [hba] at hh
    rw [hl] at ham ⊢
    have hB : B ≤ (l+1)*A := (Nat.sub_le _ _).trans ham
    have hprod := Nat.mul_le_mul_right (B^l) hB
    calc 2 * B^(l+1) = B^(l+1) + B * B^l := by ring
         _ ≤ B^(l+1) + (l+1)*A*B^l := Nat.add_le_add_left hprod _
         _ ≤ _ := hh
  refine ⟨m*blocks, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le hp).2
    change m*blocks*A ≤ 4*(t+1)*Q+A-1
    calc m*blocks*A = (m*A)*(2*(t+1)) := by dsimp [blocks]; ring
         _ ≤ (2*Q)*(2*(t+1)) := Nat.mul_le_mul_right _ hma
         _ = 4*(t+1)*Q := by ring
         _ ≤ _ := by omega
  · change Q*B^(m*blocks) < Q^(m*blocks)
    have hpow : Q < 2^blocks := by
      change 3^t < 2^(2*(t+1))
      rw [pow_mul]
      have h := Nat.pow_le_pow_left (by decide : 3 ≤ 4) t
      change 3^t < 4^(t+1)
      rw [pow_succ]; have := Nat.pow_pos (by decide : 0 < 4) (n := t); omega
    by_cases hz : B^(m*blocks) = 0
    · simpa [hz] using pow_pos hq (m*blocks)
    calc Q*B^(m*blocks) < 2^blocks*B^(m*blocks) := Nat.mul_lt_mul_of_pos_right hpow (Nat.pos_of_ne_zero hz)
      _ = (2*B^m)^blocks := by rw [mul_pow, pow_mul B m blocks]
      _ ≤ (Q^m)^blocks := Nat.pow_le_pow_left hblock _
      _ = _ := (pow_mul ..).symm

theorem covering_masks (t : Nat) : ∃ masks : Finset (Fin t → Fin 3),
    masks.card ≤ (4*(t+1)*3^t+2^t-1)/2^t ∧
    ∀ a : Fin t → Fin 3, ∃ m ∈ masks, ∀ i, m i ≠ a i := by
  classical
  obtain ⟨M,hM,hgap⟩ := cover_lengths t
  let word := Fin t → Fin 3
  let ok (a : word) := Fintype.piFinset (fun i => univ.erase (a i))
  let bad (a : word) := univ \ ok a
  let missing (a : word) := Fintype.piFinset (fun _ : Fin M => bad a)
  have card_ok (a : word) : (ok a).card = 2^t := by simp [ok,Fintype.card_piFinset]
  have card_bad (a : word) : (bad a).card = 3^t-2^t := by
    rw [Finset.card_sdiff_of_subset (subset_univ _)]; simp [word,card_ok]
  have card_missing (a : word) : (missing a).card = (3^t-2^t)^M := by simp [missing,Fintype.card_piFinset,card_bad]
  have hcover : (univ.biUnion missing).card < (univ : Finset (Fin M → word)).card := by
    apply lt_of_le_of_lt Finset.card_biUnion_le
    simpa [card_missing,word] using hgap
  obtain ⟨s,hs⟩ : ∃ s : Fin M → word, s ∉ univ.biUnion missing := by
    by_contra! h
    have : univ ⊆ univ.biUnion missing := fun s _ => h s
    exact (not_le_of_gt hcover) (card_le_card this)
  refine ⟨univ.image s, (card_image_le.trans (by simpa using hM)), ?_⟩
  intro a
  have hnot : s ∉ missing a := fun hm => hs (mem_biUnion.mpr ⟨a,mem_univ _,hm⟩)
  have find : ∃ j, s j ∈ ok a := by
    by_contra! no
    apply hnot
    exact Fintype.mem_piFinset.mpr (fun i => mem_sdiff.mpr ⟨mem_univ _,no i⟩)
  obtain ⟨j,hj⟩ := find
  exact ⟨s j, mem_image_of_mem _ (mem_univ _), fun i => (mem_erase.mp (Fintype.mem_piFinset.mp hj i)).1⟩

def stepR {I J : Type*} (R : I → I → J → J → Prop) (m : I) : I → I → J → J → Prop :=
  fun i j a b => R i j a b ∧ ∃ z, R i m a z ∧ R m j z b ∧ R m m z z

private noncomputable def liveStates {I J : Type*} [Fintype J] (R : I → I → J → J → Prop) (i : I) : Finset J := by
  classical exact Finset.univ.filter (fun a => R i i a a)

private lemma in_liveStates {I J : Type*} [Fintype J] (R : I → I → J → J → Prop) (i : I) (a : J) :
    a ∈ liveStates R i ↔ R i i a a := by classical simp [liveStates]

private lemma commonTwo {I J : Type*} (A : Finset J) (sz : A.card ≤ 2) (P : I → Prop) (o : I) (ho : P o)
    (F : I → J → Prop) (pairs : ∀ i, P i → ∀ j, P j → ∃ z ∈ A, F i z ∧ F j z) :
    ∃ z ∈ A, ∀ i, P i → F i z := by
  classical
  obtain ⟨a,ha,_⟩ := pairs o ho o ho
  by_cases wa : ∀ i, P i → F i a
  · exact ⟨a,ha,wa⟩
  push Not at wa
  obtain ⟨i,pi,ia⟩ := wa
  obtain ⟨b,hb,ib,_⟩ := pairs i pi i pi
  by_cases wb : ∀ j, P j → F j b
  · exact ⟨b,hb,wb⟩
  push Not at wb
  obtain ⟨j,pj,jb⟩ := wb
  obtain ⟨c,hc,ic,jc⟩ := pairs i pi j pj
  have big : 2 < A.card := Finset.two_lt_card_iff.mpr ⟨a,b,c,ha,hb,hc,fun e => ia (e ▸ ib),
    fun e => ia (e ▸ ic),fun e => jb (e ▸ jc)⟩
  omega

private def partialSat {I J : Type*} (R : I → I → J → J → Prop) (o : I) (v : J) (ms : List I) :=
  ∃ s : I → J, s o = v ∧ ∀ i, (i = o ∨ i ∈ ms) → ∀ j, (j = o ∨ j ∈ ms) → R i j (s i) (s j)

private lemma restoreSite {I J : Type*} [DecidableEq I] [Fintype J] (R : I → I → J → J → Prop)
    (sym : ∀ i j a b, R i j a b → R j i b a) (o m : I) (v : J) (ms : List I)
    (hm : m ≠ o) (fresh : m ∉ ms) (sz : (liveStates R m).card ≤ 2) :
    partialSat (stepR R m) o v ms ↔ partialSat R o v (m::ms) := by
  classical
  let P := fun i => i = o ∨ i ∈ ms
  have apart (i) (h : P i) : i ≠ m := by rintro rfl; exact h.elim hm fresh
  constructor
  · rintro ⟨s,sv,works⟩
    have pairs (i) (pi : P i) (j) (pj : P j) : ∃ z ∈ liveStates R m, R i m (s i) z ∧ R j m (s j) z := by
      obtain ⟨_,z,li,rj,lz⟩ := works i pi j pj
      exact ⟨z,(in_liveStates _ _ _).mpr lz,li,sym _ _ _ _ rj⟩
    obtain ⟨z,live,all⟩ := commonTwo _ sz P o (Or.inl rfl) (fun i z => R i m (s i) z) pairs
    let t := Function.update s m z
    have tm : t m = z := Function.update_self ..
    have told (i) (hi : P i) : t i = s i := Function.update_of_ne (apart i hi) ..
    refine ⟨t,(told o (Or.inl rfl)).trans sv,?_⟩
    intro i hi j hj
    have splitP (i) (h : i=o ∨ i ∈ m::ms) : i=m ∨ P i := by simpa [P,List.mem_cons,or_comm,or_left_comm,or_assoc] using h
    rcases splitP i hi with rfl|pi <;> rcases splitP j hj with rfl|pj
    · rw [tm]; exact (in_liveStates _ _ _).mp live
    · rw [tm,told j pj]; exact sym _ _ _ _ (all j pj)
    · rw [tm,told i pi]; exact all i pi
    · rw [told i pi,told j pj]; exact (works i pi j pj).1
  · rintro ⟨s,sv,h⟩
    have incl (i) (hi : P i) : i = o ∨ i ∈ m::ms := hi.imp_right (List.mem_cons_of_mem _)
    have here : m = o ∨ m ∈ m::ms := Or.inr List.mem_cons_self
    exact ⟨s,sv,fun i pi j pj => ⟨h i (incl _ pi) j (incl _ pj),s m,h i (incl _ pi) m here,
      h m here j (incl _ pj),h m here m here⟩⟩

private lemma eliminatePartial {I J : Type*} [DecidableEq I] [Fintype J] (o : I) (v : J) (ms : List I)
    (nd : ms.Nodup) (no : o ∉ ms) (R : I → I → J → J → Prop)
    (sym : ∀ i j a b, R i j a b → R j i b a)
    (ends : ∀ i j a b, R i j a b → R i i a a ∧ R j j b b)
    (size : ∀ i, (liveStates R i).card ≤ 2) : (ms.foldl stepR R) o o v v ↔ partialSat R o v ms := by
  classical
  induction ms generalizing R with
  | nil =>
    constructor
    · intro h; exact ⟨fun _ => v,rfl,by simpa using h⟩
    · rintro ⟨s,sv,h⟩; simpa [sv] using h o (Or.inl rfl) o (Or.inl rfl)
  | cons m ms ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have om : o ≠ m := fun he => no (List.mem_cons.mpr (Or.inl he))
    have no' : o ∉ ms := fun h => no (List.mem_cons_of_mem _ h)
    have sy i j a b (h : stepR R m i j a b) : stepR R m j i b a := by
      obtain ⟨p,z,iz,zj,zz⟩ := h; exact ⟨sym _ _ _ _ p,z,sym _ _ _ _ zj,sym _ _ _ _ iz,zz⟩
    have en i j a b (h : stepR R m i j a b) : stepR R m i i a a ∧ stepR R m j j b b := by
      obtain ⟨p,z,iz,zj,zz⟩ := h; obtain ⟨pi,pj⟩ := ends _ _ _ _ p
      exact ⟨⟨pi,z,iz,sym _ _ _ _ iz,zz⟩,⟨pj,z,sym _ _ _ _ zj,zj,zz⟩⟩
    have bound (i) : (liveStates (stepR R m) i).card ≤ 2 := by
      apply le_trans (Finset.card_le_card ?_) (size i)
      intro a ha; exact (in_liveStates _ _ _).mpr (((in_liveStates _ _ _).mp ha).1)
    exact (ih nd' no' (stepR R m) sy en bound).trans (restoreSite R sym o m v ms om.symm fresh (size m))

private theorem binary_eliminate {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (R : I → I → J → J → Prop) (o : I) (v : J) (ms : List I) (nd : ms.Nodup)
    (all : ∀ i, i ∈ ms ↔ i ≠ o) (sym : ∀ i j a b, R i j a b → R j i b a)
    (ends : ∀ i j a b, R i j a b → R i i a a ∧ R j j b b)
    (size : ∀ i, (by classical exact (Finset.univ.filter (fun a => R i i a a)).card : Nat) ≤ 2) :
    (ms.foldl stepR R) o o v v ↔ ∃ s : I → J, s o = v ∧ ∀ i j, R i j (s i) (s j) := by
  have E := eliminatePartial o v ms nd (fun h => (all o).mp h rfl) R sym ends size
  refine E.trans ⟨?_,?_⟩
  · rintro ⟨s,sv,h⟩
    have every (i : I) : i = o ∨ i ∈ ms := (eq_or_ne i o).imp_right (all i).mpr
    exact ⟨s,sv,fun i j => h i (every i) j (every j)⟩
  · rintro ⟨s,sv,h⟩; exact ⟨s,sv,fun i _ j _ => h i j⟩

theorem site_extension {n : Nat} {I : Type} [Fintype I] {G : SimpleGraph (Fin n)}
    (conn : G.Connected) (side : Fin n → Bool) (bip : ∀ x y, G.Adj x y → side x ≠ side y)
    (site : I → Fin n) (lev : I → Int) (left : ∀ i, side (site i) = false) :
    (∃ H : Fin n → Int, (∀ i, H (site i) = 6*lev i) ∧ (∀ x y, G.Adj x y → |H x-H y|=1)) ↔
      ∀ i j, 6*lev j-6*lev i ≤ (G.dist (site i) (site j) : Int) := by
  classical
  constructor
  · rintro ⟨H,hH,edge⟩ i j
    simpa only [hH] using HeightExtension.dist_limit conn H edge (site i) (site j)
  · intro lim
    let pin := fun v => ∃ i, site i = v
    let L := fun v => if h : pin v then 6*lev (Classical.choose h) else 0
    have eqv (i j : I) (e : site i = site j) : 6*lev i = 6*lev j := by
      have a := lim i j
      have b := lim j i
      simp only [e,SimpleGraph.dist_self,Nat.cast_zero] at a b
      omega
    have spec (i : I) : L (site i) = 6*lev i := by
      have hi : pin (site i) := ⟨i,rfl⟩
      simpa only [L,dite_eq_left hi] using eqv (Classical.choose hi) i (Classical.choose_spec hi)
    obtain ⟨H,hH,edge⟩ := HeightExtension.extend conn side bip pin L
      (by rintro v ⟨i,rfl⟩; rw [spec,left]; simp [HeightExtension.bitInt]; omega)
      (by rintro v w ⟨i,rfl⟩ ⟨j,rfl⟩; simpa only [spec] using lim i j)
    exact ⟨H,fun i => (hH _ ⟨i,rfl⟩).trans (spec i),edge⟩

abbrev PA (t b : Nat) := Fin t ⊕ Fin b
abbrev Slots (D : Nat) := Fin (D+1)
abbrev Menu (K : Nat) := Fin (2*K+1)
abbrev Asked (q K : Nat) := Option (Fin q × Menu K)

def site {n t b : Nat} (root : Fin n) (tip : PA t b → Fin n) : Option (PA t b) → Fin n := Option.elim' root tip

def level {t b D} (lev : PA t b → Slots D → Int) (p : Option (PA t b)) (j : Slots D) : Int :=
  p.elim 0 (fun p => lev p j)

def canonical {D : Nat} (lev : Slots D → Int) (j : Slots D) := ∀ l, lev l = lev j → j ≤ l

theorem pick_canonical {D : Nat} (lev : Slots D → Int) (j : Slots D) :
    ∃ l, canonical lev l ∧ lev l = lev j := by
  classical
  let s := Finset.univ.filter (fun l => lev l = lev j)
  have hj : j ∈ s := by simp [s]
  let i := s.min' ⟨j,hj⟩
  have hi := s.min'_mem ⟨j,hj⟩
  have he : lev i = lev j := (Finset.mem_filter.mp hi).2
  exact ⟨i,fun l hl => s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.trans he⟩),he⟩

def within {t b D : Nat} (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3) : PA t b → Slots D → Prop
  | .inl i, j => ∃ c, c ≠ mask i ∧ j = mode i c
  | .inr _, _ => True

def unary {t b D : Nat} (A : PA t b → Slots D → Bool) (lev : PA t b → Slots D → Int)
    (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3) : Option (PA t b) → Slots D → Prop
  | none, j => j = 0
  | some i, j => canonical (lev i) j ∧ ∃ l, within mode mask i l ∧ lev i j = lev i l ∧ A i l = true

def permit {q K} (req : Asked q K) (e : Fin q) (w : Menu K) : Prop :=
  ∀ a ∈ req, a.1 = e → a.2 = w

def oriented {t b D q K} (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int)
    (M : Fin q → Menu K → Bool) (req : Asked q K) (i j : Option (PA t b)) (a b' : Slots D) :=
  ∀ e, i = some (u e) → j = some (v e) → ∃ w : Menu K,
    permit req e w ∧ 6*level lev j b'-6*level lev i a = 6*((w.val : Int)-K) ∧ M e w = true

def compat {n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (M : Fin q → Menu K → Bool)
    (req : Asked q K) (i j : Option (PA t b)) (a z : Slots D) :=
  (6*level lev j z - 6*level lev i a ≤ (G.dist (site root tip i) (site root tip j) : Int)) ∧
    oriented u v lev M req i j a z

def pair {n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (A : PA t b → Slots D → Bool)
    (M : Fin q → Menu K → Bool) (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (req : Asked q K) (i j : Option (PA t b)) (a z : Slots D) :=
  unary A lev mode mask i a ∧ unary A lev mode mask j z ∧
    compat G root tip u v lev M req i i a a ∧ compat G root tip u v lev M req j j z z ∧
    compat G root tip u v lev M req i j a z ∧ compat G root tip u v lev M req j i z a

theorem unary_card {t b D} (A : PA t b → Slots D → Bool) (lev : PA t b → Slots D → Int)
    (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (hb : ∀ i : Fin b, ((Finset.univ.filter (fun j => A (.inr i) j = true)).image (lev (.inr i))).card ≤ 2)
    (i : Option (PA t b)) : (Finset.univ.filter (unary A lev mode mask i)).card ≤ 2 := by
  classical
  cases i with
  | none =>
    have eq : Finset.univ.filter (unary A lev mode mask none) = {0} := by ext z; simp [unary]
    rw [eq]; simp
  | some i =>
    let s := Finset.univ.filter (unary A lev mode mask (some i))
    have inj : Set.InjOn (lev i) (s : Set (Slots D)) := by
      intro x hx y hy he
      exact le_antisymm ((Finset.mem_filter.mp hx).2.1 y he.symm) ((Finset.mem_filter.mp hy).2.1 x he)
    change s.card ≤ 2
    rw [← Finset.card_image_of_injOn inj]
    cases i with
    | inl p =>
      let f := fun c => lev (.inl p) (mode p c)
      have sub : s.image (lev (.inl p)) ⊆ (Finset.univ.erase (mask p)).image f := by
        intro z hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨_,l,⟨c,hc,rfl⟩,he,_⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_image.mpr ⟨c,Finset.mem_erase.mpr ⟨hc,Finset.mem_univ _⟩,he.symm⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))
    | inr p =>
      apply le_trans (Finset.card_le_card (t := (Finset.univ.filter (fun j => A (.inr p) j = true)).image (lev (.inr p))) ?_) (hb p)
      intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,l,_,he,hA⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩,he.symm⟩

def col3 (z : Int) : Fin 3 :=
  ⟨(z % 3).toNat, by have h := Int.emod_lt_of_pos z (by decide : (0:Int)<3); omega⟩

theorem colval (z : Int) : ((col3 z).val : Int) = z % 3 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
def unrestricted {t b D : Nat} (mode : Fin t → Fin 3 → Slots D) : PA t b → Slots D → Prop
  | .inl i, j => ∃ c, j = mode i c
  | .inr _, _ => True

def witness {n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (A : PA t b → Slots D → Bool)
    (M : Fin q → Menu K → Bool) (allow : PA t b → Slots D → Prop) (req : Asked q K) :=
  ∃ (H : Fin n → Int) (a : PA t b → Slots D), H root = 0 ∧
    (∀ x y, G.Adj x y → |H x-H y|=1) ∧
    (∀ i, allow i (a i) ∧ A i (a i) = true ∧ H (tip i) = 6*lev i (a i)) ∧
    ∀ e, ∃ w : Menu K, permit req e w ∧ H (tip (v e))-H (tip (u e)) = 6*((w.val : Int)-K) ∧ M e w = true

theorem pair_witness {n t b q D K} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (A : PA t b → Slots D → Bool)
    (M : Fin q → Menu K → Bool) (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (req : Asked q K) (conn : G.Connected) (hroot : side root = false)
    (bip : ∀ x y, G.Adj x y → side x ≠ side y) (left : ∀ i, side (tip i) = false) :
    (∃ s : Option (PA t b) → Slots D, s none = 0 ∧ ∀ i j, pair G root tip u v lev A M mode mask req i j (s i) (s j)) ↔
      witness G root tip u v lev A M (within mode mask) req := by
  classical
  have sided (i : Option (PA t b)) : side (site root tip i) = false := by
    cases i with | none => exact hroot | some p => exact left p
  constructor
  · rintro ⟨s,hz,hR⟩
    obtain ⟨H,hsite,edge⟩ := (site_extension conn side bip (site root tip) (fun i => level lev i (s i)) sided).2
      (fun i j => (hR i j).2.2.2.2.1.1)
    have hl (i : PA t b) := (hR (some i) (some i)).1.2
    choose a hwithin he ha using hl
    refine ⟨H,a, ?_,edge,?_,?_⟩
    · simpa [site,level] using hsite none
    · intro i
      refine ⟨hwithin i,ha i,?_⟩
      simpa only [site,level,Option.elim'_some,Option.elim_some,he] using hsite (some i)
    · intro e
      obtain ⟨w,hw,hd,hm⟩ := (hR (some (u e)) (some (v e))).2.2.2.2.1.2 e rfl rfl
      exact ⟨w,hw,by simpa only [← hsite,site,Option.elim'_some] using hd,hm⟩
  · rintro ⟨H,a,hr,edge,hv,wall⟩
    choose c hc he using fun i => pick_canonical (lev i) (a i)
    let s : Option (PA t b) → Slots D := Option.elim' 0 c
    have un (i) : unary A lev mode mask i (s i) := by
      cases i with
      | none => rfl
      | some p => exact ⟨hc p,a p,(hv p).1,he p,(hv p).2.1⟩
    have hs (i) : H (site root tip i) = 6*level lev i (s i) := by
      cases i with
      | none => simpa [site,level] using hr
      | some p => simpa [site,level,s,he] using (hv p).2.2
    have ok (i j) : compat G root tip u v lev M req i j (s i) (s j) := by
      refine ⟨?_,?_⟩
      · rw [← hs,← hs]; exact HeightExtension.dist_limit conn H edge _ _
      · rintro e rfl rfl
        obtain ⟨w,hw,hd,hm⟩ := wall e
        exact ⟨w,hw,by simpa only [← hs,site,Option.elim'_some] using hd,hm⟩
    exact ⟨s,rfl,fun i j => ⟨un i,un j,ok i i,ok j j,ok i j,ok j i⟩⟩

theorem masked_witness {n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (A : PA t b → Slots D → Bool)
    (M : Fin q → Menu K → Bool) (mode : Fin t → Fin 3 → Slots D) (masks : Finset (Fin t → Fin 3))
    (cover : ∀ a : Fin t → Fin 3, ∃ m ∈ masks, ∀ i, m i ≠ a i) (req : Asked q K) :
    (∃ m : masks, witness G root tip u v lev A M (within mode m.val) req) ↔
      witness G root tip u v lev A M (unrestricted mode) req := by
  constructor
  · rintro ⟨m,H,a,hr,edge,hs,hw⟩
    refine ⟨H,a,hr,edge,fun i => ⟨?_,(hs i).2⟩,hw⟩
    cases i with
    | inl i => obtain ⟨c,_,hc⟩ := (hs (.inl i)).1; exact ⟨c,hc⟩
    | inr i => trivial
  · rintro ⟨H,a,hr,edge,hs,hw⟩
    choose c hc using fun i => (hs (.inl i)).1
    obtain ⟨m,hm,ha⟩ := cover c
    refine ⟨⟨m,hm⟩,H,a,hr,edge,fun i => ⟨?_,(hs i).2⟩,hw⟩
    cases i with
    | inl i => exact ⟨c i,(ha i).symm,hc i⟩
    | inr i => trivial

abbrev InputNum (t b q D K : Nat) := (t+b)*(D+1)+q*(2*K+1)+2

private def addrA {t b q D K : Nat} (i : Fin t ⊕ Fin b) (j : Fin (D+1)) : Fin (InputNum t b q D K) :=
  Fin.castAdd 2 (Fin.castAdd (q*(2*K+1)) (finProdFinEquiv (finSumFinEquiv i,j)))

private def addrM {t b q D K : Nat} (e : Fin q) (k : Fin (2*K+1)) : Fin (InputNum t b q D K) :=
  Fin.castAdd 2 (Fin.natAdd ((t+b)*(D+1)) (finProdFinEquiv (e,k)))

private def packGrid {a n : Nat} (F : Fin a → Fin n → Bool) (p : Fin (a*n)) : Bool :=
  F (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

private def pack {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+1) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) : Fin (InputNum t b q D K) → Bool :=
  Fin.append (Fin.append (packGrid (fun i => A (finSumFinEquiv.symm i))) (packGrid M))
    (fun i : Fin 2 => decide (i.val = 1))

private theorem pack_A {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+1) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) (i : Fin t ⊕ Fin b) (j : Fin (D+1)) :
    pack A M (addrA i j) = A i j := by simp [pack,addrA,packGrid]

private theorem pack_M {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+1) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) (e : Fin q) (k : Fin (2*K+1)) :
    pack A M (addrM e k) = M e k := by simp [pack,addrM,packGrid]

private lemma packGrid_list {a n : Nat} (F : Fin a → Fin n → Bool) :
    List.ofFn (packGrid F) = (List.ofFn fun i => List.ofFn (F i)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have addr : packGrid F (finProdFinEquiv (i,j)) = F i j := by simp [packGrid]
  convert addr using 2
  exact Fin.ext (by simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm])

private theorem pack_list {t b q D K : Nat} (A : (Fin t ⊕ Fin b) → Fin (D+1) → Bool)
    (M : Fin q → Fin (2*K+1) → Bool) :
    List.ofFn (pack A M) = (List.ofFn (fun i : Fin t => List.ofFn (A (.inl i)))).flatten ++
      (List.ofFn (fun i : Fin b => List.ofFn (A (.inr i)))).flatten ++
      (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true] := by
  have slots : (fun i : Fin (t+b) => List.ofFn (A (finSumFinEquiv.symm i))) =
      Fin.append (fun i : Fin t => List.ofFn (A (.inl i))) (fun i : Fin b => List.ofFn (A (.inr i))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have ends : List.ofFn (fun i : Fin 2 => decide (i.val = 1)) = [false,true] := by decide
  simp only [pack,List.ofFn_fin_append,packGrid_list,slots,ends,List.flatten_append,List.append_assoc]

theorem masked_literal {N : Nat} (p : Prop) (i : Fin N) : (Bank.empty N).Build 1 (fun x => p ∧ x i = true) := by
  classical
  by_cases hp : p
  · exact (Bank.literalP i).weaken (by omega) (fun _ => by simp [hp])
  · exact (Bank.staticP _ False).weaken le_rfl (fun _ => by simp [hp])

theorem pair_bank {N n t b q D K : Nat} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (addrA : PA t b → Slots D → Fin N)
    (addrM : Fin q → Menu K → Fin N) (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (req : Asked q K) (i j : Option (PA t b)) (a z : Slots D) :
    (Bank.empty N).Build ((32*(n+t+b+q+D+K+2))^3) (fun x =>
      pair G root tip u v lev (fun p j => x (addrA p j)) (fun e w => x (addrM e w)) mode mask req i j a z) := by
  classical
  let V := 32*(n+t+b+q+D+K+2)
  have big : 32 ≤ V := by dsimp [V]; omega
  have Dle : 2*(D+1)+3 ≤ V := by dsimp [V]; omega
  have qle : q+1 ≤ V := by dsimp [V]; omega
  have Kle : 2*(2*K+1)+3 ≤ V := by dsimp [V]; omega
  have one : 1 ≤ V^2 := by nlinarith only [big]
  have U (i : Option (PA t b)) (j : Slots D) : (Bank.empty N).Build (V^2)
      (fun x => unary (fun p j => x (addrA p j)) lev mode mask i j) := by
    cases i with
    | none => exact (Bank.staticP _ (j=0)).weaken one (fun _ => Iff.rfl)
    | some p =>
      have any := Bank.someP (fun l : Slots D => masked_literal (within mode mask p l ∧ lev p j = lev p l) (addrA p l))
      exact (Bank.bothP (Bank.staticP _ (canonical (lev p) j)) any).weaken
        (by simp [Slots]; nlinarith only [big,Dle]) (fun x => by simp [unary,and_assoc])
  have O (i j : Option (PA t b)) (a z : Slots D) : (Bank.empty N).Build (V^2)
      (fun x => oriented u v lev (fun e w => x (addrM e w)) req i j a z) := by
    let cost := 2*(2*K+1)+1
    have ew (e : Fin q) : (Bank.empty N).Build cost (fun x => i = some (u e) → j = some (v e) →
        ∃ w, permit req e w ∧ 6*level lev j z-6*level lev i a=6*((w.val:Int)-K) ∧ x (addrM e w) = true) := by
      by_cases h : i = some (u e) ∧ j = some (v e)
      · have g := Bank.someP (fun w : Menu K => masked_literal (permit req e w ∧
          6*level lev j z - 6*level lev i a = 6*((w.val : Int)-K)) (addrM e w))
        exact g.weaken (by simp [cost,Menu]; omega) (fun x => by simp [h.1,h.2,and_assoc])
      · exact (Bank.staticP _ True).weaken (by dsimp [cost]; omega) (fun x => by tauto)
    have bound : q*cost+(q+1) ≤ (q+1)*V := by dsimp [cost]; nlinarith only [Nat.mul_le_mul_left q Kle,Kle,qle]
    exact (Bank.everyP ew).weaken (by simpa [sq] using bound.trans (Nat.mul_le_mul_right V qle)) (fun _ => Iff.rfl)
  have C (i j : Option (PA t b)) (a z : Slots D) : (Bank.empty N).Build (V^2)
      (fun x => compat G root tip u v lev (fun e w => x (addrM e w)) req i j a z) := by
    by_cases h : 6*level lev j z - 6*level lev i a ≤ (G.dist (site root tip i) (site root tip j) : Int)
    · exact (O i j a z).weaken le_rfl (fun _ => by simp [compat,h])
    · exact (Bank.staticP _ False).weaken one (fun _ => by simp [compat,h])
  exact (Bank.bothP (U i a) (Bank.bothP (U j z) (Bank.bothP (C i i a a) (Bank.bothP (C j j z z) (Bank.bothP (C i j a z) (C j i z a)))))).weaken
    (by change _ ≤ V^3; nlinarith only [Nat.mul_le_mul_right (V^2) big,one]) (fun _ => Iff.rfl)

def resultP {N n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (addrA : PA t b → Slots D → Fin N)
    (addrM : Fin q → Menu K → Fin N) (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (ms : List (Option (PA t b))) (req : Asked q K) : PredFn N :=
  let R : RelFn N (Option (PA t b)) (Slots D) := fun i j a z x =>
    pair G root tip u v lev (fun p j => x (addrA p j)) (fun e w => x (addrM e w)) mode mask req i j a z
  (ms.foldl nextRel R) none none 0 0

theorem scalar_budget (V : Nat) (hV : 32 ≤ V) : V^4*V^3 + V*(V^4*V) ≤ V^8 := by
  calc _ = V^7 + V^6 := by ring
       _ ≤ V^7 + V^7 := Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by omega)) _
       _ = 2*V^7 := by ring
       _ ≤ V*V^7 := Nat.mul_le_mul_right _ (by omega)
       _ = _ := by ring

theorem result_bank {N n t b q D K} (G : SimpleGraph (Fin n)) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (addrA : PA t b → Slots D → Fin N)
    (addrM : Fin q → Menu K → Fin N) (mode : Fin t → Fin 3 → Slots D) (mask : Fin t → Fin 3)
    (ms : List (Option (PA t b))) (len : ms.length ≤ t+b+1) (req : Asked q K) :
    (Bank.empty N).Build ((32*(n+t+b+q+D+K+2))^8) (resultP G root tip u v lev addrA addrM mode mask ms req) := by
  classical
  let V := 32*(n+t+b+q+D+K+2)
  let I := Option (PA t b)
  let J := Slots D
  let R : RelFn N I J := fun i j a z x => pair G root tip u v lev (fun p j => x (addrA p j))
    (fun e w => x (addrM e w)) mode mask req i j a z
  have init (p : I×I×J×J) : (Bank.empty N).Build (V^3) (R p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    pair_bank G root tip u v lev addrA addrM mode mask req _ _ _ _
  intro B hB
  have build := (Bank.collectP init B hB).bind (fun C _ hC => sweep ms C R (fun i j a b => hC (i,j,a,b)))
  have cI : Fintype.card I ≤ V := by simp [I,PA,V]; omega
  have cJ : Fintype.card J ≤ V := by simp [J,Slots,V]; omega
  have cm : ms.length ≤ V := by dsimp [V]; omega
  have cCost : 4*Fintype.card J+2 ≤ V := by simp [J,Slots,V]; omega
  have big : 32 ≤ V := by dsimp [V]; omega
  have cards : Fintype.card (I×I×J×J) ≤ V^4 := by
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc] using Nat.mul_le_mul cI (Nat.mul_le_mul cI (Nat.mul_le_mul cJ cJ))
  apply build.weaken _ (fun _ h => h none none 0 0)
  change Fintype.card (I×I×J×J)*V^3 + ms.length*(Fintype.card (I×I×J×J)*(4*Fintype.card J+2)) ≤ V^8
  have a := Nat.mul_le_mul_right (V^3) cards
  have b := Nat.mul_le_mul cm (Nat.mul_le_mul cards cCost)
  exact (Nat.add_le_add a b).trans (scalar_budget V big)

theorem folded_eval {N} {I J : Type} (R : RelFn N I J) (ms : List I) (x : Fin N → Bool) :
    (fun i j a b => (ms.foldl nextRel R) i j a b x) = ms.foldl stepR (fun i j a b => R i j a b x) := by
  induction ms generalizing R with
  | nil => rfl
  | cons m ms ih => exact ih (nextRel R m)

theorem scalar_mask_cost (m s V : Nat) (hm : 0 < m) (hs : m ≤ s) (hV : 32 ≤ V) :
    m*V^8+(m+1) ≤ s*V^9 := by
  calc _ ≤ m*(V^8+2) := by nlinarith only [hm]
       _ ≤ s*(V^8+2) := Nat.mul_le_mul_right _ hs
       _ ≤ _ := Nat.mul_le_mul_left _ (by
         nlinarith only [Nat.mul_le_mul_right (V^8) hV, Nat.pow_pos (by omega : 0<V) (n:=8)])

theorem scalar_output_count (q K V : Nat) (hq : q+1 ≤ V) (hK : 2*K+2 ≤ V) :
    q*(2*K+1)+1 ≤ V^2 := by
  calc _ ≤ (q+1)*(2*K+2) := by nlinarith
       _ ≤ V*V := Nat.mul_le_mul hq hK
       _ = _ := by ring

theorem scalar_output_product (budget V : Nat) : V^2*(budget*V^9) = budget*V^11 := by ring

theorem output_bank {N n t b q D K} (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n) (tip : PA t b → Fin n)
    (u v : Fin q → PA t b) (lev : PA t b → Slots D → Int) (addrA : PA t b → Slots D → Fin N)
    (addrM : Fin q → Menu K → Fin N) (mode : Fin t → Fin 3 → Slots D)
    (conn : G.Connected) (hr : side root = false) (bip : ∀ x y, G.Adj x y → side x ≠ side y)
    (left : ∀ p, side (tip p) = false) :
    ∃ (C : Circuit) (out : Asked q K → Nat), Monotone2 C ∧ ReadsBack N C ∧
      C.size ≤ ((4*(t+1)*3^t+2^t-1)/2^t)*(32*(n+t+b+q+D+K+2))^12 ∧ C.output = out none ∧
      (∀ req, out req < N+C.size) ∧ ∀ (x : Fin N → Bool),
      (∀ i : Fin b, ((Finset.univ.filter (fun j => x (addrA (.inr i) j) = true)).image (lev (.inr i))).card ≤ 2) →
      ∀ req, (C.wires (List.ofFn x)).getD (out req) false = true ↔
        witness G root tip u v lev (fun p j => x (addrA p j)) (fun e w => x (addrM e w)) (unrestricted mode) req := by
  classical
  let V := 32*(n+t+b+q+D+K+2)
  let budget := (4*(t+1)*3^t+2^t-1)/2^t
  obtain ⟨masks,small,cover⟩ := covering_masks t
  have hmpos : 0 < masks.card := by obtain ⟨m,hm,_⟩ := cover (fun _ => 0); exact card_pos.mpr ⟨m,hm⟩
  let Csites := (univ : Finset (Option (PA t b))).erase none
  let ms := Csites.toList
  have len : ms.length ≤ t+b+1 := by simp [ms,Csites,PA]
  have hV : 32 ≤ V := by dsimp [V]; omega
  let output := fun req (x : Fin N → Bool) => ∃ m : masks, resultP G root tip u v lev addrA addrM mode m.val ms req x
  have make (req : Asked q K) : (Bank.empty N).Build (budget*V^9) (output req) := by
    apply (Bank.someP (fun m : masks => result_bank G root tip u v lev addrA addrM mode m.val ms len req)).weaken _ (fun _ => Iff.rfl)
    change Fintype.card masks * V^8 + (Fintype.card masks+1) ≤ _
    rw [Fintype.card_coe]
    have hs : masks.card ≤ budget := small
    exact scalar_mask_cost _ _ V hmpos hs hV
  obtain ⟨B,_,hcost,hW⟩ := Bank.collectP make (Bank.empty N) (fun h => h)
  choose f hf fspec using hW
  choose dep hd using hf
  choose out hout hdep hval using hd
  let C : Circuit := ⟨B.gates,out none⟩
  have num : Fintype.card (Asked q K) ≤ V^2 := by
    simpa [Asked,Menu] using scalar_output_count q K V (by dsimp [V]; omega) (by dsimp [V]; omega)
  have hlong : V^11 ≤ V^12 := Nat.pow_le_pow_right (by omega) (by omega)
  have bound : C.size ≤ budget*V^12 := by
    change B.gates.length ≤ _
    simp only [Bank.empty,List.length_nil,zero_add] at hcost
    calc B.gates.length ≤ Fintype.card (Asked q K) * (budget*V^9) := hcost
         _ ≤ V^2*(budget*V^9) := Nat.mul_le_mul_right _ num
         _ = budget*V^11 := scalar_output_product budget V
         _ ≤ budget*V^12 := Nat.mul_le_mul_left _ hlong
  refine ⟨C,out,B.mono,B.back,bound,rfl,hout,?_⟩
  intro x hb req
  change (B.val (out req) x = true) ↔ _
  rw [hval,fspec]
  apply Iff.trans _ (masked_witness G root tip u v lev _ _ mode masks cover req)
  apply exists_congr
  intro m
  let rin : RelFn N (Option (PA t b)) (Slots D) := fun i j a z x =>
    pair G root tip u v lev (fun p j => x (addrA p j)) (fun e w => x (addrM e w)) mode m.val req i j a z
  let R := fun i j a z => rin i j a z x
  change (fun i j a z => (ms.foldl nextRel rin) i j a z x) none none 0 0 ↔ _
  rw [folded_eval]
  have hmem (i) : i ∈ ms ↔ i ≠ none := by simp [ms,Csites]
  have hs i j a z (h : R i j a z) : R j i z a := ⟨h.2.1,h.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩
  have he i j a z (h : R i j a z) : R i i a a ∧ R j j z z :=
    ⟨⟨h.1,h.1,h.2.2.1,h.2.2.1,h.2.2.1,h.2.2.1⟩,
     ⟨h.2.1,h.2.1,h.2.2.2.1,h.2.2.2.1,h.2.2.2.1,h.2.2.2.1⟩⟩
  have hsz i : (univ.filter (fun a => R i i a a)).card ≤ 2 := by
    apply le_trans (Finset.card_le_card (t := univ.filter (unary (fun p j => x (addrA p j)) lev mode m.val i)) ?_)
      (unary_card _ _ _ _ hb i)
    intro a ha; exact mem_filter.mpr ⟨mem_univ _, (show R i i a a from (mem_filter.mp ha).2).1⟩
  exact (binary_eliminate R none 0 ms Csites.nodup_toList hmem hs he hsz).trans
    (pair_witness G side root tip u v lev _ _ mode m.val req conn hr bip left)

end PEqualNP.Outside.L_lib_2828

theorem PEqualNP.Outside.L_lib_2828 : ∀ n t b q D K : Nat, let T := Fin t
  let B := Fin b
  let P := T ⊕ B
  let J := Fin (D+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n) (tip : P → Fin n)
      (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (t+b)*(D+1)+q*(2*K+1)+2
    ∀ modes : T → Fin 3 → J,
      let R := (4*(t+1)*3^t+2^t-1)/2^t
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin q → W → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
        C.size ≤ R*(32*(n+t+b+q+D+K+2))^12 ∧ C.output < inputs+C.size ∧
        (∀ e k, out e k < inputs+C.size) ∧
        ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
          let bits := (List.ofFn (fun i : T => List.ofFn (A (.inl i)))).flatten ++
            (List.ofFn (fun i : B => List.ofFn (A (.inr i)))).flatten ++
            (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
          let physical := fun (S : Finset T) (a : T → J) =>
            let live := fun i : P => Sum.elim (fun j => j ∈ S) (fun _ => True) i
            ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
              H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
              (∀ x y, G.Adj x y → |H x-H y|=1) ∧
              (∀ i ∈ S, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6*lev (.inl i) (a i)) ∧
              (∀ i : B, ∃ j, A (.inr i) j = true ∧ H (tip (.inr i)) = 6*lev (.inr i) j) ∧
              ∀ e, live (u e) → live (v e) →
                mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
                ∃ k : W, M e k = true ∧ H (tip (v e))-H (tip (u e))=6*((k.val : Int)-K)
          (∀ i : B, ((Finset.univ.filter (fun j => A (.inr i) j = true)).image (lev (.inr i))).card ≤ 2) →
          let solutions := fun a : T → J => (∀ i, ∃ c, a i = modes i c) ∧ physical Finset.univ a
          ((C.wires bits).getD C.output false = true ↔ ∃ a, solutions a) ∧
          ∀ e k, ((C.wires bits).getD (out e k) false = true ↔
            M e k = true ∧ ∃ (H : Fin n → Int) (a : T → J) (z : B → J),
              (∀ i, ∃ c, a i = modes i c) ∧ H root = 0 ∧
              (∀ x y, G.Adj x y → |H x-H y|=1) ∧
              (∀ i, A (.inl i) (a i) = true ∧ H (tip (.inl i)) = 6*lev (.inl i) (a i)) ∧
              (∀ i, A (.inr i) (z i) = true ∧ H (tip (.inr i)) = 6*lev (.inr i) (z i)) ∧
              (∀ f, ∃ w : W, M f w = true ∧ H (tip (v f))-H (tip (u f))=6*((w.val : Int)-K)) ∧
              H (tip (v e))-H (tip (u e))=6*((k.val : Int)-K)) := by
  classical
  intro n t b q D K T B P J W G side root tip u v lev conn hr bip left inputs modes R
  let addrA := @PEqualNP.Outside.L_lib_2828.addrA t b q D K
  let addrM := @PEqualNP.Outside.L_lib_2828.addrM t b q D K
  obtain ⟨C,out,hmono,hback,hsize,hout,houtbd,hspec⟩ := PEqualNP.Outside.L_lib_2828.output_bank
    G side root tip u v lev addrA addrM modes conn hr bip left
  refine ⟨C,fun e k => out (some (e,k)), hmono,hback,hsize,by rw [hout]; exact houtbd none,fun e k => houtbd _,?_⟩
  intro A M bits physical hb solutions
  let x := PEqualNP.Outside.L_lib_2828.pack A M
  have hA (i : P) (j : J) : x (addrA i j) = A i j := PEqualNP.Outside.L_lib_2828.pack_A A M i j
  have hM (e : Fin q) (w : W) : x (addrM e w) = M e w := PEqualNP.Outside.L_lib_2828.pack_M A M e w
  have listEq : List.ofFn x = bits := PEqualNP.Outside.L_lib_2828.pack_list A M
  have hu (req : PEqualNP.Outside.L_lib_2828.Asked q K) : (C.wires bits).getD (out req) false=true ↔
      PEqualNP.Outside.L_lib_2828.witness G root tip u v lev A M (PEqualNP.Outside.L_lib_2828.unrestricted modes) req := by
    have h := hspec x (by simpa only [hA] using hb) req
    simpa only [listEq,hA,hM] using h
  constructor
  · rw [hout,hu]
    constructor
    · rintro ⟨H,s,hroot,edge,hp,walls⟩
      refine ⟨fun i => s (.inl i),fun i => (hp (.inl i)).1,H,fun y => PEqualNP.Outside.L_lib_2828.col3 (H y),fun _ => 1,hroot,
        fun y => (PEqualNP.Outside.L_lib_2828.colval (H y)).symm,edge,?_,?_,?_⟩
      · intro i _; exact (hp (.inl i)).2
      · intro i; exact ⟨s (.inr i),(hp (.inr i)).2⟩
      · intro e _ _
        have zero (i : P) : PEqualNP.Outside.L_lib_2828.col3 (H (tip i)) = 0 := by
          apply Fin.ext
          have modzero : H (tip i) % 3 = 0 := by rw [(hp i).2.2]; omega
          change (PEqualNP.Outside.L_lib_2828.col3 (H (tip i))).val = 0
          exact_mod_cast (PEqualNP.Outside.L_lib_2828.colval (H (tip i))).trans modzero
        obtain ⟨w,_,hd,hw⟩ := walls e
        exact ⟨by simp [zero],by simp [zero],w,hw,hd⟩
    · rintro ⟨a,hm,H,f,mid,hroot,col,edge,hl,hh,hw⟩
      choose z hz using hh
      refine ⟨H,Sum.elim a z,hroot,edge,?_,?_⟩
      · rintro (i|i)
        · exact ⟨hm i,hl i (Finset.mem_univ i)⟩
        · exact ⟨trivial,hz i⟩
      · intro e
        have live (i : P) : Sum.elim (fun j => j ∈ (Finset.univ : Finset T)) (fun _ => True) i := by cases i <;> simp
        obtain ⟨_,_,w,hM,hd⟩ := hw e (live _) (live _)
        exact ⟨w,by simp [PEqualNP.Outside.L_lib_2828.permit],hd,hM⟩
  · intro e k
    rw [hu]
    constructor
    · rintro ⟨H,s,hroot,edge,hp,walls⟩
      obtain ⟨w,hperm,hd,hM⟩ := walls e
      have eq : k=w := hperm (e,k) (by simp) rfl
      subst w
      refine ⟨hM,H,fun i => s (.inl i),fun j => s (.inr j),fun i => (hp (.inl i)).1,hroot,edge,
        fun i => (hp _).2,fun j => (hp _).2,?_,hd⟩
      intro f
      obtain ⟨w,_,hw,hM⟩ := walls f
      exact ⟨w,hM,hw⟩
    · rintro ⟨hk,H,a,z,hm,hroot,edge,hl,hh,hw,hd⟩
      refine ⟨H,Sum.elim a z,hroot,edge,?_,?_⟩
      · rintro (i|i)
        · exact ⟨hm i,hl i⟩
        · exact ⟨trivial,hh i⟩
      · intro g
        by_cases he : g=e
        · subst g; exact ⟨k,by simp [PEqualNP.Outside.L_lib_2828.permit],hd,hk⟩
        · obtain ⟨w,hM,hd⟩ := hw g
          exact ⟨w,by simp [PEqualNP.Outside.L_lib_2828.permit,Ne.symm he],hd,hM⟩


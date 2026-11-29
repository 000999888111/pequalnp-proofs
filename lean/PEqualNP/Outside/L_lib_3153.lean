import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PEqualNP.Defs

-- The dual Floyd-Warshall construction and gate bank follow neoallen, L-lib-2647, PR #66483.
namespace PEqualNP.Outside.L_lib_3153

namespace Floyd

variable {V : Type*}

def Inside (r : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  ∃ xs : List V, (x :: (xs ++ [y])).IsChain r ∧ ∀ a ∈ xs, a ∈ S

private theorem first_mem {k : V} {xs : List V} (h : k ∈ xs) :
    ∃ a b, xs = a ++ k :: b ∧ k ∉ a := by
  classical
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases e : k = y
    · subst y
      exact ⟨[],ys,rfl,by simp⟩
    · obtain ⟨a,b,eq,none⟩ := ih ((List.mem_cons.mp h).resolve_left e)
      exact ⟨y::a,b,by simp [eq],by simp [e,none]⟩

private theorem last_mem {k : V} {xs : List V} (h : k ∈ xs) :
    ∃ a b, xs = a ++ k :: b ∧ k ∉ b := by
  obtain ⟨a,b,e,none⟩ := first_mem (List.mem_reverse.mpr h)
  refine ⟨b.reverse,a.reverse,?_ ,by simpa using none⟩
  simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e

private theorem join_path {r : V → V → Prop} (x k y : V) (a b : List V)
    (left : (x :: (a ++ [k])).IsChain r) (right : (k :: (b ++ [y])).IsChain r) :
    (x :: ((a ++ k :: b) ++ [y])).IsChain r := by
  induction a generalizing x with
  | nil =>
    rw [List.nil_append,List.cons_append]
    exact right.cons_cons (by simpa using left)
  | cons t a ih =>
    have h := List.isChain_cons_cons.mp left
    exact (ih t h.2).cons_cons h.1

private theorem join_inside {r : V → V → Prop} {S : Finset V} {x k y : V}
    (hk : k ∈ S) (l : Inside r S x k) (r' : Inside r S k y) :
    Inside r S x y := by
  obtain ⟨a,la,allowedA⟩ := l
  obtain ⟨b,rb,allowedB⟩ := r'
  refine ⟨a ++ k::b,join_path x k y a b la rb,?_⟩
  intro v hv
  rcases List.mem_append.mp hv with ha | h
  · exact allowedA v ha
  · rcases List.mem_cons.mp h with eq | hb
    · exact eq.symm ▸ hk
    · exact allowedB v hb

theorem empty {r : V → V → Prop} {x y : V} :
    Inside r ∅ x y ↔ r x y := by
  constructor
  · rintro ⟨xs,chain,none⟩
    cases xs with
    | nil => simpa using chain
    | cons a xs =>
      exact False.elim (by simpa using none a (by simp))
  · intro edge
    refine ⟨[],by simpa using edge,by simp⟩

theorem add [DecidableEq V] {r : V → V → Prop} {S : Finset V} {x y k : V} :
    Inside r (insert k S) x y ↔ Inside r S x y ∨
      (Inside r S x k ∧ Inside r S k y) := by
  constructor
  · rintro ⟨xs,path,allowed⟩
    by_cases occurs : k ∈ xs
    · obtain ⟨a,b,splitL,noneL⟩ := first_mem occurs
      obtain ⟨c,d,splitR,noneR⟩ := last_mem occurs
      have left : (x :: (a ++ [k])) <+: (x :: (xs ++ [y])) := by
        refine ⟨b ++ [y],?_⟩
        simp [splitL,List.append_assoc]
      have right : (k :: (d ++ [y])) <:+ (x :: (xs ++ [y])) := by
        refine ⟨x::c,?_⟩
        simp [splitR,List.append_assoc]
      have leftChain : (x :: (a ++ [k])).IsChain r := by
        obtain ⟨tail,eq⟩ := left
        rw [←eq] at path
        exact path.left_of_append
      refine Or.inr ⟨⟨a,leftChain,?_⟩,⟨d,path.suffix right,?_⟩⟩
      · intro v vmem
        have hx : v ∈ xs := by rw [splitL]; exact List.mem_append_left _ vmem
        exact (Finset.mem_insert.mp (allowed v hx)).resolve_left (fun eq => noneL (eq ▸ vmem))
      · intro v vmem
        have hx : v ∈ xs := by
          rw [splitR]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ vmem)
        exact (Finset.mem_insert.mp (allowed v hx)).resolve_left (fun eq => noneR (eq ▸ vmem))
    · refine Or.inl ⟨xs,path,?_⟩
      intro v hv
      exact (Finset.mem_insert.mp (allowed v hv)).resolve_left (fun eq => occurs (eq ▸ hv))
  · have widen {a b : V} (w : Inside r S a b) : Inside r (insert k S) a b := by
      obtain ⟨xs,h,allowed⟩ := w
      exact ⟨xs,h,fun v hv => Finset.mem_insert_of_mem (allowed v hv)⟩
    rintro (old | ⟨left,right⟩)
    · exact widen old
    · exact join_inside (Finset.mem_insert_self _ _) (widen left) (widen right)

private theorem closure_of_chain {r : V → V → Prop} {x y : V} {xs : List V}
    (chain : (x :: (xs ++ [y])).IsChain r) : Relation.ReflTransGen r x y := by
  induction xs generalizing x with
  | nil => exact .single (by simpa using chain)
  | cons t ts ih =>
    have ht := List.isChain_cons_cons.mp chain
    exact (Relation.ReflTransGen.single ht.1).trans (ih ht.2)

theorem all [Fintype V] {r : V → V → Prop} (ref : ∀ x, r x x) (x y : V) :
    Inside r Finset.univ x y ↔ Relation.ReflTransGen r x y := by
  constructor
  · rintro ⟨_,p,_⟩
    exact closure_of_chain p
  · intro h
    induction h with
    | refl => exact ⟨[],by simp [ref],by simp⟩
    | @tail v w _ edge ih =>
      exact join_inside (Finset.mem_univ v) ih ⟨[],by simpa using edge,by simp⟩

abbrev Wires (V : Type*) (n : ℕ) := V → V → (Fin n → Bool) → Bool

def pivot {n : ℕ} (k : V) (f : Wires V n) : Wires V n :=
  fun a b x => f a b x && (f a k x || f k b x)

def run {n : ℕ} (start : Wires V n) : List V → Wires V n
  | [] => start
  | k::xs => pivot k (run start xs)

theorem run_correct [DecidableEq V] {n : ℕ} (start : Wires V n) (x : Fin n → Bool)
    (r : V → V → Prop) (base : ∀ a b, start a b x = true ↔ ¬ r a b) (pivots : List V) :
    ∀ a b, run start pivots a b x = true ↔ ¬ Inside r pivots.toFinset a b := by
  classical
  induction pivots with
  | nil => intro a b; simpa only [run,List.toFinset_nil,empty] using base a b
  | cons k xs ih =>
    intro a b
    simp only [run,pivot,Bool.and_eq_true,Bool.or_eq_true,List.toFinset_cons,add,ih]
    tauto

end Floyd

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153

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

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153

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

theorem pureBit {B : Bank n} (hfalse : B.Wire (fun _ => false))
    (htrue : B.Wire (fun _ => true)) (b : Bool) :
    B.Wire (fun _ => b) := by
  cases b
  · exact hfalse
  · exact htrue

theorem buildRun {V : Type} [Fintype V] (B : Bank n) (start : Floyd.Wires V n)
    (pivots : List V) (avail : ∀ a b, B.Wire (start a b)) :
    B.Grow (pivots.length * (Fintype.card (V × V) * 2))
      (fun D => ∀ a b, D.Wire (Floyd.run start pivots a b)) := by
  induction pivots with
  | nil => simpa [Floyd.run] using Grow.pure B avail
  | cons k xs ih =>
    have build := ih.bind (b := Fintype.card (V × V)*2) (by
      intro D _ ready
      have one := D.collect 2 (fun (p : V×V) E =>
        E.Wire (Floyd.pivot k (Floyd.run start xs) p.1 p.2))
        (fun e _ h => h.extend e) (by
          intro E e p
          have first := orWire ((ready p.1 k).extend e) ((ready k p.2).extend e)
          exact first.bind (fun _ ex h => andWire ((ready p.1 p.2).extend (fun h => ex (e h))) h))
      exact one.weaken le_rfl (fun _ h a b => h (a,b)))
    simpa only [List.length_cons,Nat.succ_mul,Floyd.run] using build

theorem pathReflexive {V : Type*} (r : V → V → Prop) (a b : V) :
    Relation.ReflTransGen (fun a b => a = b ∨ r a b) a b ↔ Relation.ReflTransGen r a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      obtain rfl | r' := e
      · exact ih
      · exact ih.tail r'
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (Or.inr e)

end Bank

end PEqualNP.Outside.L_lib_3153
namespace PEqualNP.Outside.L_lib_3153
namespace Bank
variable {n : Nat}
-- The disjunction fold follows mikedavidson80, L-lib-2828, PR #66746, and its predecessor neoallen, L-lib-2725, PR #66583.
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

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
abbrev Q := ZMod 3
abbrev V (n : Nat) := Fin n
abbrev E (m : Nat) := Fin m
abbrev Word (n : Nat) := V n → Q
def port (j : Bool) : Q := if j then 1 else 0

def joined {n m} (u v : E m → V n) (l h : E m → Bool) (x : E m → Bool) :=
  Relation.EqvGen (fun a b : V n×Bool=>∃ e : E m,x e=false ∧ a=(u e,l e) ∧ b=(v e,h e))
noncomputable def portCount {n m} (u v : E m → V n) (l h : E m → Bool) : Nat := by
  classical
  exact (univ.image (fun i : V n×Bool=>univ.filter (joined u v l h (fun _=>false) i))).card
noncomputable def vertexCount {n m} (u v : E m → V n) : Nat := by
  classical
  exact (univ.image (fun i : V n=>univ.filter (fun j=>
    Relation.EqvGen (fun a b : V n=>∃e : E m,a=u e ∧ b=v e) i j))).card
def gain {n m} (u v : E m → V n) (l h : E m → Bool) (a : Word n) (e : E m) : Q :=
  port (l e)*a (u e)-port (h e)*a (v e)
def same {n m} (u v : E m → V n) (l h : E m → Bool) (a b : Word n) :=
  ∃ z : Word n, ∀ e,gain u v l h a e-gain u v l h b e=z (v e)-z (u e)
noncomputable def rawClass {n m} (u v : E m → V n) (l h : E m → Bool) (a : Word n) : Finset (Word n) :=
  @Finset.filter _ (same u v l h a) (fun b=>Classical.propDecidable _) univ
noncomputable def cls {n m} (u v : E m → V n) (l h : E m → Bool) (a : Word n) : Finset (Word n) :=
  @Finset.filter _ (fun b=>same u v l h a b ∨ same u v l h a (-b)) (fun b=>Classical.propDecidable _) univ

def regular {n} (s : Word n) := ∀ i,s i≠0
def consistent {n m} (u v : E m → V n) (l h : E m → Bool) (s : Word n) (x : E m → Bool) :=
  ∃ z : Word n,∀ e,x e=false → gain u v l h s e=z (v e)-z (u e)
def feasible {n m} (u v : E m → V n) (l h : E m → Bool) (x : E m → Bool) :=
  ∃ f : V n → Equiv.Perm Q,∀ e,x e=false → ∀ j : Q,j≠port (h e) → f (u e) (port (l e))≠f (v e) j

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Relation
abbrev Node (n : Nat) := V n × Q

def oriented {n m} (u v : E m → V n) (g : E m → Q) (e : E m) (a b : Node n) :=
  a.1=u e ∧ b.1=v e ∧ b.2=a.2+g e
def incident {n m} (u v : E m → V n) (g : E m → Q) (e : E m) (a b : Node n) :=
  oriented u v g e a b ∨ oriented u v g e b a
def arc {n m} (u v : E m → V n) (g : E m → Q) (x : E m → Bool) (a b : Node n) :=
  ∃e,x e=false ∧ incident u v g e a b
def disconnectedFibers {n m} (u v : E m → V n) (g : E m → Q) (x : E m → Bool) :=
  ∀ i : V n,∀ w : Q,w≠0 → ¬ReflTransGen (arc u v g x) (i,0) (i,w)

private theorem reversePath {A : Type} {R : A → A → Prop} (sym : ∀ a b,R a b → R b a)
    {a b} (p : ReflTransGen R a b) : ReflTransGen R b a := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact (ReflTransGen.single (sym _ _ e)).trans ih

theorem lift_consistency {n m} (u v : E m → V n) (g : E m → Q) (x : E m → Bool) :
    (∃ z : Word n,∀ e,x e=false → g e=z (v e)-z (u e)) ↔ disconnectedFibers u v g x := by
  classical
  let A := arc u v g x
  let base (a b : V n) := ∃ e : E m,x e=false ∧ (a=u e ∧ b=v e ∨ b=u e ∧ a=v e)
  have symA (a b) : A a b → A b a := by rintro ⟨e,active,o⟩;exact ⟨e,active,o.symm⟩
  have symB (a b) : base a b → base b a := by rintro ⟨e,active,o⟩;exact ⟨e,active,o.symm⟩
  constructor
  · rintro ⟨z,hz⟩ i w ne connected
    let level (a : Node n) := a.2-z a.1
    have equal {a b : Node n} (e : E m) (active : x e=false) (o : oriented u v g e a b) : level a=level b := by
      obtain ⟨ha,hb,r⟩ := o
      dsimp [level];rw [ha,hb,r,hz _ active];ring
    have valid {a b} (p : ReflTransGen A a b) : level a=level b := by
      induction p with
      | refl => rfl
      | tail _ e ih =>
        obtain ⟨e,active,edge|edge⟩ := e
        · exact ih.trans (equal _ active edge)
        · exact ih.trans (equal _ active edge).symm
    have eq := valid connected
    change (0:Q)-z i=w-z i at eq
    exact ne ((sub_left_inj.mp eq).symm)
  · intro apart
    let rel : Setoid (V n) := ⟨ReflTransGen base,⟨fun _=>.refl,fun e=>reversePath symB e,fun h k=>h.trans k⟩⟩
    let root (i : V n) := Quotient.out (@Quotient.mk _ rel i)
    have rootPath (i : V n) : ReflTransGen base (root i) i := @Quotient.exact _ rel _ _ (Quotient.out_eq _)
    have lift {i j : V n} (p : ReflTransGen base i j) : ∃ c : Q,ReflTransGen A (i,0) (j,c) := by
      induction p with
      | refl => exact ⟨0,.refl⟩
      | @tail a b _ e ih =>
        obtain ⟨c,hc⟩ := ih
        obtain ⟨e,active,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
        · exact ⟨c+g e,hc.tail ⟨e,active,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
        · exact ⟨c-g e,hc.tail ⟨e,active,Or.inr ⟨rfl,rfl,by simp⟩⟩⟩
    choose z hz using fun i=>lift (rootPath i)
    let shift (c : Q) (a : Node n) : Node n := (a.1,a.2+c)
    have translate (c : Q) {a b : Node n} (p : ReflTransGen A a b) :
        ReflTransGen A (shift c a) (shift c b) := by
      have moved {a b : Node n} (e : E m) (o : oriented u v g e a b) : oriented u v g e (shift c a) (shift c b) :=
        ⟨o.1,o.2.1,by dsimp [shift]; rw [o.2.2];ring⟩
      induction p with
      | refl => exact .refl
      | tail _ e ih =>
        obtain ⟨e,b,edge|edge⟩ := e
        · exact ih.tail ⟨e,b,Or.inl (moved _ edge)⟩
        · exact ih.tail ⟨e,b,Or.inr (moved _ edge)⟩
    refine ⟨z,fun e active=>?_⟩
    have eqroot : root (u e)=root (v e) := congrArg Quotient.out (@Quotient.sound _ rel _ _
      (ReflTransGen.single (show base (u e) (v e) from ⟨e,active,Or.inl ⟨rfl,rfl⟩⟩)))
    have step : A (u e,z (u e)) (v e,z (u e)+g e) := ⟨e,active,Or.inl ⟨rfl,rfl,rfl⟩⟩
    have walk := (hz (u e)).tail step
    rw [eqroot] at walk
    have diff := translate (-z (v e)) ((reversePath symA (hz (v e))).trans walk)
    let w := z (u e)+g e-z (v e)
    have prog : ReflTransGen A (v e,0) (v e,w) := by simpa [shift,w,sub_eq_add_neg] using diff
    have good : w=0 := by by_contra bad;exact apart (v e) w bad prog
    dsimp [w] at good
    linear_combination good

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n m : Nat} (u v : E m→V n) (g : E m→Q)

noncomputable def edgeBits (a b : Node n) : BitFn m := by
  classical
  exact if a=b then fun _=>false else Bank.all (fun e : {e : E m // incident u v g e a b}=>fun x=>x e.val)

theorem edge_spec (a b : Node n) (x : E m→Bool) :
    edgeBits u v g a b x=true ↔ ¬(a=b ∨ arc u v g x a b) := by
  classical
  by_cases eq : a=b
  · simp [edgeBits,eq]
  · simp only [edgeBits,eq,ite_false,Bank.all_true,false_or]
    constructor
    · rintro all ⟨e,active,edge⟩
      have := all ⟨e,edge⟩
      simp [active] at this
    · intro no e
      cases b : x e.val
      · exact False.elim (no ⟨e.val,b,e.property⟩)
      · rfl

noncomputable def runBits (a b : Node n) : BitFn m :=
  Floyd.run (edgeBits u v g) (univ : Finset (Node n)).toList a b

theorem run_spec (a b : Node n) (x : E m→Bool) :
    runBits u v g a b x=true ↔ ¬Relation.ReflTransGen (arc u v g x) a b := by
  classical
  let step := fun a b=>a=b ∨ arc u v g x a b
  have z := Floyd.run_correct (edgeBits u v g) x step (fun a b=>edge_spec u v g a b x)
    (univ : Finset (Node n)).toList a b
  simpa only [Finset.toList_toFinset,Floyd.all (show ∀ a,step a a from fun _=>Or.inl rfl),
    step, Bank.pathReflexive,runBits] using z

abbrev Query (n : Nat) := V n × {c : Q // c≠0}
noncomputable def consistentBits : BitFn m :=
  Bank.all (fun j : Query n=>runBits u v g (j.1,0) (j.1,j.2.val))

theorem consistent_spec (x : E m→Bool) :
    consistentBits u v g x=true ↔ ∃ z : Word n,∀ e,x e=false → g e=z (v e)-z (u e) := by
  rw [lift_consistency,consistentBits,Bank.all_true]
  simp only [run_spec]
  constructor
  · intro h i w ne;exact h (i,⟨w,ne⟩)
  · intro h j;exact h _ _ j.2.property

private theorem emit_edge (B : Bank m) (base : (Bank.empty m).Ext B) (a b : Node n) :
    B.Grow (m+1) (fun C=>C.Wire (edgeBits u v g a b)) := by
  classical
  by_cases eq : a=b
  · exact (B.constant false).weaken (by omega) (fun C w=>by simpa [edgeBits,eq] using w)
  · let I := {e : E m // incident u v g e a b}
    have bound : Fintype.card I≤m := by
      simpa [E] using Fintype.card_le_of_injective (fun e : I=>e.val) Subtype.val_injective
    have lit (i : I) := Bank.literal base i.val
    exact (B.andAll _ lit).weaken (by omega) (fun C w=>by simpa [edgeBits,eq] using w)

theorem emit_consistency (B : Bank m) (base : (Bank.empty m).Ext B) :
    B.Grow (100*(n+m+1)^3) (fun C=>C.Wire (consistentBits u v g)) := by
  classical
  obtain ⟨C,bc,cost1,ready⟩ := B.collect (m+1) (fun (t : Node n×Node n) C=>C.Wire (edgeBits u v g t.1 t.2))
    (fun ext _ h=>h.extend ext) (fun D bd t=>emit_edge u v g D (fun hh=>bd (base hh)) t.1 t.2)
  obtain ⟨D,cd,cost2,run⟩ := C.buildRun (edgeBits u v g) (univ : Finset (Node n)).toList (fun a b=>ready (a,b))
  obtain ⟨F,df,cost3,all⟩ := D.andAll (fun j : Query n=>runBits u v g (j.1,0) (j.1,j.2.val)) (fun j=>run _ _)
  refine ⟨F,fun h=>df (cd (bc h)),?_,all⟩
  have qsize : Fintype.card {c : Q // c≠0}=2 := by decide
  simp only [Node,Query,V,Fintype.card_prod,Fintype.card_fin,Q,ZMod.card,Finset.length_toList,card_univ] at cost1 cost2 cost3
  change Fintype.card {c : ZMod 3 // c≠0}=2 at qsize
  rw [qsize] at cost3
  calc
    _ ≤ B.gates.length+(n*3*(n*3)*(m+1)+n*3*(n*3*(n*3)*2)+(n*2+1)) := by omega
    _ ≤ _ := by gcongr;ring_nf;omega

theorem circuit_for {R : Type} [Fintype R] (label : R→Word n) (l h : E m→Bool) (budget : Nat)
    (br : Fintype.card R≤budget) (positive : 0<budget) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack m C ∧ C.size≤128*(n+m+1)^3*budget ∧
      ∀ x : E m→Bool,C.eval (List.ofFn x)=true ↔ ∃ i : R,consistent u v l h (label i) x := by
  classical
  let B := Bank.empty m
  let bits (i : R) := consistentBits u v (gain u v l h (label i))
  obtain ⟨D,_,cost,avail⟩ := B.collect (100*(n+m+1)^3) (fun i D=>D.Wire (bits i))
    (fun ex _ w=>w.extend ex) (fun D bd i=>emit_consistency u v _ D bd)
  obtain ⟨F,_,finish,wire⟩ := D.orAll bits avail
  obtain ⟨_,i,_,_,ev⟩ := wire
  refine ⟨⟨F.gates,i⟩,F.mono,F.back,?_,?_⟩
  · change F.gates.length≤_
    have old : B.gates.length=0 := rfl
    have p : 1≤(n+m+1)^3 := Nat.one_le_pow _ _ (by omega)
    have b1 := Nat.mul_le_mul_right (100*(n+m+1)^3) br
    have b2 := Nat.mul_le_mul_right budget p
    nlinarith only [cost,finish,old,b1,b2,br,positive]
  · intro x
    change F.val i x=true ↔ _
    rw [ev,Bank.any_true]
    exact exists_congr (fun j=>consistent_spec u v _ x)

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
variable {n m : Nat} (u v : E m→V n) (l h : E m→Bool)

theorem gain_neg (s : Word n) (e) : gain u v l h (-s) e= -gain u v l h s e := by simp [gain];ring
theorem gain_zero (e) : gain u v l h (0 : Word n) e=0 := by simp [gain]
theorem same_refl (s : Word n) : same u v l h s s := ⟨0,fun _=>by simp⟩
theorem same_symm {a b} (eq : same u v l h a b) : same u v l h b a := by
  obtain ⟨z,hz⟩ := eq
  refine ⟨-z,fun e=>?_⟩
  simp only [Pi.neg_apply]
  have w := hz e
  linear_combination -w
theorem same_trans {a b c} (ab : same u v l h a b) (bc : same u v l h b c) : same u v l h a c := by
  obtain ⟨z,hz⟩ := ab
  obtain ⟨w,hw⟩ := bc
  exact ⟨z+w,fun e=>by simp only [Pi.add_apply];linear_combination hz e+hw e⟩
theorem same_negative {a b} (ab : same u v l h a b) : same u v l h (-a) (-b) := by
  obtain ⟨z,hz⟩ := ab
  exact ⟨-z,fun e=>by simp only [gain_neg,Pi.neg_apply];linear_combination -(hz e)⟩

private theorem twice (a : Q) : a+a= -a := by decide +revert
private theorem sq_one (a : Q) (h : a≠0) : a*a=1 := by decide +revert
theorem same_self_negative {a} (hneg : same u v l h a (-a)) : same u v l h a 0 := by
  obtain ⟨z,hz⟩ := hneg
  refine ⟨-z,fun e=>?_⟩
  have eq := hz e
  rw [gain_neg,sub_neg_eq_add,twice] at eq
  simp only [gain_zero,sub_zero,Pi.neg_apply]
  linear_combination -eq

theorem consistent_same {a b} {x} (ab : same u v l h a b) (ha : consistent u v l h a x) : consistent u v l h b x := by
  obtain ⟨z,hz⟩ := ab
  obtain ⟨w,hw⟩ := ha
  exact ⟨w-z,fun e he=>by simp only [Pi.sub_apply];linear_combination hw e he-hz e⟩
theorem consistent_neg {s x} (yes : consistent u v l h s x) : consistent u v l h (-s) x := by
  obtain ⟨z,hz⟩ := yes
  exact ⟨-z,fun e he=>by simp only [gain_neg,Pi.neg_apply];linear_combination -(hz e he)⟩
theorem consistent_zero (x) : consistent u v l h 0 x := ⟨0,fun e _=>by simp [gain_zero]⟩

theorem model (x : E m→Bool) : feasible u v l h x ↔ ∃ s : Word n,regular s ∧ consistent u v l h s x := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let z : Word n := fun i=>f i 0
    let s : Word n := fun i=>f i 1-f i 0
    have reg (i) : s i≠0 := sub_ne_zero.mpr ((f i).injective.ne (by decide : (1:Q)≠0))
    have affine (i) (b : Bool) : f i (port b)=z i+port b*s i := by cases b <;> simp [port,z,s]
    refine ⟨s,reg,z,fun e he=>?_⟩
    obtain ⟨j,hj⟩ := (f (v e)).surjective (f (u e) (port (l e)))
    have eport : j=port (h e) := by by_contra n;exact hf e he j n hj.symm
    rw [eport,affine,affine] at hj
    unfold gain
    linear_combination -hj
  · rintro ⟨s,hs,z,hz⟩
    let f (i : V n) : Equiv.Perm Q :=
      ⟨fun a=>z i+a*s i,fun b=>(b-z i)*s i,
        fun a=>by simp [mul_assoc,sq_one _ (hs i)],fun b=>by simp [mul_assoc,sq_one _ (hs i)]⟩
    refine ⟨f,fun e he j ne eq=>?_⟩
    have link : f (u e) (port (l e))=f (v e) (port (h e)) := by
      change z _+port _*s _=z _+port _*s _
      have valid := hz e he
      unfold gain at valid
      linear_combination valid
    exact ne ((f (v e)).injective (eq.symm.trans link))

end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
variable {n m : Nat} (u v : E m→V n) (l h : E m→Bool)

theorem in_raw (a b : Word n) : b∈rawClass u v l h a ↔ same u v l h a b := by classical simp [rawClass]
theorem in_cls (a b : Word n) : b∈cls u v l h a ↔ same u v l h a b ∨ same u v l h a (-b) := by classical simp [cls]
theorem raw_eq (a b : Word n) : rawClass u v l h a=rawClass u v l h b ↔ same u v l h a b := by
  constructor
  · intro eq
    apply (in_raw ..).mp
    rw [eq]
    exact (in_raw ..).mpr (same_refl ..)
  · intro eq
    ext c
    rw [in_raw,in_raw]
    exact ⟨same_trans _ _ _ _ (same_symm _ _ _ _ eq),same_trans _ _ _ _ eq⟩

noncomputable def negset (S : Finset (Word n)) : Finset (Word n) := by classical exact S.image (-·)
noncomputable def merge (S : Finset (Word n)) := S ∪ negset S

theorem neg_raw (a : Word n) : negset (rawClass u v l h a)=rawClass u v l h (-a) := by
  classical
  ext s
  rw [negset,mem_image,in_raw]
  constructor
  · rintro ⟨b,member,rfl⟩;exact same_negative _ _ _ _ ((in_raw ..).mp member)
  · intro h
    refine ⟨-s,(in_raw ..).mpr ?_,neg_neg s⟩
    simpa using same_negative _ _ _ _ h
theorem signed_raw (a : Word n) : merge (rawClass u v l h a)=cls u v l h a := by
  classical
  ext b
  rw [merge,mem_union,neg_raw,in_raw,in_raw,in_cls]
  constructor <;> rintro (x|x)
  · exact Or.inl x
  · exact Or.inr (by simpa using same_negative _ _ _ _ x)
  · exact Or.inl x
  · exact Or.inr (by simpa using same_negative _ _ _ _ x)
theorem cls_neg (a : Word n) : cls u v l h (-a)=cls u v l h a := by
  rw [←signed_raw,←signed_raw,merge,merge,neg_raw,neg_raw,neg_neg,union_comm]
theorem cls_eq (a b : Word n) : cls u v l h a=cls u v l h b ↔ same u v l h a b ∨ same u v l h a (-b) := by
  constructor
  · intro eq
    apply (in_cls ..).mp
    rw [eq]
    exact (in_cls ..).mpr (.inl (same_refl ..))
  · rintro (eq|eq)
    · exact (signed_raw ..).symm.trans ((congrArg merge ((raw_eq ..).mpr eq)).trans (signed_raw ..))
    · exact (signed_raw ..).symm.trans ((congrArg merge ((raw_eq ..).mpr eq)).trans ((signed_raw ..).trans (cls_neg ..)))

theorem sign_fibers (a : Word n) :
    ((univ.image (rawClass u v l h)).filter (fun S=>merge S=cls u v l h a))=
      {rawClass u v l h a,rawClass u v l h (-a)} := by
  classical
  ext S
  simp only [mem_filter,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨b,rfl⟩,eq⟩
    rw [signed_raw,cls_eq] at eq
    exact eq.imp (raw_eq ..).mpr (raw_eq ..).mpr
  · rintro (rfl|rfl)
    · exact ⟨⟨a,rfl⟩,signed_raw ..⟩
    · exact ⟨⟨-a,rfl⟩,(signed_raw ..).trans (cls_neg ..)⟩

theorem signed_number (r : Nat) (rawN : (univ.image (rawClass u v l h)).card=3^r) :
    (univ.image (cls u v l h)).card=(3^r+1)/2 := by
  classical
  let A := univ.image (rawClass u v l h)
  let B := univ.image (cls u v l h)
  let z := cls u v l h 0
  let count (b : Finset (Word n)) := (A.filter (fun a=>merge a=b)).card
  have bz : z∈B := mem_image_of_mem _ (mem_univ (0:Word n))
  have identity : A.card=∑ b∈B,count b := card_eq_sum_card_fiberwise (f:=merge) (by
    intro s hs;obtain ⟨a,_,rfl⟩ := mem_image.mp hs;exact mem_image.mpr ⟨a,mem_univ _,(signed_raw ..).symm⟩)
  have zero : count z=1 := by
    change ((univ.image _).filter _).card=1
    rw [sign_fibers];simp
  have two (b) (member : b∈B.erase z) : count b=2 := by
    obtain ⟨ne,mb⟩ := mem_erase.mp member
    obtain ⟨a,_,rfl⟩ := mem_image.mp mb
    have sep : rawClass u v l h a≠rawClass u v l h (-a) := by
      intro sameClass
      apply ne
      exact (cls_eq ..).mpr (.inl (same_self_negative _ _ _ _ ((raw_eq ..).mp sameClass)))
    change ((univ.image _).filter _).card=2
    rw [sign_fibers,card_pair sep]
  have sum := sum_erase_add _ count bz
  have nonzero : (∑ b∈B.erase z,count b)=(B.card-1)*2 := by
    rw [sum_congr rfl two];simp [card_erase_of_mem bz]
  change B.card=_
  change A.card=3^r at rawN
  have bp := card_pos.mpr (show B.Nonempty from ⟨z,bz⟩)
  omega
end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
variable {n m : Nat} (u v : E m → V n) (l h : E m → Bool)

noncomputable def regularTags : Finset (Finset (Word n)) := by
  classical exact (univ.filter regular).image (cls u v l h)

private theorem tag_witness {t : Finset (Word n)} (ht : t∈regularTags u v l h) :
    ∃ s,regular s ∧ cls u v l h s=t := by
  classical simpa [regularTags] using ht

private theorem sign_or (z : Q) (ne : z≠0) : z=1 ∨ -z=1 := by decide +revert

private theorem anchored_bound {k : Nat} (u v : E m → V (k+1)) :
    (regularTags u v l h).card≤2^k := by
  classical
  let J := Fin k → {q : Q // q≠0}
  let F (a : J) : Word (k+1) := Fin.cons 1 (fun i=> (a i).val)
  have cover : regularTags u v l h ⊆ univ.image (fun a : J=>cls u v l h (F a)) := by
    intro b hb
    obtain ⟨s,reg,rfl⟩ := tag_witness _ _ _ _ hb
    have get (r : Word (k+1)) (hr : regular r) (one : r 0=1) :
        cls u v l h r ∈ univ.image (fun a : J=>cls u v l h (F a)) := by
      let a : J := fun i=>⟨r i.succ,hr _⟩
      refine mem_image.mpr ⟨a,mem_univ _,congrArg _ ?_⟩
      funext i
      exact Fin.cases (by simpa [F] using one.symm) (fun i=>by simp [F,a]) i
    obtain p|p := sign_or _ (reg 0)
    · exact get s reg p
    · rw [←cls_neg u v l h s]
      exact get (-s) (fun i=>neg_ne_zero.mpr (reg i)) p
  have cardQ : Fintype.card {q : Q // q≠0}=2 := by decide
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ (univ : Finset J).card := card_image_le
    _ = _ := by simp [J,Fintype.card_fun,cardQ]

theorem representatives (r : Nat) (signedN : (univ.image (cls u v l h)).card=(3^r+1)/2)
    (low : ¬∃ s,regular s ∧ same u v l h s 0) :
    ∃ label : ↥(regularTags u v l h) → Word n,
      Fintype.card ↥(regularTags u v l h) ≤ min (2^(n-1)) ((3^r-1)/2) ∧
      ∀ x,(∃ i,consistent u v l h (label i) x) ↔ feasible u v l h x := by
  classical
  let B := regularTags u v l h
  have w (i : ↥B) := tag_witness u v l h i.property
  choose label reg tagged using w
  refine ⟨label,?_,?_⟩
  · rw [Fintype.card_coe]
    apply le_min
    · cases n with
      | zero => exact False.elim (low ⟨0,fun i=>Fin.elim0 i,same_refl ..⟩)
      | succ k => exact anchored_bound l h u v
    · let A := univ.image (cls u v l h)
      let z := cls u v l h 0
      have hz : z∈A := mem_image_of_mem _ (mem_univ _)
      have sub : B⊆A.erase z := by
        intro t ht
        obtain ⟨a,regA,rfl⟩ := tag_witness _ _ _ _ ht
        refine mem_erase.mpr ⟨?_,mem_image_of_mem _ (mem_univ _)⟩
        intro eq
        obtain eq|eq := (cls_eq ..).mp eq <;> exact low ⟨a,regA,by simpa using eq⟩
      have hb := card_le_card sub
      rw [card_erase_of_mem hz] at hb
      change A.card=(3^r+1)/2 at signedN
      change B.card≤_
      omega
  · intro x
    rw [model]
    constructor
    · rintro ⟨i,ci⟩
      exact ⟨_,reg i,ci⟩
    · rintro ⟨s,rs,cs⟩
      let i : ↥B := ⟨cls u v l h s,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rs⟩)⟩
      refine ⟨i,?_⟩
      have e : cls u v l h s=cls u v l h (label i) := (tagged i).symm
      obtain same|neg := (cls_eq ..).mp e
      · exact consistent_same _ _ _ _ same cs
      · simpa using consistent_neg _ _ _ _ (consistent_same _ _ _ _ neg cs)
end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem decider {n m : Nat} (u v : E m → V n) (l h : E m → Bool) (r : Nat)
    (signedN : (univ.image (cls u v l h)).card=(3^r+1)/2) :
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack m C ∧ C.size≤128*(n+m+1)^3*max 1 (min (2^(n-1)) ((3^r-1)/2)) ∧
      ∀ x : E m → Bool,C.eval (List.ofFn x)=true ↔ feasible u v l h x := by
  classical
  let budget := max 1 (min (2^(n-1)) ((3^r-1)/2))
  have pos : 0<budget := lt_of_lt_of_le (by decide : 0<1) (le_max_left 1 _)
  by_cases any : ∃ s,regular s ∧ same u v l h s 0
  · obtain ⟨s,reg,zero⟩ := any
    obtain ⟨C,mo,rb,size,ev⟩ := circuit_for u v (fun _ : Unit=>0) l h budget (by simpa using (show 1≤budget from pos)) pos
    refine ⟨C,mo,rb,size,fun x=>?_⟩
    rw [ev,model]
    exact ⟨fun _=>⟨s,reg,consistent_same _ _ _ _ (same_symm _ _ _ _ zero) (consistent_zero _ _ _ _ x)⟩,
      fun _=>⟨(),consistent_zero _ _ _ _ x⟩⟩
  · obtain ⟨label,bound,rep⟩ := representatives u v l h r signedN any
    obtain ⟨C,mo,rb,size,ev⟩ := circuit_for u v label l h budget (bound.trans (le_max_right ..)) pos
    exact ⟨C,mo,rb,size,fun x=>(ev x).trans (rep x)⟩
end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153.Census
open Finset
open scoped Classical

def Stable {A K : Type} (R : A→A→Prop) (f : A→K) := ∀ x y,R x y→f x=f y
theorem along {A K : Type} {R : A→A→Prop} {f : A→K} (h : Stable R f) : Stable (Relation.EqvGen R) f := by
  intro x y step
  induction step with
  | rel x y r => exact h x y r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

noncomputable def cell {A : Type} [Fintype A] (R : A→A→Prop) (x : A) : Finset A := by
  classical exact univ.filter (Relation.EqvGen R x)
private theorem cell_eq {A : Type} [Fintype A] (R : A→A→Prop) (x y : A) :
    cell R x=cell R y ↔ Relation.EqvGen R x y := by
  classical
  have hm (u v : A) : v∈cell R u ↔ Relation.EqvGen R u v := by simp [cell]
  constructor
  · intro eq
    apply (hm x y).mp
    rw [eq]
    exact (hm y y).mpr (.refl _)
  · intro r
    ext z
    rw [hm,hm]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ r) h, fun h => .trans _ _ _ r h⟩

theorem stable_card {A K : Type} [Fintype A] [Fintype K] (R : A→A→Prop) :
    Nat.card {f : A→K // Stable R f}=Fintype.card K ^ (univ.image (cell R)).card := by
  classical
  let B := univ.image (cell R)
  let idx (x : A) : B := ⟨_,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have sur (b : B) : ∃ x,idx x=b := by
    obtain ⟨x,_,eq⟩ := mem_image.mp b.property
    exact ⟨x,Subtype.ext eq⟩
  choose rep key using sur
  let e : {f : A→K // Stable R f} ≃ (B→K) := {
    toFun := fun f b => f.val (rep b)
    invFun := fun g => ⟨fun x => g (idx x),fun x y h => congrArg g (Subtype.ext ((cell_eq R x y).mpr (.rel _ _ h)))⟩
    left_inv := by
      intro f; apply Subtype.ext; funext x
      exact along f.property _ _ ((cell_eq R ..).mp (congrArg Subtype.val (key (idx x))))
    right_inv := by intro g; funext b; exact congrArg g (key b) }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card]
  rw [Fintype.card_fun,Fintype.card_coe]
end PEqualNP.Outside.L_lib_3153.Census

namespace PEqualNP.Outside.L_lib_3153
open Finset
namespace Count
open Finset Census
open scoped Classical
variable {n m : Nat} (u v : E m→V n) (l h : E m→Bool)
def pr (i j : V n × Bool) := ∃ e : E m, (fun _ : E m => false) e=false ∧ i=(u e,l e) ∧ j=(v e,h e)
def vr (i j : V n) := ∃ e : E m,i=u e ∧ j=v e
def witness (a b z : Word n) := ∀ e,gain u v l h a e-gain u v l h b e=z (v e)-z (u e)
private def enc (a b z : Word n) (i : V n × Bool) := z i.1+port i.2*(a i.1-b i.1)
private def base (f : V n × Bool→Q) (i : V n) := f (i,false)
private def slope (a : Word n) (f : V n × Bool→Q) (i : V n) := a i-(f (i,true)-f (i,false))
private theorem pack (a : Word n) (f : V n × Bool→Q) : enc a (slope a f) (base f)=f := by
  funext ⟨i,b⟩
  cases b <;> simp [enc,slope,base,port] <;> ring
private theorem unpack1 (a b z : Word n) : slope a (enc a b z)=b := by
  funext i; simp [slope,enc,port]
private theorem unpack2 (a b z : Word n) : base (enc a b z)=z := by
  funext i; simp [base,enc,port]

private theorem stable_enc (a b z : Word n) :
    Stable (pr u v l h) (enc a b z) ↔ witness u v l h a b z := by
  constructor
  · intro ok e
    have p := ok _ _ ⟨e,rfl,rfl,rfl⟩
    dsimp [enc] at p
    unfold gain
    linear_combination p
  · rintro ok _ _ ⟨e,_,rfl,rfl⟩
    have p := ok e
    unfold gain at p
    dsimp [enc]
    linear_combination p

private abbrev Wits (a : Word n) := {p : Word n × Word n // witness u v l h a p.1 p.2}
private noncomputable def packE (a : Word n) :
    Wits u v l h a ≃ {f : V n × Bool→Q // Stable (pr u v l h) f} where
  toFun := fun ⟨⟨b,z⟩,ok⟩ => ⟨_,(stable_enc u v l h a b z).mpr ok⟩
  invFun := fun f => ⟨(slope a f.val,base f.val),(stable_enc u v l h ..).mp (by rw [pack];exact f.property)⟩
  left_inv := by rintro ⟨⟨b,z⟩,ok⟩; apply Subtype.ext; exact Prod.ext (unpack1 ..) (unpack2 ..)
  right_inv := by intro f; apply Subtype.ext; exact pack .. 

private theorem raw_mem (a b : Word n) : b∈rawClass u v l h a ↔ same u v l h a b := by simp [rawClass]
private noncomputable def anchor (a : Word n) (b : rawClass u v l h a) : Word n :=
  Classical.choose ((raw_mem u v l h a b.val).mp b.property)
private theorem anchor_ok (a : Word n) (b : rawClass u v l h a) : witness u v l h a b.val (anchor u v l h a b) :=
  Classical.choose_spec ((raw_mem u v l h a b.val).mp b.property)
private noncomputable def splitE (a : Word n) :
    Wits u v l h a ≃ (rawClass u v l h a) × {f : Word n // Stable (vr u v) f} where
  toFun := fun p => by
    let b : rawClass u v l h a := ⟨p.val.1,(raw_mem u v l h ..).mpr ⟨p.val.2,p.property⟩⟩
    refine ⟨b,fun i => p.val.2 i-anchor u v l h a b i,?_⟩
    rintro _ _ ⟨e,rfl,rfl⟩
    have z := p.property e
    have w := anchor_ok u v l h a b e
    change gain u v l h a e-gain u v l h p.val.1 e=_ at w
    linear_combination z-w
  invFun := fun ⟨b,t⟩ => by
    refine ⟨(b.val,fun i => t.val i+anchor u v l h a b i),?_⟩
    intro e
    have w := anchor_ok u v l h a b e
    have f := t.property _ _ ⟨e,rfl,rfl⟩
    linear_combination w+f
  left_inv := by intro p; apply Subtype.ext; apply Prod.ext; · rfl
                 funext i; dsimp; ring
  right_inv := by
    rintro ⟨b,t⟩
    apply Prod.ext
    · exact Subtype.ext rfl
    · apply Subtype.ext
      funext i; dsimp; ring

theorem cardinal_product (a : Word n) :
    (rawClass u v l h a).card * 3^(vertexCount u v)=3^(portCount u v l h) := by
  classical
  have hc := Nat.card_congr ((splitE u v l h a).symm.trans (packE u v l h a))
  rw [Nat.card_prod,Census.stable_card (vr u v),Census.stable_card (pr u v l h),Nat.card_eq_fintype_card (α:=↥(rawClass u v l h a)),Fintype.card_coe,ZMod.card] at hc
  unfold vertexCount portCount
  unfold Census.cell vr pr at hc
  unfold joined
  convert! hc using 1 <;> congr!
end Count

theorem raw_size {n m} (u v : E m→V n) (l h : E m→Bool) (a : Word n) :
    (rawClass u v l h a).card=3^(portCount u v l h-vertexCount u v) := by
  classical
  have hp := Count.cardinal_product u v l h a
  have pos : 0<(rawClass u v l h a).card := card_pos.mpr ⟨a,by
    simp only [rawClass,mem_filter,mem_univ,true_and]
    exact ⟨0,fun e => by simp⟩⟩
  have le : vertexCount u v≤portCount u v l h := by
    by_contra! lt
    have contraPower := Nat.pow_lt_pow_right (by decide : 1<3) lt
    have d := Nat.mul_le_mul_right (3^vertexCount u v) (show 1≤(rawClass u v l h a).card from pos)
    simp only [one_mul] at d
    omega
  apply Nat.eq_of_mul_eq_mul_right (show 0<(3:Nat)^vertexCount u v by exact pow_pos (by decide) _)
  rw [hp,←pow_add,Nat.sub_add_cancel le]
end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
open scoped Classical
theorem raw_number {n m} (u v : E m→V n) (l h : E m→Bool) :
    (univ.image (rawClass u v l h)).card=3^(n+vertexCount u v-portCount u v l h) := by
  classical
  let g := rawClass u v l h
  let C := univ.image g
  have gm (a b) : b∈g a ↔ same u v l h a b := by simp [g,rawClass]
  have ge (a b) : g b=g a ↔ b∈g a := by
    constructor
    · intro eq
      rw [←eq]
      exact (gm b b).mpr (same_refl u v l h b)
    · intro ok
      have pair := (gm a b).mp ok
      ext x
      rw [gm,gm]
      exact ⟨same_trans u v l h pair,same_trans u v l h (same_symm u v l h pair)⟩
  have fiber (a) : univ.filter (fun b => g b=g a) = g a := by
    ext b
    simp [ge]
  have sumC : 3^n = ∑ A∈C,A.card := by
    calc
      3^n = (univ : Finset (Word n)).card := by simp [Word,V,Fintype.card_fun,ZMod.card]
      _ = ∑ A∈C,(univ.filter (fun b => g b=A)).card :=
        card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=C) (fun a _ => mem_image_of_mem g (mem_univ a))
      _ = _ := by
        apply sum_congr rfl
        rintro A hA
        obtain ⟨a,_,rfl⟩ := mem_image.mp hA
        rw [fiber]
  have total : C.card*3^(portCount u v l h) = 3^(n+vertexCount u v) := by
    rw [pow_add,sumC,Finset.sum_mul]
    calc
      _ = ∑ _∈C, 3 ^ portCount u v l h := by simp
      _ = _ := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨a,_,rfl⟩ := mem_image.mp hA
        exact (Count.cardinal_product u v l h a).symm
  have existsA : (g 0) ∈ C := mem_image_of_mem _ (mem_univ _)
  have pos : 1≤C.card := Finset.card_pos.mpr ⟨g 0,existsA⟩
  have le : portCount u v l h ≤ n+vertexCount u v := by
    by_contra! small
    have a := Nat.pow_lt_pow_right (by decide : 1<3) small
    have lb := Nat.mul_le_mul_right (3^(portCount u v l h)) pos
    simp only [one_mul] at lb
    omega
  change C.card=_
  apply Nat.eq_of_mul_eq_mul_right (show 0<(3:Nat)^(portCount u v l h) from pow_pos (by decide) _)
  rw [total,←pow_add,Nat.sub_add_cancel le]
end PEqualNP.Outside.L_lib_3153

namespace PEqualNP.Outside.L_lib_3153
open Finset
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open scoped Classical
theorem finish3153 (decision : ∀ {n m : Nat} (u v : E m→V n) (l h : E m→Bool) (r : Nat),
    (univ.image (cls u v l h)).card=(3^r+1)/2 →
    ∃ C : Circuit, Monotone2 C ∧ ReadsBack m C ∧ C.size≤128*(n+m+1)^3 * max 1 (min (2^(n-1)) ((3^r-1)/2)) ∧
      ∀ x : E m→Bool,C.eval (List.ofFn x)=true ↔ feasible u v l h x) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let P := V × Bool
  let U := (Finset.univ : Finset V)
  let T := (Finset.univ : Finset P)
  let port := fun (j : Bool) => if j then (1 : Q) else 0
  ∀ (u v : E → V) (l h : E → Bool),
    let joined := fun (x : E → Bool) (i j : P) =>
      Relation.EqvGen (fun a b : P => ∃ e : E, x e = false ∧
        a = (u e, l e) ∧ b = (v e, h e)) i j
    let k := (T.image (fun i => T.filter (joined (fun _ => false) i))).card
    let c := (U.image (fun i => U.filter (fun j =>
      Relation.EqvGen (fun a b : V => ∃ e : E, a = u e ∧ b = v e) i j))).card
    let r := n + c - k
    let feasible := fun (x : E → Bool) => ∃ f : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ port (h e) →
        f (u e) (port (l e)) ≠ f (v e) j
    let gain := fun (s : V → Q) (e : E) => port (l e) * s (u e) - port (h e) * s (v e)
    let W := (Finset.univ : Finset (V → Q))
    let same := fun (a b : V → Q) => ∃ z : V → Q, ∀ e : E,
      gain a e - gain b e = z (v e) - z (u e)
    let cls := fun (a : V → Q) => W.filter (fun b => same a b ∨ same a (fun i => -b i))
    let budget := max 1 (min (2 ^ (n - 1)) ((3 ^ r - 1) / 2))
    (∀ a : V → Q, (W.filter (same a)).card = 3 ^ (k - c)) ∧
    (W.image cls).card = (3 ^ r + 1) / 2 ∧
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size ≤ 128 * (n + m + 1) ^ 3 * budget ∧
      ∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) := by
  classical
  intro n m ver edge col prt univV univP label u v l h relation k c r good gn choices eqv orbit budget
  have hk : k=portCount u v l h := by
    dsimp only [k,portCount,relation,joined,univP,prt,ver,edge]
    congr!
  have hc : c=vertexCount u v := by
    dsimp only [c,vertexCount,univV,ver,edge]
    congr!
  have signed := signed_number u v l h r (by rw [show r=n+vertexCount u v-portCount u v l h by dsimp only [r];rw [hk,hc]];exact raw_number u v l h)
  have labs : label = port := by funext z; cases z <;> simp [label,port]
  have eg : eqv=same u v l h := by dsimp only [eqv,gn];rw [labs];rfl
  have eo : orbit=cls u v l h := by
    funext a
    apply Finset.ext
    intro b
    simp only [orbit,cls,choices,Finset.mem_filter,Finset.mem_univ,true_and,eg]
    rfl
  have ef : good=feasible u v l h := by dsimp only [good];rw [labs];rfl
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [hk,hc]
    convert! raw_size u v l h a using 2
    apply Finset.ext
    intro b
    simp only [rawClass,choices,mem_filter,mem_univ,true_and,eg]
  · rw [eo]
    convert! signed using 2 <;> congr!
  · rw [ef]
    obtain ⟨C,mono,back,cost,correct⟩ := decision u v l h r signed
    refine ⟨C,mono,?_,cost,correct⟩
    intro j w hw
    apply back j.val j.isLt w
    simpa [gateAt,List.getD_eq_getElem?_getD,j.isLt] using hw
end PEqualNP.Outside.L_lib_3153

theorem PEqualNP.Outside.L_lib_3153 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n m : Nat,
  let V := Fin n
  let E := Fin m
  let Q := ZMod 3
  let P := V × Bool
  let U := (Finset.univ : Finset V)
  let T := (Finset.univ : Finset P)
  let port := fun (j : Bool) => if j then (1 : Q) else 0
  ∀ (u v : E → V) (l h : E → Bool),
    let joined := fun (x : E → Bool) (i j : P) =>
      Relation.EqvGen (fun a b : P => ∃ e : E, x e = false ∧
        a = (u e, l e) ∧ b = (v e, h e)) i j
    let k := (T.image (fun i => T.filter (joined (fun _ => false) i))).card
    let c := (U.image (fun i => U.filter (fun j =>
      Relation.EqvGen (fun a b : V => ∃ e : E, a = u e ∧ b = v e) i j))).card
    let r := n + c - k
    let feasible := fun (x : E → Bool) => ∃ f : V → Equiv.Perm Q,
      ∀ e : E, x e = false → ∀ j : Q, j ≠ port (h e) →
        f (u e) (port (l e)) ≠ f (v e) j
    let gain := fun (s : V → Q) (e : E) => port (l e) * s (u e) - port (h e) * s (v e)
    let W := (Finset.univ : Finset (V → Q))
    let same := fun (a b : V → Q) => ∃ z : V → Q, ∀ e : E,
      gain a e - gain b e = z (v e) - z (u e)
    let cls := fun (a : V → Q) => W.filter (fun b => same a b ∨ same a (fun i => -b i))
    let budget := max 1 (min (2 ^ (n - 1)) ((3 ^ r - 1) / 2))
    (∀ a : V → Q, (W.filter (same a)).card = 3 ^ (k - c)) ∧
    (W.image cls).card = (3 ^ r + 1) / 2 ∧
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      (∀ i : Fin C.gates.length, ∀ w ∈ (C.gates.get i).inputs, w < m + i.val) ∧
      C.size ≤ 128 * (n + m + 1) ^ 3 * budget ∧
      ∀ x : E → Bool, C.eval (List.ofFn x) = true ↔ feasible x) :=
  PEqualNP.Outside.L_lib_3153.finish3153 PEqualNP.Outside.L_lib_3153.decider


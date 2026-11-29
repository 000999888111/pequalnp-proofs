import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.OfFn
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2725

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

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace ParityGraph

variable {α : Type*} {E0 E1 : α → α → Prop}

def edge (E0 E1 : α → α → Prop) (x y : α × Bool) : Prop :=
  (E0 x.1 y.1 ∧ x.2 = y.2) ∨ (E1 x.1 y.1 ∧ x.2 ≠ y.2)

def reach (E0 E1 : α → α → Prop) : (α × Bool) → (α × Bool) → Prop :=
  Relation.ReflTransGen (edge E0 E1)

def Sat (E0 E1 : α → α → Prop) (f : α → Bool) : Prop :=
  (∀ u v, E0 u v → f u = f v) ∧ (∀ u v, E1 u v → f u ≠ f v)

def Consistent (E0 E1 : α → α → Prop) : Prop :=
  ∀ v, ¬ reach E0 E1 (v,false) (v,true)

private theorem bne_false (a b : Bool) : (a != b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bne_true (a b : Bool) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem change_both (a b : Bool) : ((!a) ≠ (!b)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem different_from_opp (i : Bool) : i ≠ !i := by
  cases i <;> decide

private theorem bne_commute (a b i j : Bool) :
    ((a != i) = (b != j)) ↔ (a != b) = (i != j) := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

private theorem bne_from_false (b : Bool) : (false != b) = b := by
  cases b <;> rfl

private theorem opposite (a b : Bool) : a ≠ b → a = !b := by
  cases a <;> cases b <;> decide

private theorem switch_second (a b p : Bool) : (a != b) ≠ p → (a != !b) = p := by
  cases a <;> cases b <;> cases p <;> decide

theorem edge_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    Std.Symm (edge E0 E1) := by
  constructor
  intro x y h
  rcases h with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact Or.inl ⟨sym0.symm _ _ he,hs.symm⟩
  · exact Or.inr ⟨sym1.symm _ _ he,Ne.symm hs⟩

theorem reach_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    Std.Symm (reach E0 E1) := by
  constructor
  intro x y h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head ((edge_symm sym0 sym1).symm _ _ e) ih

theorem edge_flip {x y : α × Bool} (h : edge E0 E1 x y) :
    edge E0 E1 (x.1,!x.2) (y.1,!y.2) := by
  rcases h with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact Or.inl ⟨he,congrArg Bool.not hs⟩
  · exact Or.inr ⟨he,(change_both _ _).2 hs⟩

theorem reach_flip {x y : α × Bool} (h : reach E0 E1 x y) :
    reach E0 E1 (x.1,!x.2) (y.1,!y.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih (edge_flip e)

theorem sat_reach {f : α → Bool} (hf : Sat E0 E1 f) {x y : α × Bool}
    (h : reach E0 E1 x y) : (f x.1 != f y.1) = (x.2 != y.2) := by
  apply (bne_commute _ _ _ _).1
  induction h with
  | refl => rfl
  | @tail z w _ step ih =>
    apply ih.trans
    apply (bne_commute _ _ _ _).2
    rcases step with ⟨h0,sign⟩ | ⟨h1,sign⟩
    · exact ((bne_false _ _).2 (hf.1 _ _ h0)).trans ((bne_false _ _).2 sign).symm
    · exact ((bne_true _ _).2 (hf.2 _ _ h1)).trans ((bne_true _ _).2 sign).symm

def component (E0 E1 : α → α → Prop) (u : α) : Set α :=
  {v | ∃ b, reach E0 E1 (u,false) (v,b)}

private theorem comp_refl (u : α) : u ∈ component E0 E1 u :=
  ⟨false,Relation.ReflTransGen.refl⟩

private theorem comp_of_reach {u v : α} {i j : Bool}
    (h : reach E0 E1 (u,i) (v,j)) : v ∈ component E0 E1 u := by
  cases i
  · exact ⟨j,h⟩
  · exact ⟨!j,reach_flip h⟩

private theorem comp_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    {u v : α} (h : v ∈ component E0 E1 u) : u ∈ component E0 E1 v := by
  obtain ⟨j,hj⟩ := h
  exact comp_of_reach ((reach_symm sym0 sym1).symm _ _ hj)

private theorem comp_trans {u v w : α} (hu : v ∈ component E0 E1 u)
    (hv : w ∈ component E0 E1 v) : w ∈ component E0 E1 u := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  cases i
  · exact ⟨j,Relation.ReflTransGen.trans hi hj⟩
  · exact ⟨!j,Relation.ReflTransGen.trans hi (reach_flip hj)⟩

private theorem comp_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    {u v : α} (h : v ∈ component E0 E1 u) : component E0 E1 u = component E0 E1 v :=
  Set.ext fun _ => ⟨comp_trans (comp_symm sym0 sym1 h),comp_trans h⟩

private noncomputable def choosePoint (s : Set α) (hs : s.Nonempty) : α :=
  Classical.choose hs

private theorem choosePoint_eq {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty)
    (e : s = t) : choosePoint s hs = choosePoint t ht := by
  subst t
  rfl

private noncomputable def root (E0 E1 : α → α → Prop) (u : α) : α :=
  choosePoint (component E0 E1 u) ⟨u,comp_refl u⟩

private theorem root_mem (u : α) : root E0 E1 u ∈ component E0 E1 u :=
  Classical.choose_spec (show (component E0 E1 u).Nonempty from ⟨u,comp_refl u⟩)

private theorem root_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) {u v : α}
    (h : v ∈ component E0 E1 u) : root E0 E1 u = root E0 E1 v :=
  choosePoint_eq _ _ (comp_eq sym0 sym1 h)

private noncomputable def labeling (E0 E1 : α → α → Prop) (u : α) : Bool := by
  classical
  exact decide (reach E0 E1 (root E0 E1 u,false) (u,true))

private theorem sign_unique (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {r u : α} {i j : Bool}
    (hi : reach E0 E1 (r,false) (u,i)) (hj : reach E0 E1 (r,false) (u,j)) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (consistent u (Relation.ReflTransGen.trans ((reach_symm sym0 sym1).symm _ _ hi) hj)).elim
  · exact (consistent u (Relation.ReflTransGen.trans ((reach_symm sym0 sym1).symm _ _ hj) hi)).elim
  · rfl

private theorem label_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {u : α} {i : Bool}
    (hi : reach E0 E1 (root E0 E1 u,false) (u,i)) : labeling E0 E1 u = i := by
  classical
  unfold labeling
  cases i
  · have hn : ¬ reach E0 E1 (root E0 E1 u,false) (u,true) :=
      fun ht => Bool.false_ne_true (sign_unique sym0 sym1 consistent hi ht)
    simp [hn]
  · simp [hi]

private theorem root_reaches_label (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) (u : α) :
    reach E0 E1 (root E0 E1 u,false) (u,labeling E0 E1 u) := by
  obtain ⟨i,hi⟩ := comp_symm sym0 sym1 (root_mem (E0 := E0) (E1 := E1) u)
  rw [label_eq sym0 sym1 consistent hi]
  exact hi

private theorem label_follows (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {u v : α} {i j : Bool}
    (h : reach E0 E1 (u,i) (v,j)) (hui : labeling E0 E1 u = i) :
    labeling E0 E1 v = j := by
  have hr := root_reaches_label sym0 sym1 consistent u
  rw [hui,root_eq sym0 sym1 (comp_of_reach h)] at hr
  exact label_eq sym0 sym1 consistent (Relation.ReflTransGen.trans hr h)

theorem sat_iff (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    (∃ f, Sat E0 E1 f) ↔ Consistent E0 E1 := by
  constructor
  · rintro ⟨f,hf⟩ v hv
    have impossible := sat_reach hf hv
    simp at impossible
  · intro consistent
    refine ⟨labeling E0 E1, ?_, ?_⟩
    · intro u v h
      exact (label_follows sym0 sym1 consistent (Relation.ReflTransGen.single (Or.inl ⟨h,rfl⟩)) rfl).symm
    · intro u v hc
      let i := labeling E0 E1 u
      have step : edge E0 E1 (u,i) (v,!i) := Or.inr ⟨hc,different_from_opp i⟩
      rw [label_follows sym0 sym1 consistent (Relation.ReflTransGen.single step) rfl]
      exact different_from_opp i

theorem query_iff (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) (u v : α) (b : Bool) :
    (∃ f, Sat E0 E1 f ∧ (f u != f v) = b) ↔
      Consistent E0 E1 ∧ ¬ reach E0 E1 (u,false) (v,!b) := by
  classical
  constructor
  · rintro ⟨f,hf,hp⟩
    refine ⟨(sat_iff sym0 sym1).1 ⟨f,hf⟩,fun h => ?_⟩
    have hi := (sat_reach hf h).trans (bne_from_false _)
    cases b <;> simp_all
  · rintro ⟨hc,noOpp⟩
    obtain ⟨f,hf⟩ := (sat_iff sym0 sym1).2 hc
    by_cases same : (f u != f v) = b
    · exact ⟨f,hf,same⟩
    have separate : v ∉ component E0 E1 u := by
      rintro ⟨i,hi⟩
      have he := (sat_reach hf hi).trans (bne_from_false _)
      have ho : i = !b := he.symm.trans (opposite _ _ same)
      exact noOpp (ho ▸ hi)
    let g : α → Bool := fun a => if a ∈ component E0 E1 v then !(f a) else f a
    have mem_iff {a c : α} (h : c ∈ component E0 E1 a) :
        a ∈ component E0 E1 v ↔ c ∈ component E0 E1 v :=
      ⟨fun ha => comp_trans ha h,fun ha => comp_trans ha (comp_symm sym0 sym1 h)⟩
    refine ⟨g,⟨?_,?_⟩,?_⟩
    · intro a c h
      have ac : c ∈ component E0 E1 a := ⟨false,Relation.ReflTransGen.single (Or.inl ⟨h,rfl⟩)⟩
      by_cases ha : a ∈ component E0 E1 v
      · simp [g,ha,(mem_iff ac).1 ha,hf.1 _ _ h]
      · simp [g,ha,mt (mem_iff ac).2 ha,hf.1 _ _ h]
    · intro a c h
      have ac : c ∈ component E0 E1 a := ⟨true,Relation.ReflTransGen.single (Or.inr ⟨h,Bool.false_ne_true⟩)⟩
      by_cases ha : a ∈ component E0 E1 v
      · simpa [g,ha,(mem_iff ac).1 ha,change_both] using hf.2 _ _ h
      · simpa [g,ha,mt (mem_iff ac).2 ha] using hf.2 _ _ h
    · have apart : u ∉ component E0 E1 v := fun e => separate (comp_symm sym0 sym1 e)
      simpa [g,apart,comp_refl] using switch_second _ _ _ same

end ParityGraph

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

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

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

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

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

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

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2647

open PEqualNP.Outside.L_lib_2725

variable {n q : ℕ}

def Pin (side : Fin n→Bool) (u v : Fin q→Fin n) (free : Fin n→Bool) (a : Fin n) : Prop :=
  (∃ e, u e=a ∨ v e=a) ∨ (side a=false ∧ free a=false)

def Labels (G : SimpleGraph (Fin n)) (side : Fin n→Bool) (u v : Fin q→Fin n)
    (free : Fin n→Bool) (zero unit : Fin q→Bool) (label : Fin n→Bool) : Prop :=
  (∀ a b, Pin side u v free a → Pin side u v free b → G.dist a b<6 → label a=label b) ∧
  ∀ e, (zero e=true ∧ label (u e)=label (v e)) ∨ (unit e=true ∧ label (u e)≠label (v e))

def Good (G : SimpleGraph (Fin n)) (side : Fin n→Bool) (u v : Fin q→Fin n)
    (free : Fin n→Bool) (zero unit : Fin q→Bool) (w : Fin q→ℤ) : Prop :=
  ∃ (H : Fin n→ℤ) (f : Fin n→Fin 3) (mid : Fin q→Fin 3),
    (∀ a, H a % 3 = (f a).val) ∧
    (∀ a b, G.Adj a b → |H a-H b|=1) ∧
    (∀ a, side a=false → free a=false → f a=0) ∧
    ∀ e, f (u e)=0 ∧ f (v e)=0 ∧ mid e≠f (u e) ∧ mid e≠f (v e) ∧
      H (v e)-H (u e)=6*w e ∧
      ((zero e=true ∧ w e=0) ∨ (unit e=true ∧ (w e).natAbs=1))

theorem pin_side {side : Fin n→Bool} {u v : Fin q→Fin n} {free : Fin n→Bool}
    (endSide : ∀ e, side (u e)=false ∧ side (v e)=false) {a}
    (pin : Pin side u v free a) : side a=false := by
  rcases pin with ⟨e,rfl|rfl⟩|⟨hs,_⟩
  · exact (endSide e).1
  · exact (endSide e).2
  · exact hs

theorem pinned_left (side : Fin n→Bool) (u v : Fin q→Fin n) (free : Fin n→Bool) (e : Fin q) :
    Pin side u v free (u e) := Or.inl ⟨e,Or.inl rfl⟩
theorem pinned_right (side : Fin n→Bool) (u v : Fin q→Fin n) (free : Fin n→Bool) (e : Fin q) :
    Pin side u v free (v e) := Or.inl ⟨e,Or.inr rfl⟩

def odd (z : ℤ) : Bool := decide (z % 2=1)

theorem odd_eq (a b : ℤ) : odd a=odd b ↔ a % 2=b % 2 := by
  by_cases ha : a % 2=1 <;> by_cases hb : b % 2=1 <;> simp [odd,ha,hb] <;> omega

theorem labels_of_good {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool} {w : Fin q→ℤ}
    (connected : G.Connected) (flip : ∀ a b, G.Adj a b → side a≠side b)
    (ends : ∀ e, side (u e)=false ∧ side (v e)=false)
    (witness : Good G side u v free zero unit w) :
    ∃ label, Labels G side u v free zero unit label ∧
      ∀ e, (label (u e)=label (v e) ↔ w e=0) := by
  obtain ⟨H,f,mid,color,edges,optional,walls⟩ := witness
  let label (a : Fin n) := odd (H a/6)
  have residue {a} (pin : Pin side u v free a) : H a % 3=0 := by
    have fc : f a=0 := by
      rcases pin with ⟨e,rfl|rfl⟩|⟨hs,hf⟩
      · exact (walls e).1
      · exact (walls e).2.1
      · exact optional a hs hf
    have c := color a
    rw [fc] at c
    exact c
  have eq_zero (e : Fin q) : label (u e)=label (v e) ↔ w e=0 := by
    have diff := (walls e).2.2.2.2.1
    have choices := (walls e).2.2.2.2.2
    change H (v e)-H (u e)=6*w e at diff
    have quotient : H (v e)/6-H (u e)/6=w e := by omega
    change odd (H (u e)/6)=odd (H (v e)/6) ↔ w e=0
    rw [odd_eq]
    rcases choices with ⟨_,zero⟩|⟨_,unit⟩ <;> omega
  refine ⟨label,⟨?_,?_⟩,eq_zero⟩
  · intro a b pa pb near
    have upper := HeightExtension.dist_limit connected H edges a b
    have lower := HeightExtension.dist_limit connected H edges b a
    rw [SimpleGraph.dist_comm] at lower
    have parity := HeightExtension.height_parity connected H edges side flip
      ((pin_side ends pa).trans (pin_side ends pb).symm)
    have raz := residue pa
    have rbz := residue pb
    have equality : H a=H b := by omega
    simp only [label,equality]
  · intro e
    rcases (walls e).2.2.2.2.2 with ⟨z,wz⟩|⟨s,wu⟩
    · exact Or.inl ⟨z,(eq_zero e).mpr wz⟩
    · exact Or.inr ⟨s,fun h => by have a:=(eq_zero e).mp h; omega⟩

def color (z : ℤ) : Fin 3 :=
  ⟨(z % 3).toNat,by have h:=Int.emod_lt_of_pos z (by decide : (0:ℤ)<3); omega⟩

theorem color_val (z : ℤ) : ((color z).val:ℤ)=z % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem color_zero {z : ℤ} (h : z % 3=0) : color z=0 := by
  apply Fin.ext
  exact Int.ofNat_inj.mp ((color_val z).trans h)

theorem good_neg {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool} {w : Fin q→ℤ} :
    Good G side u v free zero unit w → Good G side u v free zero unit (fun e => -w e) := by
  rintro ⟨H,f,mid,values,edges,optional,walls⟩
  have atZero {a} (h : f a=0) : color (-H a)=0 := by
    apply color_zero
    have v := values a
    simp [h] at v
    omega
  refine ⟨fun a => -H a,fun a => color (-H a),fun _ => 1,fun a => (color_val _).symm,?_,?_,?_⟩
  · intro a b adj
    have h := edges a b adj
    simpa only [show -H a - -H b = -(H a-H b) by ring,abs_neg] using h
  · intro a hs hf
    exact atZero (optional a hs hf)
  · intro e
    have left := atZero (walls e).1
    have right := atZero (walls e).2.1
    have diff := (walls e).2.2.2.2.1
    refine ⟨left,right,?_,?_,?_,?_⟩
    · change (1:Fin 3)≠color (-H (u e))
      rw [left]
      decide
    · change (1:Fin 3)≠color (-H (v e))
      rw [right]
      decide
    · change -H (v e) - (-H (u e))=6*(-w e)
      omega
    · rcases (walls e).2.2.2.2.2 with ⟨yes,eq⟩|⟨yes,abs⟩
      · exact Or.inl ⟨yes,by simp [eq]⟩
      · exact Or.inr ⟨yes,by simpa only [Int.natAbs_neg] using abs⟩

end PNP2647

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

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

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725
open PNP2647 (color color_val color_zero odd odd_eq)

variable {n p q K r : ℕ}

abbrev Tips (p : ℕ) := Fin (p+1)
abbrev MenuIndex (K : ℕ) := Fin (2*K+1)

def Allowed (menu : Fin q→MenuIndex K→Bool) (e : Fin q) (x : ℤ) : Prop :=
  ∃ j : MenuIndex K, (j.val:ℤ)-(K:ℤ)=x ∧ menu e j=true

def Good (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (seed : Fin (r+1)→Tips p) (A : Fin q→ℤ→Prop) (h : Tips p→ℤ) : Prop :=
  ∃ (H : Fin n→ℤ) (f : Fin n→Fin 3) (mid : Fin q→Fin 3),
    (∀ a, H a % 3=(f a).val) ∧ (∀ a a', G.Adj a a' → |H a-H a'|=1) ∧
    (∀ i, H (tip i)=6*h i) ∧ h (seed 0)=0 ∧
    ∀ e, mid e≠f (tip (u e)) ∧ mid e≠f (tip (v e)) ∧ A e (h (v e)-h (u e))

def FiniteGood (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (seed : Fin (r+1)→Tips p) (A : Fin q→ℤ→Prop) (h : Tips p→ℤ) : Prop :=
  h (seed 0)=0 ∧ (∀ i j, 6*(h j-h i)≤ (G.dist (tip i) (tip j):ℤ)) ∧
    ∀ e, A e (h (v e)-h (u e))

theorem good_iff_finite {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {tip : Tips p→Fin n}
    {u v : Fin q→Tips p} {seed : Fin (r+1)→Tips p} {A : Fin q→ℤ→Prop} {h : Tips p→ℤ}
    (connected : G.Connected) (bip : ∀ a b, G.Adj a b → side a≠side b)
    (tipSide : ∀ i, side (tip i)=false) :
    Good G tip u v seed A h ↔ FiniteGood G tip u v seed A h := by
  classical
  constructor
  · rintro ⟨H,f,mid,colors,edges,values,origin,winds⟩
    refine ⟨origin,?_,fun e => (winds e).2.2⟩
    intro i j
    have hold := HeightExtension.dist_limit connected H edges (tip i) (tip j)
    rw [values,values] at hold
    omega
  · rintro ⟨origin,dist,winds⟩
    let pin (a : Fin n) : Prop := ∃ i, tip i=a
    let value (a : Fin n) : ℤ := if pinned : pin a then 6*h (Classical.choose pinned) else 0
    have val (i : Tips p) : value (tip i)=6*h i := by
      have pinned : pin (tip i) := ⟨i,rfl⟩
      unfold value
      rw [dite_eq_left pinned]
      let j := Classical.choose pinned
      have same : tip j=tip i := Classical.choose_spec pinned
      have lt := dist j i
      have gt := dist i j
      rw [same,SimpleGraph.dist_self,Nat.cast_zero] at lt gt
      change 6*h j=6*h i
      omega
    have parity (a : Fin n) (pa : pin a) :
        (value a-HeightExtension.bitInt (side a)) % 2=0 := by
      obtain ⟨i,rfl⟩ := pa
      simp only [val,tipSide,HeightExtension.bitInt,Bool.false_eq_true,ite_false,sub_zero]
      omega
    have bounded (a b : Fin n) (pa : pin a) (pb : pin b) :
        value b-value a≤ (G.dist a b:ℤ) := by
      obtain ⟨i,rfl⟩ := pa
      obtain ⟨j,rfl⟩ := pb
      rw [val,val]
      have h := dist i j
      omega
    obtain ⟨H,exactPins,edges⟩ := HeightExtension.extend connected side bip pin value parity bounded
    have exactTip (i : Tips p) : H (tip i)=6*h i := (exactPins _ ⟨i,rfl⟩).trans (val i)
    have tipColor (i : Tips p) : color (H (tip i))=0 := by
      apply color_zero
      rw [exactTip]
      omega
    refine ⟨H,fun a => color (H a),fun _ => 1,fun a => (color_val _).symm,
      edges,exactTip,origin,?_⟩
    intro e
    refine ⟨?_,?_,winds e⟩
    · change (1:Fin 3)≠color (H (tip (u e)))
      rw [tipColor]
      decide
    · change (1:Fin 3)≠color (H (tip (v e)))
      rw [tipColor]
      decide

theorem dist_limit_vertices {G : SimpleGraph (Fin n)} (conn : G.Connected) (a b : Fin n) :
    G.dist a b< n := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist a b
  have short := (p.isPath_of_length_eq_dist hp).length_lt_natCard
  simpa only [hp,Nat.card_eq_fintype_card,Fintype.card_fin] using short

theorem finite_bounded {G : SimpleGraph (Fin n)} {tip : Tips p→Fin n} {u v : Fin q→Tips p}
    {seed : Fin (r+1)→Tips p} {A : Fin q→ℤ→Prop} {h : Tips p→ℤ}
    (conn : G.Connected) (g : FiniteGood G tip u v seed A h) (i : Tips p) :
    -(n:ℤ)≤ h i ∧ h i≤ n := by
  have up := g.2.1 (seed 0) i
  have down := g.2.1 i (seed 0)
  rw [g.1] at up down
  have a := dist_limit_vertices conn (tip (seed 0)) (tip i)
  have b := dist_limit_vertices conn (tip i) (tip (seed 0))
  omega

theorem finite_near {G : SimpleGraph (Fin n)} {tip : Tips p→Fin n} {u v : Fin q→Tips p}
    {seed : Fin (r+1)→Tips p} {A : Fin q→ℤ→Prop} {h : Tips p→ℤ}
    (g : FiniteGood G tip u v seed A h) {i j : Tips p} (close : G.dist (tip i) (tip j)<6) :
    h i=h j := by
  have fwd := g.2.1 i j
  have back := g.2.1 j i
  rw [SimpleGraph.dist_comm] at back
  omega

def bit (b : Bool) : ℤ := if b then 1 else 0

theorem mod_bit (x : ℤ) : x % 2=bit (odd x) := by
  by_cases h : x % 2=1 <;> simp [odd,bit,h] <;> omega

theorem odd_diff (x y : ℤ) : odd (y-x)=(odd x != odd y) := by
  have hx := mod_bit x
  have hy := mod_bit y
  have hd := mod_bit (y-x)
  cases px : odd x <;> cases py : odd y <;> cases pd : odd (y-x) <;>
    simp [bit,px,py,pd] at hx hy hd ⊢ <;> omega

end PNP2725

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725

abbrev InputCount (q K : ℕ) := q*(2*K+1)+2

def menuAddress {q K : ℕ} (e : Fin q) (j : MenuIndex K) : Fin (InputCount q K) :=
  Fin.castAdd 2 (finProdFinEquiv (e,j))

def menuOf {q K : ℕ} (x : Fin (InputCount q K)→ Bool) (e : Fin q) (j : MenuIndex K) : Bool :=
  x (menuAddress e j)

def menuArray {q K : ℕ} (m : Fin q→ MenuIndex K→ Bool) : Fin (q*(2*K+1))→ Bool :=
  fun i => m (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def packMenu {q K : ℕ} (m : Fin q→ MenuIndex K→ Bool) : Fin (InputCount q K)→ Bool :=
  Fin.append (menuArray m) (![false,true] : Fin 2→ Bool)

theorem packMenu_menu {q K : ℕ} (m : Fin q→ MenuIndex K→ Bool) :
    menuOf (packMenu m)=m := by
  funext e j
  simp [menuOf,menuAddress,packMenu,menuArray]

theorem packMenu_list {q K : ℕ} (m : Fin q→ MenuIndex K→ Bool) :
    List.ofFn (packMenu m)=(List.ofFn (fun e => List.ofFn (m e))).flatten ++ [false,true] := by
  have const : List.ofFn (![false,true] : Fin 2→ Bool)=[false,true] := by decide
  have flat : List.ofFn (menuArray m)=(List.ofFn (fun e => List.ofFn (m e))).flatten := by
    rw [List.ofFn_mul]
    congr 1
    congr 1
    funext i
    congr 1
    funext j
    have addr : menuArray m (finProdFinEquiv (i,j))=m i j := by simp [menuArray]
    convert addr using 2
    apply Fin.ext
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [packMenu,List.ofFn_fin_append,flat,const]

end PNP2725

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725
open PNP2647 (odd odd_eq)

variable {n p q r : ℕ}

abbrev Guess (r : ℕ) := Fin r → Bool
abbrev Port (p : ℕ) := Tips p × Bool

def seedBit (a : Guess r) (j : Fin (r+1)) : Bool := Fin.cases false a j

def Wall (u v : Fin q→ Tips p) (e : Fin q) (i j : Tips p) : Prop :=
  (u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)

theorem Wall.swap {u v : Fin q→ Tips p} {e : Fin q} {i j : Tips p} (m : Wall u v e i j) :
    Wall u v e j i := m.symm

def Supports (A : Fin q→ℤ→ Prop) (e : Fin q) (b : Bool) : Prop :=
  ∃ d, A e d ∧ odd d=b

def SeedLink (seed : Fin (r+1)→ Tips p) (guess : Guess r) (b : Bool) (i j : Tips p) : Prop :=
  ∃ k : Fin (r+1), seedBit guess k=b ∧
    ((i=seed 0 ∧ j=seed k) ∨ (j=seed 0 ∧ i=seed k))

theorem SeedLink.swap {seed : Fin (r+1)→ Tips p} {guess : Guess r} {b : Bool} {i j : Tips p}
    (h : SeedLink seed guess b i j) : SeedLink seed guess b j i := by
  obtain ⟨k,v,side⟩ := h
  exact ⟨k,v,side.symm⟩

def ParityEq (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (A : Fin q→ℤ→ Prop) (i j : Tips p) : Prop :=
  G.dist (tip i) (tip j)<6 ∨ SeedLink seed guess false i j ∨
    ∃ e, Wall u v e i j ∧ ¬Supports A e true

def ParityNe (u v : Fin q→ Tips p) (seed : Fin (r+1)→ Tips p) (guess : Guess r)
    (A : Fin q→ℤ→ Prop) (i j : Tips p) : Prop :=
  SeedLink seed guess true i j ∨ ∃ e, Wall u v e i j ∧ ¬Supports A e false

theorem parityEq_sym {G : SimpleGraph (Fin n)} {tip : Tips p→ Fin n} {u v : Fin q→ Tips p}
    {seed : Fin (r+1)→ Tips p} {guess : Guess r} {A : Fin q→ℤ→ Prop} :
    Std.Symm (ParityEq G tip u v seed guess A) where
  symm := by
    intro a b h
    rcases h with close|start|⟨e,wall,missing⟩
    · exact Or.inl (by simpa only [SimpleGraph.dist_comm] using close)
    · exact Or.inr (Or.inl start.swap)
    · exact Or.inr (Or.inr ⟨e,wall.swap,missing⟩)

theorem parityNe_sym {u v : Fin q→ Tips p} {seed : Fin (r+1)→ Tips p} {guess : Guess r}
    {A : Fin q→ℤ→ Prop} : Std.Symm (ParityNe u v seed guess A) where
  symm := by
    intro a b h
    rcases h with start|⟨e,wall,missing⟩
    · exact Or.inl start.swap
    · exact Or.inr ⟨e,wall.swap,missing⟩

def Link (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (A : Fin q→ℤ→ Prop) (i j : Tips p) : Prop :=
  G.dist (tip i) (tip j)<6 ∨ ∃ e, Wall u v e i j ∧
    ∀ x y, A e x → A e y → x % 2=y % 2

def Covered (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (A : Fin q→ℤ→ Prop) : Prop :=
  ∀ i, ∃ k, Relation.ReflTransGen (Link G tip u v A) (seed k) i

theorem link_forces {G : SimpleGraph (Fin n)} {tip : Tips p→ Fin n} {u v : Fin q→ Tips p}
    {seed : Fin (r+1)→ Tips p} {guess : Guess r} {A : Fin q→ℤ→ Prop} {i j : Tips p}
    (link : Link G tip u v A i j) :
    ParityEq G tip u v seed guess A i j ∨ ParityNe u v seed guess A i j := by
  classical
  rcases link with close|⟨e,incident,uniform⟩
  · exact Or.inl (Or.inl close)
  · by_cases even : Supports A e false
    · refine Or.inl (Or.inr (Or.inr ⟨e,incident,?_⟩))
      rintro ⟨x,hx,oddX⟩
      obtain ⟨y,hy,evenY⟩ := even
      have contra := (odd_eq x y).mpr (uniform x y hx hy)
      rw [oddX,evenY] at contra
      contradiction
    · exact Or.inr (Or.inr ⟨e,incident,even⟩)

theorem seed_reaches {G : SimpleGraph (Fin n)} {tip : Tips p→ Fin n} {u v : Fin q→ Tips p}
    {seed : Fin (r+1)→ Tips p} {guess : Guess r} {A : Fin q→ℤ→ Prop}
    (coverage : Covered G tip u v seed A) (i : Tips p) :
    ∃ b, ParityGraph.reach (ParityEq G tip u v seed guess A) (ParityNe u v seed guess A)
      (seed 0,false) (i,b) := by
  obtain ⟨k,p⟩ := coverage i
  let E := ParityEq G tip u v seed guess A
  let F := ParityNe u v seed guess A
  have first : ∃ b, ParityGraph.reach E F (seed 0,false) (seed k,b) := by
    cases g : seedBit guess k
    · exact ⟨false,.single (Or.inl ⟨Or.inr (Or.inl ⟨k,g,Or.inl ⟨rfl,rfl⟩⟩),rfl⟩)⟩
    · exact ⟨true,.single (Or.inr ⟨Or.inl ⟨k,g,Or.inl ⟨rfl,rfl⟩⟩,by
        change false ≠ true
        decide⟩)⟩
  change ∃ b, ParityGraph.reach E F (seed 0,false) (i,b)
  induction p with
  | refl => exact first
  | @tail a b _ h ih =>
    obtain ⟨c,into⟩ := ih
    rcases (link_forces (guess:=guess) (seed:=seed) h) with eq|ne
    · exact ⟨c,into.tail (Or.inl ⟨eq,rfl⟩)⟩
    · exact ⟨!c,into.tail (Or.inr ⟨ne,by
        change c ≠ !c
        cases c <;> decide⟩)⟩

private theorem diff_true (a b : Bool) : (a != b)=true ↔ a≠b := by cases a <;> cases b <;> decide
private theorem diff_false (a b : Bool) : (a != b)=false ↔ a=b := by cases a <;> cases b <;> decide
private theorem neg_ne (a : Bool) : a≠!a := by cases a <;> decide

theorem finite_sat {G : SimpleGraph (Fin n)} {tip : Tips p→ Fin n} {u v : Fin q→ Tips p}
    {seed : Fin (r+1)→ Tips p} {guess : Guess r} {A : Fin q→ℤ→ Prop} {h : Tips p→ℤ}
    (good : FiniteGood G tip u v seed A h)
    (guessed : ∀ k, odd (h (seed k))=seedBit guess k) :
    ParityGraph.Sat (ParityEq G tip u v seed guess A) (ParityNe u v seed guess A)
      (fun i => odd (h i)) := by
  have root : odd (h (seed 0))=false := by simp [good.1,odd]
  constructor
  · intro i j e
    rcases e with near|⟨k,sg,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩,no⟩
    · exact congrArg odd (finite_near good near)
    · exact root.trans ((guessed k).trans sg).symm
    · exact ((guessed k).trans sg).trans root.symm
    · by_contra different
      apply no
      refine ⟨_,good.2.2 e,?_⟩
      rw [odd_diff,diff_true]
      exact different
    · by_contra different
      apply no
      refine ⟨_,good.2.2 e,?_⟩
      rw [odd_diff,diff_true]
      exact Ne.symm different
  · intro i j e eq
    rcases e with ⟨k,sg,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩,no⟩
    · exact Bool.false_ne_true (root.symm.trans (eq.trans ((guessed k).trans sg)))
    · exact Bool.false_ne_true (root.symm.trans (eq.symm.trans ((guessed k).trans sg)))
    · apply no
      refine ⟨_,good.2.2 e,?_⟩
      rw [odd_diff,diff_false]
      exact eq
    · apply no
      refine ⟨_,good.2.2 e,?_⟩
      rw [odd_diff,diff_false]
      exact eq.symm

theorem parity_guessed (h : Tips p→ℤ) (seed : Fin (r+1)→ Tips p) (origin : h (seed 0)=0) :
    ∃ guess : Guess r, ∀ k, odd (h (seed k))=seedBit guess k := by
  refine ⟨fun j => odd (h (seed j.succ)),?_⟩
  intro k
  refine Fin.cases ?_ ?_ k
  · simp [seedBit,origin,odd]
  · intro i
    simp [seedBit]

theorem rooted_sat {α : Type*} {E F : α→α→ Prop}
    (same : Std.Symm E) (different : Std.Symm F)
    (consistent : ParityGraph.Consistent E F) (root : α) :
    ∃ label, ParityGraph.Sat E F label ∧ label root=false := by
  obtain ⟨f,good⟩ := (ParityGraph.sat_iff same different).mpr consistent
  by_cases h : f root=false
  · exact ⟨f,good,h⟩
  · refine ⟨fun i => !f i,⟨?_,?_⟩,?_⟩
    · intro a b eq
      exact congrArg Bool.not (good.1 _ _ eq)
    · intro a b ne eq
      exact (good.2 _ _ ne) (by simpa only [Bool.not_not] using congrArg Bool.not eq)
    · cases k : f root <;> simp [k] at h ⊢

theorem parity_rail {G : SimpleGraph (Fin n)} {tip : Tips p→ Fin n} {u v : Fin q→ Tips p}
    {seed : Fin (r+1)→ Tips p} {guess : Guess r} {A : Fin q→ℤ→ Prop} {label : Tips p→ Bool}
    (coverage : Covered G tip u v seed A)
    (valid : ParityGraph.Sat (ParityEq G tip u v seed guess A) (ParityNe u v seed guess A) label)
    (hroot : label (seed 0)=false) (i : Tips p) (b : Bool) :
    (¬ParityGraph.reach (ParityEq G tip u v seed guess A) (ParityNe u v seed guess A)
      (seed 0,false) (i,!b)) ↔ label i=b := by
  have determines (sgn : Bool)
      (r : ParityGraph.reach (ParityEq G tip u v seed guess A)
        (ParityNe u v seed guess A) (seed 0,false) (i,sgn)) : label i=sgn := by
    have e := ParityGraph.sat_reach valid r
    cases sv : label i <;> cases sgn <;> simp [hroot,sv] at e ⊢
  refine ⟨?_,fun labelEq opposite => (neg_ne b) (labelEq.symm.trans (determines (!b) opposite))⟩
  intro avoid
  obtain ⟨s,run⟩ := seed_reaches (guess:=guess) coverage i
  have labelEq := determines s run
  have se : s=b := by
    cases b <;> cases s
    · rfl
    · exact (avoid run).elim
    · exact (avoid run).elim
    · rfl
  exact labelEq.trans se

end PNP2725

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725
open PNP2647 (odd)

variable {n p q K r : ℕ}

noncomputable def paritySupport (e : Fin q) (b : Bool) : BitFn (InputCount q K) :=
  Bank.any fun j : MenuIndex K =>
    if odd ((j.val:ℤ)-(K:ℤ))=b then fun x => x (menuAddress e j) else fun _ => false

theorem support_bits (e : Fin q) (b : Bool) (x : Fin (InputCount q K)→ Bool) :
    paritySupport e b x=true ↔ Supports (Allowed (menuOf x)) e b := by
  rw [paritySupport,Bank.any_true]
  constructor
  · rintro ⟨j,found⟩
    by_cases good : odd ((j.val:ℤ)-(K:ℤ))=b
    · exact ⟨_,⟨j,rfl,by simpa [good,menuOf] using found⟩,good⟩
    · simp [good] at found
  · rintro ⟨d,⟨j,v,allowed⟩,eq⟩
    exact ⟨j,by simpa [v,eq,menuOf] using allowed⟩

def StaticBlock (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (a b : Port p) : Prop :=
  a=b ∨ if a.2=b.2 then G.dist (tip a.1) (tip b.1)<6 ∨ SeedLink seed guess false a.1 b.1
    else SeedLink seed guess true a.1 b.1

noncomputable def wallPass (u v : Fin q→ Tips p) (a b : Port p) (e : Fin q) :
    BitFn (InputCount q K) := by
  classical
  exact if Wall u v e a.1 b.1 then paritySupport e (a.2 == b.2) else fun _ => true

theorem wallPass_spec (u v : Fin q→ Tips p) (a b : Port p) (e : Fin q)
    (x : Fin (InputCount q K)→ Bool) :
    wallPass u v a b e x=true ↔ Wall u v e a.1 b.1 →
      Supports (Allowed (menuOf x)) e (a.2 == b.2) := by
  classical
  by_cases h : Wall u v e a.1 b.1 <;> simp [wallPass,h,support_bits]

noncomputable def parityBase (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (a b : Port p) : BitFn (InputCount q K) := by
  classical
  exact if StaticBlock G tip seed guess a b then fun _ => false else Bank.all (wallPass u v a b)

theorem parityBase_spec (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (x : Fin (InputCount q K)→ Bool) (a b : Port p) :
    parityBase G tip u v seed guess a b x=true ↔
      ¬(a=b ∨ ParityGraph.edge (ParityEq G tip u v seed guess (Allowed (menuOf x)))
        (ParityNe u v seed guess (Allowed (menuOf x))) a b) := by
  classical
  have check :
      parityBase G tip u v seed guess a b x=true ↔
      ¬StaticBlock G tip seed guess a b ∧
        ∀ e, Wall u v e a.1 b.1 → Supports (Allowed (menuOf x)) e (a.2 == b.2) := by
    by_cases h : StaticBlock G tip seed guess a b <;>
      simp [parityBase,h,Bank.all_true,wallPass_spec]
  rw [check]
  by_cases e : a.2=b.2
  · simp [StaticBlock,ParityGraph.edge,ParityEq,e,not_or,not_exists,not_and]
    tauto
  · have diff : (a.2 == b.2)=false := by
      cases a0 : a.2 <;> cases b0 : b.2 <;> simp [a0,b0] at e ⊢
    simp [StaticBlock,ParityGraph.edge,ParityNe,e,diff,not_or,not_exists,not_and]
    tauto

noncomputable def parityNoPath (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n)
    (u v : Fin q→ Tips p) (seed : Fin (r+1)→ Tips p) (guess : Guess r) :
    Floyd.Wires (Port p) (InputCount q K) :=
  Floyd.run (parityBase G tip u v seed guess) (Finset.univ : Finset (Port p)).toList

theorem parityNoPath_spec (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (x : Fin (InputCount q K)→ Bool) (a b : Port p) :
    parityNoPath G tip u v seed guess a b x=true ↔
      ¬ParityGraph.reach (ParityEq G tip u v seed guess (Allowed (menuOf x)))
        (ParityNe u v seed guess (Allowed (menuOf x))) a b := by
  let e := ParityGraph.edge (ParityEq G tip u v seed guess (Allowed (menuOf x)))
    (ParityNe u v seed guess (Allowed (menuOf x)))
  let e' : Port p→ Port p→ Prop := fun a b => a=b ∨ e a b
  let steps := (Finset.univ : Finset (Port p)).toList
  have close := Floyd.run_correct (parityBase G tip u v seed guess) x e'
    (parityBase_spec G tip u v seed guess x) steps a b
  have ref : ∀ a, e' a a := fun _ => Or.inl rfl
  have all : steps.toFinset=Finset.univ := by simp [steps]
  rw [all,Floyd.all ref,Bank.pathReflexive e] at close
  exact close

noncomputable def parityReady (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n)
    (u v : Fin q→ Tips p) (seed : Fin (r+1)→ Tips p) (guess : Guess r) : BitFn (InputCount q K) :=
  Bank.all fun i : Tips p => parityNoPath G tip u v seed guess (i,false) (i,true)

noncomputable def parityRail (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n)
    (u v : Fin q→ Tips p) (seed : Fin (r+1)→ Tips p) (guess : Guess r)
    (i : Tips p) (b : Bool) : BitFn (InputCount q K) :=
  parityNoPath G tip u v seed guess (seed 0,false) (i,!b)

theorem parityReady_spec (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (x : Fin (InputCount q K)→ Bool) :
    parityReady G tip u v seed guess x=true ↔
      ParityGraph.Consistent (ParityEq G tip u v seed guess (Allowed (menuOf x)))
        (ParityNe u v seed guess (Allowed (menuOf x))) := by
  simp only [parityReady,Bank.all_true,parityNoPath_spec,ParityGraph.Consistent]

theorem parityRail_spec (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n) (u v : Fin q→ Tips p)
    (seed : Fin (r+1)→ Tips p) (guess : Guess r) (x : Fin (InputCount q K)→ Bool)
    (coverage : Covered G tip u v seed (Allowed (menuOf x))) {label : Tips p→ Bool}
    (valid : ParityGraph.Sat (ParityEq G tip u v seed guess (Allowed (menuOf x)))
      (ParityNe u v seed guess (Allowed (menuOf x))) label)
    (root : label (seed 0)=false) (i : Tips p) (b : Bool) :
    parityRail G tip u v seed guess i b x=true ↔ label i=b := by
  rw [parityRail,parityNoPath_spec]
  exact parity_rail coverage valid root i b

def parityCost (p q K : ℕ) : ℕ :=
  Fintype.card (Fin q×Bool)*(Fintype.card (MenuIndex K)+1) +
    Fintype.card (Port p×Port p)*(q+1) +
    Fintype.card (Port p)*(Fintype.card (Port p×Port p)*2) + (p+2)

theorem buildParity (G : SimpleGraph (Fin n)) (tip : Tips p→ Fin n)
    (u v : Fin q→ Tips p) (seed : Fin (r+1)→ Tips p) (guess : Guess r)
    (B : Bank (InputCount q K)) (inputs : (Bank.empty (InputCount q K)).Ext B)
    (zero : B.Wire (fun _ => false)) (one : B.Wire (fun _ => true)) :
    B.Grow (parityCost p q K) (fun D => D.Wire (parityReady G tip u v seed guess) ∧
      ∀ i b, D.Wire (parityRail G tip u v seed guess i b)) := by
  classical
  let P := Port p
  have bits := B.collect (Fintype.card (MenuIndex K)+1)
    (fun (k : Fin q × Bool) D => D.Wire (paritySupport k.1 k.2))
    (fun ext _ w => w.extend ext) (by
      intro D ext k
      unfold paritySupport
      apply D.orAll
      intro j
      split
      · exact Bank.literal (fun h => ext (inputs h)) (menuAddress k.1 j)
      · exact zero.extend ext)
  obtain ⟨D,eD,cD,ready⟩ := bits
  have bare := D.collect (q+1)
    (fun (s : P × P) E => E.Wire (parityBase G tip u v seed guess s.1 s.2))
    (fun e _ w => w.extend e) (by
      intro E e s
      unfold parityBase
      split
      · exact (Bank.Grow.pure E ((zero.extend eD).extend e)).weaken (Nat.zero_le _) (fun _ w => w)
      · have a := E.andAll (wallPass u v s.1 s.2) (by
          intro i
          unfold wallPass
          split
          · exact (ready (i,s.1.2 == s.2.2)).extend e
          · exact (one.extend eD).extend e)
        simpa only [Fintype.card_fin] using a)
  obtain ⟨E,eE,cE,base⟩ := bare
  let pivots := (Finset.univ : Finset P).toList
  obtain ⟨F,eF,cF,path⟩ := E.buildRun (parityBase G tip u v seed guess) pivots (fun a b => base (a,b))
  have finish := F.andAll (fun i : Tips p => parityNoPath G tip u v seed guess (i,false) (i,true))
    (fun i => path (i,false) (i,true))
  obtain ⟨T,eT,cT,valid⟩ := finish
  have amount : pivots.length=Fintype.card P := by simp [pivots]
  rw [amount] at cF
  simp only [Fintype.card_fin] at cT
  dsimp only [P] at cE cF
  refine ⟨T,fun h => eT (eF (eE (eD h))),?_,valid,
    fun i b => (path (seed 0,false) (i,!b)).extend eT⟩
  unfold parityCost
  omega

end PNP2725

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace Threshold

structure Assignment {V : Type*} (arc : V → V → Prop) (src dst : V → Prop) (x : V → Prop) : Prop where
  source : ∀ a, src a → x a
  destination : ∀ a, dst a → ¬ x a
  respects : ∀ a b, arc a b → x a → x b

theorem assignment_iff {V : Type*} (arc : V → V → Prop) (src dst : V → Prop) :
    (∃ x : V → Prop, Assignment arc src dst x) ↔
      ∀ a b, src a → dst b → ¬ Relation.ReflTransGen arc a b := by
  constructor
  · rintro ⟨x,h⟩ a b sa db path
    have extend (b : V) (path : Relation.ReflTransGen arc a b) : x b := by
      induction path with
      | refl => exact h.source a sa
      | tail _ edge ih => exact h.respects _ _ edge ih
    exact h.destination b db (extend b path)
  · intro safe
    let x (b : V) := ∃ a, src a ∧ Relation.ReflTransGen arc a b
    exact ⟨x,⟨fun a ha => ⟨a,ha,.refl⟩,
      fun b hb ⟨a,ha,path⟩ => safe a b ha hb path,
      fun a b edge ⟨p,hp,path⟩ => ⟨p,hp,path.tail edge⟩⟩⟩

abbrev Level (B : ℕ) := Fin (2*B+2)

def num {B : ℕ} (k : Level B) : ℤ := (k.val:ℤ)-B

theorem num_range {B : ℕ} (k : Level B) : -(B:ℤ) ≤ num k ∧ num k ≤ B+1 := by
  have h := k.isLt
  unfold num
  omega

def atLevel (B : ℕ) (z : ℤ) (h : -(B:ℤ) ≤ z ∧ z ≤ B+1) : Level B :=
  ⟨(z+B).toNat,by omega⟩

theorem num_atLevel (B : ℕ) (z : ℤ) (h : -(B:ℤ) ≤ z ∧ z ≤ B+1) :
    num (atLevel B z h) = z := by
  unfold num atLevel
  dsimp only
  omega

def bit (b : Bool) : ℤ := if b then 1 else 0

abbrev Vertex (I : Type*) (B : ℕ) := I × Level B

def Pass {I : Type*} {B : ℕ} (anchor : I) (a : Vertex I B) : Prop :=
  num a.2 = -(B:ℤ) ∨ (a.1 = anchor ∧ num a.2 = 0)

def Block {I : Type*} {B : ℕ} (anchor : I) (a : Vertex I B) : Prop :=
  num a.2 = (B:ℤ)+1 ∨ (a.1 = anchor ∧ num a.2 = 1)

def Arc {I : Type*} {B : ℕ} (odd : I → Bool) (cap : I → I → ℤ → Prop)
    (a b : Vertex I B) : Prop :=
  (a.1=b.1 ∧ (b.2.val≤a.2.val ∨
    (b.2.val=a.2.val+1 ∧ (num a.2) % 2 ≠ bit (odd a.1)))) ∨
    ¬ cap b.1 a.1 (num a.2-num b.2+1)

theorem arc_refl {I : Type*} {B : ℕ} (odd : I→Bool) (cap : I→I→ℤ→Prop)
    (a : Vertex I B) : Arc odd cap a a := Or.inl ⟨rfl,Or.inl le_rfl⟩

structure Heights {I : Type*} (B : ℕ) (anchor : I) (odd : I → Bool)
    (cap : I → I → ℤ → Prop) (h : I → ℤ) : Prop where
  box : ∀ a, -(B:ℤ) ≤ h a ∧ h a ≤ B
  anchored : h anchor = 0
  parity : ∀ a, h a % 2 = bit (odd a)
  within : ∀ a b, cap a b (h b-h a)

theorem heights_iff_assignment {I : Type*} (B : ℕ) (anchor : I) (odd : I→Bool)
    (cap : I→I→ℤ→Prop) (weaken : ∀ i j x y, x≤y → cap i j y → cap i j x) :
    (∃ h, Heights B anchor odd cap h) ↔
      ∃ z : Vertex I B → Prop, Assignment (Arc odd cap) (Pass anchor) (Block anchor) z := by
  classical
  constructor
  · rintro ⟨h,ok⟩
    let z (a : Vertex I B) := num a.2 ≤ h a.1
    refine ⟨z,⟨?_ ,?_ ,?_⟩⟩
    · intro a ha
      change num a.2 ≤ h a.1
      rcases ha with eq | ⟨e,k⟩
      · exact eq ▸ (ok.box a.1).1
      · rw [e,k,ok.anchored]
    · intro a ha e
      change num a.2≤h a.1 at e
      rcases ha with eq | ⟨eh,eq⟩
      · have top := (ok.box a.1).2
        omega
      · rw [eh,eq,ok.anchored] at e
        omega
    · intro a b near ha
      change num a.2 ≤ h a.1 at ha
      change num b.2 ≤ h b.1
      rcases near with ⟨eq,down|⟨adj,no⟩⟩ | gate
      · rw [← eq]
        unfold num at ha ⊢
        omega
      · rw [← eq]
        have step : num b.2 = num a.2+1 := by unfold num; omega
        have p := ok.parity a.1
        omega
      · by_contra! bad
        exact gate (weaken _ _ _ _ (by omega) (ok.within b.1 a.1))
  · rintro ⟨z,ok⟩
    let points (a : I) : Finset (Level B) := Finset.univ.filter (fun k => z (a,k))
    have exist (a : I) : (points a).Nonempty := by
      have bottomRange : -(B:ℤ) ≤ -(B:ℤ) ∧ -(B:ℤ) ≤ B+1 := by omega
      let bottom := atLevel B (-(B:ℤ)) bottomRange
      have start : Pass anchor (a,bottom) := Or.inl (num_atLevel B (-(B:ℤ)) bottomRange)
      exact ⟨bottom,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok.source _ start⟩⟩
    let high (a : I) := (points a).max' (exist a)
    let h (a : I) := num (high a)
    have top (a : I) : z (a,high a) := by
      have mem : high a ∈ points a := Finset.max'_mem (points a) (exist a)
      exact (Finset.mem_filter.mp mem).2
    have low (a : I) : -(B:ℤ) ≤ h a := (num_range _).1
    have bound (a : I) : h a ≤ B := by
      have upper : h a ≤ B+1 := (num_range _).2
      by_contra! e
      have bad : Block anchor (a,high a) := Or.inl (by change h a = B+1; omega)
      exact (ok.destination _ bad) (top a)
    have char (a : I) (k : Level B) : z (a,k) ↔ num k ≤ h a := by
      constructor
      · intro t
        have mem : k ∈ points a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩
        have le : k ≤ high a := Finset.le_max' (points a) _ mem
        change k.val ≤ (high a).val at le
        change num k ≤ num (high a)
        unfold num
        omega
      · intro le
        have hi : k.val ≤ (high a).val := by
          change num k ≤ num (high a) at le
          unfold num at le
          omega
        exact ok.respects (a,high a) (a,k) (Or.inl ⟨rfl,Or.inl hi⟩) (top a)
    refine ⟨h,⟨fun a => ⟨low a,bound a⟩,?_ ,?_ ,?_⟩⟩
    · let zero := atLevel B 0 (by omega)
      let one := atLevel B 1 (by omega)
      have e0 : num zero = 0 := num_atLevel _ _ _
      have e1 : num one = 1 := num_atLevel _ _ _
      have h0 := (char anchor zero).mp (ok.source _ (Or.inr ⟨rfl,e0⟩))
      have h1 : ¬ num one ≤ h anchor := fun he =>
        ok.destination _ (Or.inr ⟨rfl,e1⟩) ((char anchor one).mpr he)
      omega
    · intro a
      by_contra! ne
      let next := atLevel B (h a+1) (by have hl := low a; have hu := bound a; omega)
      have eq : num next = h a+1 := num_atLevel _ _ _
      have eq2 : next.val = (high a).val+1 := by
        change num next = num (high a)+1 at eq
        unfold num at eq
        omega
      have edge : Arc odd cap (a,high a) (a,next) := Or.inl ⟨rfl,Or.inr ⟨eq2,ne⟩⟩
      have bad := (char a next).mp (ok.respects _ _ edge (top a))
      omega
    · intro a b
      by_contra no
      let l := atLevel B (h a+1) (by have ha := low a; have hb := bound a; omega)
      have lval : num l = h a+1 := num_atLevel _ _ _
      have edge : Arc odd cap (b,high b) (a,l) := Or.inr (by
        change ¬ cap a b (h b-num l+1)
        rw [lval,show h b-(h a+1)+1 = h b-h a by omega]
        exact no)
      have bad := (char a l).mp (ok.respects _ _ edge (top b))
      omega

theorem heights_iff_noPath {I : Type*} (B : ℕ) (anchor : I) (odd : I→Bool)
    (cap : I→I→ℤ→Prop) (weaken : ∀ i j x y, x≤y → cap i j y → cap i j x) :
    (∃ h, Heights B anchor odd cap h) ↔
      ∀ a b : Vertex I B, Pass anchor a → Block anchor b →
        ¬ Relation.ReflTransGen (Arc odd cap) a b :=
  (heights_iff_assignment B anchor odd cap weaken).trans (assignment_iff ..)

end Threshold

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725

variable {n p q r : ℕ}

def cap (G : SimpleGraph (Fin n)) (tip : Tips p → Fin n) (u v : Fin q → Tips p)
    (A : Fin q → ℤ → Prop) (label : Tips p → Bool) (extra : Tips p → Tips p → ℤ → Prop)
    (i j : Tips p) (d : ℤ) : Prop :=
  6*d ≤ (G.dist (tip i) (tip j) : ℤ) ∧ extra i j d ∧
    (∀ e, u e=i → v e=j →
      ∃ δ, PNP2647.odd δ=(label i != label j) ∧ A e δ ∧ d≤δ) ∧
    (∀ e, u e=j → v e=i →
      ∃ δ, PNP2647.odd δ=(label i != label j) ∧ A e δ ∧ d≤-δ)

theorem cap_weaken (G : SimpleGraph (Fin n)) (tip : Tips p → Fin n) (u v : Fin q → Tips p)
    (A : Fin q → ℤ → Prop) (label : Tips p → Bool) (extra : Tips p → Tips p → ℤ → Prop)
    (extraDown : ∀ i j x y, x≤y → extra i j y → extra i j x) :
    ∀ i j x y, x≤y → cap G tip u v A label extra i j y → cap G tip u v A label extra i j x := by
  rintro i j x y below ⟨dist,extraY,fwd,bwd⟩
  refine ⟨by omega,extraDown i j x y below extraY,?_,?_⟩
  · intro e hu hv
    obtain ⟨δ,par,ok,bound⟩ := fwd e hu hv
    exact ⟨δ,par,ok,below.trans bound⟩
  · intro e hu hv
    obtain ⟨δ,par,ok,bound⟩ := bwd e hu hv
    exact ⟨δ,par,ok,below.trans bound⟩

def ParityConvex (A : Fin q → ℤ → Prop) : Prop :=
  ∀ e x y z, A e x → A e z → x % 2 = y % 2 → y % 2 = z % 2 →
    x≤y → y≤z → A e y

theorem parity_iff (x : ℤ) (b : Bool) :
    x % 2 = Threshold.bit b ↔ PNP2647.odd x = b := by
  rw [mod_bit]
  cases hx : PNP2647.odd x <;> cases b <;> simp [bit,Threshold.bit]

private theorem diff_symm (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

theorem heights_iff_finite {G : SimpleGraph (Fin n)} {tip : Tips p → Fin n}
    {u v : Fin q → Tips p} {seed : Fin (r+1) → Tips p} {A : Fin q → ℤ → Prop}
    {label : Tips p → Bool} {extra : Tips p → Tips p → ℤ → Prop} {h : Tips p → ℤ}
    (conn : G.Connected) (convex : ParityConvex A) :
    Threshold.Heights n (seed 0) label (cap G tip u v A label extra) h ↔
      FiniteGood G tip u v seed A h ∧
        (∀ i, PNP2647.odd (h i) = label i) ∧ ∀ i j, extra i j (h j-h i) := by
  constructor
  · intro safe
    have oddH (i : Tips p) := (parity_iff (h i) (label i)).mp (safe.parity i)
    refine ⟨⟨safe.anchored,fun i j => (safe.within i j).1,?_⟩,
      oddH,fun i j => (safe.within i j).2.1⟩
    intro e
    let d := h (v e)-h (u e)
    obtain ⟨high,oddHi,allowHi,hi⟩ := (safe.within (u e) (v e)).2.2.1 e rfl rfl
    obtain ⟨low,oddLo,allowLo,lo⟩ := (safe.within (v e) (u e)).2.2.2 e rfl rfl
    have oddD : PNP2647.odd d = (label (u e) != label (v e)) := by
      simp only [d,odd_diff,oddH]
    have lowParity : low % 2 = d % 2 := (PNP2647.odd_eq _ _).mp
      (oddLo.trans ((diff_symm _ _).trans oddD.symm))
    have highParity : d % 2 = high % 2 := (PNP2647.odd_eq _ _).mp (oddD.trans oddHi.symm)
    exact convex e low d high allowLo allowHi lowParity highParity (by dsimp [d]; omega) hi
  · rintro ⟨good,oddH,hextra⟩
    refine ⟨finite_bounded conn good,good.1,fun i => (parity_iff (h i) (label i)).mpr (oddH i),?_⟩
    intro i j
    refine ⟨good.2.1 i j,hextra i j,?_,?_⟩
    · intro e hu hv
      refine ⟨h (v e)-h (u e),?_,good.2.2 e,?_⟩
      · simp only [odd_diff,oddH,hu,hv]
      · rw [hu,hv]
    · intro e hu hv
      refine ⟨h (v e)-h (u e),?_,good.2.2 e,?_⟩
      · simp only [odd_diff,oddH,hu,hv]
        exact diff_symm _ _
      · rw [hu,hv]
        omega

theorem exists_heights_iff_finite {G : SimpleGraph (Fin n)} {tip : Tips p → Fin n}
    {u v : Fin q → Tips p} {seed : Fin (r+1) → Tips p} {A : Fin q → ℤ → Prop}
    {label : Tips p → Bool} {extra : Tips p → Tips p → ℤ → Prop}
    (conn : G.Connected) (convex : ParityConvex A) :
    (∃ h, Threshold.Heights n (seed 0) label (cap G tip u v A label extra) h) ↔
      ∃ h, FiniteGood G tip u v seed A h ∧
        (∀ i, PNP2647.odd (h i) = label i) ∧ ∀ i j, extra i j (h j-h i) :=
  exists_congr fun _ => heights_iff_finite conn convex

end PNP2725

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace BoxBank

open Threshold

variable {I : Type} {B N : ℕ}

noncomputable def nonArc (rail : I→Bool→BitFn N) (bound : I→I→ℤ→BitFn N)
    (a b : Vertex I B) : BitFn N := by
  classical
  let f := bound b.1 a.1 (num a.2-num b.2+1)
  exact if a.1=b.1 ∧ b.2.val≤a.2.val then fun _ => false
    else if a.1=b.1 ∧ b.2.val=a.2.val+1 then
      fun x => rail a.1 (decide (num a.2 % 2=1)) x && f x
    else f

private theorem mod_bit_iff (z : ℤ) (b : Bool) : b=decide (z % 2=1) ↔ z % 2=bit b := by
  cases b <;> simp [bit]

theorem nonArc_spec {rail : I→Bool→BitFn N} {bound : I→I→ℤ→BitFn N}
    {label : I→Bool} {cap : I→I→ℤ→Prop} {x : Fin N→Bool}
    (readRail : ∀ i b, rail i b x=true ↔ label i=b)
    (readBound : ∀ i j d, bound i j d x=true ↔ cap i j d)
    (a b : Vertex I B) : nonArc rail bound a b x=true ↔ ¬ Arc label cap a b := by
  classical
  by_cases down : a.1=b.1 ∧ b.2.val≤a.2.val
  · have e : Arc label cap a b := Or.inl ⟨down.1,Or.inl down.2⟩
    simp [nonArc,down,e]
  by_cases up : a.1=b.1 ∧ b.2.val=a.2.val+1
  · rw [nonArc,ite_eq_right down,ite_eq_left up,Bool.and_eq_true,readRail,mod_bit_iff,readBound]
    unfold Arc
    tauto
  · rw [nonArc,ite_eq_right down,ite_eq_right up,readBound]
    unfold Arc
    tauto

noncomputable def readPair (anchor : I) (paths : Floyd.Wires (Vertex I B) N)
    (s : Vertex I B × Vertex I B) : BitFn N := by
  classical
  exact if Pass anchor s.1 ∧ Block anchor s.2 then paths s.1 s.2 else fun _ => true

noncomputable def boxFeasible [Fintype I] (B : ℕ) (anchor : I)
    (rail : I→Bool→BitFn N) (bound : I→I→ℤ→BitFn N) : BitFn N :=
  Bank.all (readPair anchor (Floyd.run (nonArc rail bound)
    (Finset.univ : Finset (Vertex I B)).toList))

theorem box_spec [Fintype I] (B : ℕ) (anchor : I) {rail : I→Bool→BitFn N}
    {bound : I→I→ℤ→BitFn N} {label : I→Bool} {cap : I→I→ℤ→Prop} {x : Fin N→Bool}
    (readRail : ∀ i b, rail i b x=true ↔ label i=b)
    (readBound : ∀ i j d, bound i j d x=true ↔ cap i j d)
    (weak : ∀ i j d e, d≤e → cap i j e → cap i j d) :
    boxFeasible B anchor rail bound x=true ↔ ∃ h, Heights B anchor label cap h := by
  classical
  let V := Vertex I B
  let piv := (Finset.univ : Finset V).toList
  have reach (a b : V) :
      Floyd.run (nonArc rail bound) piv a b x=true ↔ ¬ Relation.ReflTransGen (Arc label cap) a b := by
    have e := Floyd.run_correct (nonArc rail bound) x (Arc label cap) (nonArc_spec readRail readBound) piv a b
    have all : piv.toFinset=Finset.univ := by simp [piv]
    rw [all,Floyd.all (arc_refl label cap)] at e
    exact e
  rw [heights_iff_noPath B anchor label cap weak]
  change Bank.all (readPair anchor (Floyd.run (nonArc rail bound) piv)) x=true ↔ _
  rw [Bank.all_true]
  constructor
  · intro ready a b sa sb
    have ok := ready (a,b)
    rw [readPair,ite_eq_left ⟨sa,sb⟩] at ok
    exact (reach a b).mp ok
  · intro safe t
    by_cases pass : Pass anchor t.1 ∧ Block anchor t.2
    · rw [readPair,ite_eq_left pass]
      exact (reach _ _).mpr (safe _ _ pass.1 pass.2)
    · simp [readPair,pass]

def boxCost (m : ℕ) : ℕ := m*m + m*(m*m*2) + (m*m+1)

theorem buildBox [Fintype I] (B : ℕ) (anchor : I) (rail : I→Bool→BitFn N)
    (bound : I→I→ℤ→BitFn N) (C : Bank N)
    (zero : C.Wire (fun _ => false)) (one : C.Wire (fun _ => true))
    (rails : ∀ i b, C.Wire (rail i b))
    (caps : ∀ a b : Vertex I B, C.Wire (bound b.1 a.1 (num a.2-num b.2+1))) :
    C.Grow (boxCost (Fintype.card (Vertex I B))) (fun D => D.Wire (boxFeasible B anchor rail bound)) := by
  classical
  let V := Vertex I B
  let w : Floyd.Wires V N := nonArc rail bound
  obtain ⟨D,eD,cD,base⟩ := C.collect 1 (fun (s : V×V) E => E.Wire (w s.1 s.2))
    (fun e _ wire => wire.extend e) (by
      intro E e s
      unfold w nonArc
      split
      · exact (Bank.Grow.pure E (zero.extend e)).weaken (by omega) (fun _ h => h)
      · split
        · exact Bank.andWire ((rails s.1.1 _).extend e) ((caps s.1 s.2).extend e)
        · exact (Bank.Grow.pure E ((caps s.1 s.2).extend e)).weaken (by omega) (fun _ h => h))
  let piv := (Finset.univ : Finset V).toList
  obtain ⟨E,eE,cE,closed⟩ := D.buildRun w piv (fun a b => base (a,b))
  obtain ⟨F,eF,cF,result⟩ := E.andAll (readPair anchor (Floyd.run w piv)) (by
    intro s
    unfold readPair
    split
    · exact closed s.1 s.2
    · exact (one.extend eD).extend eE)
  have length : piv.length=Fintype.card V := by simp [piv]
  refine ⟨F,fun h => eF (eE (eD h)),?_,result⟩
  rw [length] at cE
  change F.gates.length ≤ C.gates.length + boxCost (Fintype.card V)
  dsimp only [V] at cD cE cF ⊢
  simp only [Fintype.card_prod,Nat.mul_one,boxCost] at cD cE cF ⊢
  omega

end BoxBank

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725.CapBank

open PNP2647 (odd)

variable {n p q K : ℕ}

abbrev Rails (p q K : ℕ) := Tips p → Bool → BitFn (InputCount q K)

def diffWire (rail : Rails p q K) (i j : Tips p) (b : Bool) : BitFn (InputCount q K) :=
  fun x => (rail i false x && rail j b x) || (rail i true x && rail j (!b) x)

theorem diff_spec {rail : Rails p q K} {label : Tips p→Bool} {x : Fin (InputCount q K)→Bool}
    (read : ∀ i b, rail i b x=true ↔ label i=b) (i j : Tips p) (b : Bool) :
    diffWire rail i j b x=true ↔ b=(label i != label j) := by
  simp only [diffWire,Bool.or_eq_true,Bool.and_eq_true,read]
  cases label i <;> cases label j <;> cases b <;> decide

theorem buildDiff {rail : Rails p q K} (C : Bank (InputCount q K))
    (rails : ∀ i b, C.Wire (rail i b)) (i j : Tips p) (b : Bool) :
    C.Grow 3 (fun D => D.Wire (diffWire rail i j b)) := by
  have left := Bank.andWire (rails i false) (rails j b)
  apply left.bind (b:=2)
  intro D eD first
  have right := Bank.andWire ((rails i true).extend eD) ((rails j (!b)).extend eD)
  exact right.bind (b:=1) fun _ e second => Bank.orWire (first.extend e) second

def delta {K : ℕ} (j : MenuIndex K) : ℤ := (j.val:ℤ)-(K:ℤ)

noncomputable def someDelta (rail : Rails p q K) (e : Fin q) (i j : Tips p)
    (keep : ℤ→Prop) : BitFn (InputCount q K) := by
  classical
  exact Bank.any fun t : MenuIndex K => if keep (delta t) then
    fun x => x (menuAddress e t) && diffWire rail i j (odd (delta t)) x
    else fun _ => false

theorem delta_spec {rail : Rails p q K} {label : Tips p→Bool} {x : Fin (InputCount q K)→Bool}
    (read : ∀ i b, rail i b x=true ↔ label i=b) (e : Fin q) (i j : Tips p) (keep : ℤ→Prop) :
    someDelta rail e i j keep x=true ↔
      ∃ d, odd d=(label i != label j) ∧ Allowed (menuOf x) e d ∧ keep d := by
  classical
  rw [someDelta,Bank.any_true]
  constructor
  · rintro ⟨t,found⟩
    by_cases h : keep (delta t)
    · rw [ite_eq_left h,Bool.and_eq_true,diff_spec read] at found
      exact ⟨delta t,found.2,⟨t,rfl,found.1⟩,h⟩
    · simp [h] at found
  · rintro ⟨d,par,⟨t,val,inMenu⟩,ok⟩
    change delta t=d at val
    refine ⟨t,?_⟩
    have yes : keep (delta t) := val ▸ ok
    rw [ite_eq_left yes,Bool.and_eq_true,diff_spec read,val]
    exact ⟨inMenu,par⟩

def deltaCost (K : ℕ) : ℕ := (2*K+1)*4+(2*K+2)

theorem buildDelta {rail : Rails p q K} (C : Bank (InputCount q K))
    (inputs : (Bank.empty (InputCount q K)).Ext C) (zero : C.Wire (fun _ => false))
    (rails : ∀ i b, C.Wire (rail i b)) (e : Fin q) (i j : Tips p) (keep : ℤ→Prop) :
    C.Grow (deltaCost K) (fun D => D.Wire (someDelta rail e i j keep)) := by
  classical
  unfold someDelta
  let term (t : MenuIndex K) : BitFn (InputCount q K) := if keep (delta t) then
    fun x => x (menuAddress e t) && diffWire rail i j (odd (delta t)) x else fun _ => false
  have g := C.collect 4 (fun t D => D.Wire (term t))
    (fun e _ w => w.extend e) (by
      intro D ext t
      unfold term
      split
      · have d := buildDiff D (fun i b => (rails i b).extend ext) i j (odd (delta t))
        exact d.bind (b:=1) (fun _ eD w =>
          Bank.andWire (Bank.literal (fun h => eD (ext (inputs h))) (menuAddress e t)) w)
      · exact (Bank.Grow.pure D (zero.extend ext)).weaken (by omega) (fun _ w => w))
  have final := g.bind (b:=Fintype.card (MenuIndex K)+1) (fun D _ ready => D.orAll term ready)
  simpa only [Fintype.card_fin,deltaCost,show 2*K+1+1 = 2*K+2 by omega] using final

noncomputable def direction (flag : Prop) [Decidable flag] (f : BitFn (InputCount q K)) :
    BitFn (InputCount q K) :=
  if flag then f else fun _ => true

noncomputable def wallWire (rail : Rails p q K) (u v : Fin q→Tips p) (i j : Tips p)
    (d : ℤ) (e : Fin q) : BitFn (InputCount q K) :=
  fun x => direction (u e=i ∧ v e=j) (someDelta rail e i j (fun δ => d≤δ)) x &&
    direction (u e=j ∧ v e=i) (someDelta rail e i j (fun δ => d ≤ -δ)) x

theorem direction_spec (flag : Prop) [Decidable flag] (f : BitFn (InputCount q K))
    (x : Fin (InputCount q K)→Bool) : direction flag f x=true ↔ (flag → f x=true) := by
  by_cases h : flag <;> simp [direction,h]

theorem wall_spec {rail : Rails p q K} {label : Tips p→Bool} {x : Fin (InputCount q K)→Bool}
    (read : ∀ i b, rail i b x=true ↔ label i=b) (u v : Fin q→Tips p) (i j : Tips p)
    (d : ℤ) (e : Fin q) :
    wallWire rail u v i j d e x=true ↔
      ((u e=i ∧ v e=j) → ∃ δ, odd δ=(label i != label j) ∧ Allowed (menuOf x) e δ ∧ d≤δ) ∧
      ((u e=j ∧ v e=i) → ∃ δ, odd δ=(label i != label j) ∧ Allowed (menuOf x) e δ ∧ d≤ -δ) := by
  simp only [wallWire,Bool.and_eq_true,direction_spec,delta_spec read]

theorem buildDirection {rail : Rails p q K} (C : Bank (InputCount q K))
    (inputs : (Bank.empty (InputCount q K)).Ext C) (zero : C.Wire (fun _ => false))
    (one : C.Wire (fun _ => true)) (rails : ∀ i b, C.Wire (rail i b))
    (e : Fin q) (i j : Tips p) (keep : ℤ→Prop) (flag : Prop) [Decidable flag] :
    C.Grow (deltaCost K) (fun D => D.Wire (direction flag (someDelta rail e i j keep))) := by
  unfold direction
  split
  · exact buildDelta C inputs zero rails e i j keep
  · exact (Bank.Grow.pure C one).weaken (Nat.zero_le _) (fun _ w => w)

theorem buildWall {rail : Rails p q K} (C : Bank (InputCount q K))
    (inputs : (Bank.empty (InputCount q K)).Ext C) (zero : C.Wire (fun _ => false))
    (one : C.Wire (fun _ => true)) (rails : ∀ i b, C.Wire (rail i b))
    (u v : Fin q→Tips p) (i j : Tips p) (d : ℤ) (e : Fin q) :
    C.Grow (2*deltaCost K+1) (fun D => D.Wire (wallWire rail u v i j d e)) := by
  have forward := buildDirection C inputs zero one rails e i j (fun δ => d≤δ) (u e=i ∧ v e=j)
  have both := forward.bind (b:=deltaCost K+1) (by
    intro D eD first
    have backward := buildDirection D (fun h => eD (inputs h)) (zero.extend eD) (one.extend eD)
      (fun i b => (rails i b).extend eD) e i j (fun δ => d≤ -δ) (u e=j ∧ v e=i)
    exact backward.bind (b:=1) (fun _ ex second => Bank.andWire (first.extend ex) second))
  have cost : deltaCost K+(deltaCost K+1)=2*deltaCost K+1 := by omega
  rw [cost] at both
  exact both

noncomputable def capWire (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (rail : Rails p q K) (extra : Tips p→Tips p→ℤ→Prop) (i j : Tips p) (d : ℤ) :
    BitFn (InputCount q K) := by
  classical
  exact if 6*d≤(G.dist (tip i) (tip j):ℤ) ∧ extra i j d then
    Bank.all (wallWire rail u v i j d) else fun _ => false

theorem cap_spec {rail : Rails p q K} {label : Tips p→Bool} {x : Fin (InputCount q K)→Bool}
    (read : ∀ i b, rail i b x=true ↔ label i=b) (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n)
    (u v : Fin q→Tips p) (extra : Tips p→Tips p→ℤ→Prop) (i j : Tips p) (d : ℤ) :
    capWire G tip u v rail extra i j d x=true ↔
      cap G tip u v (Allowed (menuOf x)) label extra i j d := by
  classical
  by_cases h : 6*d≤(G.dist (tip i) (tip j):ℤ) ∧ extra i j d
  · rw [capWire,ite_eq_left h,Bank.all_true]
    simp only [wall_spec read]
    constructor
    · intro all
      exact ⟨h.1,h.2,fun e he₁ he₂ => (all e).1 ⟨he₁,he₂⟩,
        fun e he₁ he₂ => (all e).2 ⟨he₁,he₂⟩⟩
    · intro ok e
      exact ⟨fun h => ok.2.2.1 e h.1 h.2,fun h => ok.2.2.2 e h.1 h.2⟩
  · rw [capWire,ite_eq_right h]
    exact ⟨fun dead => by contradiction,fun ok => (h ⟨ok.1,ok.2.1⟩).elim⟩

def capCost (q K : ℕ) : ℕ := q*(2*deltaCost K+1)+(q+1)

theorem buildCap {rail : Rails p q K} (C : Bank (InputCount q K))
    (inputs : (Bank.empty (InputCount q K)).Ext C) (zero : C.Wire (fun _ => false))
    (one : C.Wire (fun _ => true)) (rails : ∀ i b, C.Wire (rail i b))
    (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (extra : Tips p→Tips p→ℤ→Prop) (i j : Tips p) (d : ℤ) :
    C.Grow (capCost q K) (fun D => D.Wire (capWire G tip u v rail extra i j d)) := by
  classical
  unfold capWire
  split
  · let f := wallWire rail u v i j d
    have g := C.collect (2*deltaCost K+1) (fun e D => D.Wire (f e))
      (fun e _ w => w.extend e) (fun D ex e =>
        buildWall D (fun h => ex (inputs h)) (zero.extend ex) (one.extend ex)
          (fun i b => (rails i b).extend ex) u v i j d e)
    simpa only [Fintype.card_fin,capCost] using
      (g.bind (b:=Fintype.card (Fin q)+1) (fun D _ ready => D.andAll f ready))
  · exact (Bank.Grow.pure C zero).weaken (Nat.zero_le _) (fun _ w => w)

end PNP2725.CapBank

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725.Goal

open PNP2647 (odd)

variable {n p q K r : ℕ}

abbrev Query (p n : ℕ) := Option (Tips p × Tips p × Fin (2*n+1))

def QueryHolds (query : Query p n) (h : Tips p→ℤ) : Prop :=
  match query with
  | none => True
  | some (a,b,w) => h b-h a = (w.val:ℤ)-n

def queryUpper (query : Query p n) (i j : Tips p) (d : ℤ) : Prop :=
  match query with
  | none => True
  | some (a,b,w) =>
    ((i=a ∧ j=b) → d≤(w.val:ℤ)-n) ∧ ((i=b ∧ j=a) → d≤-((w.val:ℤ)-n))

theorem query_weaken (query : Query p n) :
    ∀ i j x y, x≤y → queryUpper query i j y → queryUpper query i j x := by
  rcases query with _|⟨a,b,w⟩
  · intro i j x y le _
    trivial
  · intro i j x y le good
    exact ⟨fun e => le.trans (good.1 e),fun e => le.trans (good.2 e)⟩

theorem query_spec (query : Query p n) (h : Tips p→ℤ) :
    (∀ i j, queryUpper query i j (h j-h i)) ↔ QueryHolds query h := by
  rcases query with _|⟨a,b,w⟩
  · simp only [queryUpper,QueryHolds,implies_true]
  · constructor
    · intro fits
      have high := (fits a b).1 ⟨rfl,rfl⟩
      have low := (fits b a).2 ⟨rfl,rfl⟩
      change h b-h a = (w.val:ℤ)-n
      omega
    · intro e i j
      change h b-h a = (w.val:ℤ)-n at e
      refine ⟨?_,?_⟩
      · rintro ⟨rfl,rfl⟩
        exact e.le
      · rintro ⟨rfl,rfl⟩
        omega

noncomputable def guessBit (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (seed : Fin (r+1)→Tips p) (guess : Guess r) (query : Query p n) :
    BitFn (InputCount q K) :=
  let rail := parityRail G tip u v seed guess
  let bounds := CapBank.capWire G tip u v rail (queryUpper query)
  fun x => parityReady G tip u v seed guess x &&
    BoxBank.boxFeasible n (seed 0) rail bounds x

theorem guess_spec {G : SimpleGraph (Fin n)} {tip : Tips p→Fin n} {u v : Fin q→Tips p}
    {seed : Fin (r+1)→Tips p} {x : Fin (InputCount q K)→Bool} (connected : G.Connected)
    (coverage : Covered G tip u v seed (Allowed (menuOf x))) (convex : ParityConvex (Allowed (menuOf x)))
    (query : Query p n) :
    (Bank.any (fun guess : Guess r => guessBit G tip u v seed guess query)) x=true ↔
      ∃ h, FiniteGood G tip u v seed (Allowed (menuOf x)) h ∧ QueryHolds query h := by
  let A := Allowed (menuOf x)
  rw [Bank.any_true]
  have validResult (guess : Guess r) (label : Tips p→Bool)
      (valid : ParityGraph.Sat (ParityEq G tip u v seed guess A)
        (ParityNe u v seed guess A) label) (root : label (seed 0)=false) :
      BoxBank.boxFeasible n (seed 0) (parityRail G tip u v seed guess)
        (CapBank.capWire G tip u v (parityRail G tip u v seed guess) (queryUpper query)) x=true ↔
      ∃ h, FiniteGood G tip u v seed A h ∧
        (∀ i, odd (h i)=label i) ∧ QueryHolds query h := by
    have rail := parityRail_spec G tip u v seed guess x coverage valid root
    have bound := CapBank.cap_spec rail G tip u v (queryUpper query)
    rw [BoxBank.box_spec n (seed 0) rail bound
      (cap_weaken G tip u v A label (queryUpper query) (query_weaken query))]
    rw [exists_heights_iff_finite connected convex]
    simp only [query_spec,A]
  constructor
  · rintro ⟨guess,found⟩
    simp only [guessBit,Bool.and_eq_true] at found
    have consistent := (parityReady_spec G tip u v seed guess x).mp found.1
    obtain ⟨label,valid,root⟩ :=
      rooted_sat parityEq_sym parityNe_sym consistent (seed 0)
    obtain ⟨h,good,_,queryOk⟩ := (validResult guess label valid root).mp found.2
    exact ⟨h,good,queryOk⟩
  · rintro ⟨h,good,queryOk⟩
    obtain ⟨guess,matchSeed⟩ := parity_guessed h seed good.1
    let label := fun i => odd (h i)
    have valid := finite_sat good matchSeed
    have root : label (seed 0)=false := by simp [label,good.1,odd]
    have consistent := (ParityGraph.sat_iff parityEq_sym parityNe_sym).mp ⟨label,valid⟩
    have ready := (parityReady_spec G tip u v seed guess x).mpr consistent
    have result := (validResult guess label valid root).mpr ⟨h,good,fun _ => rfl,queryOk⟩
    refine ⟨guess,?_⟩
    simpa only [guessBit,Bool.and_eq_true] using And.intro ready result

def queryCost (n p q K : ℕ) : ℕ :=
  let m := (p+1)*(2*n+2)
  m*m*CapBank.capCost q K + BoxBank.boxCost m + 1

theorem buildQuery (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (seed : Fin (r+1)→Tips p) (guess : Guess r) (query : Query p n)
    (C : Bank (InputCount q K)) (inputs : (Bank.empty (InputCount q K)).Ext C)
    (zero : C.Wire (fun _ => false)) (one : C.Wire (fun _ => true))
    (ready : C.Wire (parityReady G tip u v seed guess))
    (rails : ∀ i b, C.Wire (parityRail G tip u v seed guess i b)) :
    C.Grow (queryCost n p q K) (fun D => D.Wire (guessBit G tip u v seed guess query)) := by
  classical
  let V := Threshold.Vertex (Tips p) n
  let rail := parityRail (K:=K) G tip u v seed guess
  let bounds := CapBank.capWire G tip u v rail (queryUpper query)
  let wire (a b : V) := bounds b.1 a.1 (Threshold.num a.2-Threshold.num b.2+1)
  obtain ⟨D,eD,cD,capWires⟩ := C.collect (CapBank.capCost q K)
    (fun (s : V×V) E => E.Wire (wire s.1 s.2))
    (fun e _ w => w.extend e) (fun E ext s =>
      CapBank.buildCap E (fun h => ext (inputs h)) (zero.extend ext) (one.extend ext)
        (fun i b => (rails i b).extend ext) G tip u v (queryUpper query) s.2.1 s.1.1
        (Threshold.num s.1.2-Threshold.num s.2.2+1))
  obtain ⟨E,eE,cE,feasible⟩ := BoxBank.buildBox n (seed 0) rail bounds D
    (zero.extend eD) (one.extend eD) (fun i b => (rails i b).extend eD) (fun a b => capWires (a,b))
  obtain ⟨F,eF,cF,result⟩ := Bank.andWire ((ready.extend eD).extend eE) feasible
  refine ⟨F,fun h => eF (eE (eD h)),?_,result⟩
  dsimp only [V] at cD
  simp only [Fintype.card_prod,Fintype.card_fin] at cD cE
  simp only [queryCost]
  omega

def guessCost (n p q K : ℕ) : ℕ := parityCost p q K + Fintype.card (Query p n)*queryCost n p q K

theorem buildGuess (G : SimpleGraph (Fin n)) (tip : Tips p→Fin n) (u v : Fin q→Tips p)
    (seed : Fin (r+1)→Tips p) (guess : Guess r) (C : Bank (InputCount q K))
    (inputs : (Bank.empty (InputCount q K)).Ext C) (zero : C.Wire (fun _ => false))
    (one : C.Wire (fun _ => true)) :
    C.Grow (guessCost n p q K) (fun D => ∀ query, D.Wire (guessBit G tip u v seed guess query)) := by
  have allRails := buildParity G tip u v seed guess C inputs zero one
  exact allRails.bind (b:=Fintype.card (Query p n)*queryCost n p q K) (by
    intro D ext ready
    exact D.collect (queryCost n p q K) (fun query E => E.Wire (guessBit G tip u v seed guess query))
      (fun e _ w => w.extend e) (fun E e query =>
        buildQuery G tip u v seed guess query E (fun h => e (ext (inputs h)))
          ((zero.extend ext).extend e) ((one.extend ext).extend e) (ready.1.extend e)
          (fun i b => (ready.2 i b).extend e)))

end PNP2725.Goal

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725.Top
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Output (p n : ℕ) := Option (Tips p × Tips p × Fin (2*n+1))

def Interpret {p n : ℕ} (query : Output p n) (h : Tips p → ℤ) : Prop :=
  match query with
  | none => True
  | some (i,j,w) => h j-h i=(w.val:ℤ)-n

variable {n p q K r : ℕ}

abbrev Branches (n p q K r : ℕ) := Guess r → Output p n → BitFn (InputCount q K)

noncomputable def result (f : Branches n p q K r) (k : Output p n) : BitFn (InputCount q K) :=
  Bank.any fun g => f g k

def HasBranches (f : Branches n p q K r) (cost : ℕ) : Prop :=
  ∀ g B, (Bank.empty (InputCount q K)).Ext B →
    B.Wire (fun _ => false) → B.Wire (fun _ => true) →
    B.Grow cost (fun E => ∀ k, E.Wire (f g k))

def totalCost (n p r branch : ℕ) : ℕ :=
  2 + Fintype.card (Guess r)*branch + Fintype.card (Output p n)*(Fintype.card (Guess r)+1)

theorem buildAll {f : Branches n p q K r} {cost : ℕ} (oneBranch : HasBranches f cost) :
    (Bank.empty (InputCount q K)).Grow (totalCost n p r cost)
      (fun D => ∀ k, D.Wire (result f k)) := by
  classical
  let J := Bank.empty (InputCount q K)
  have both := (J.constant false).bind (b:=1)
    (q:=fun D => D.Wire (fun _ => false) ∧ D.Wire (fun _ => true)) (by
    intro D _ h
    obtain ⟨E,eE,cE,t⟩ := D.constant true
    exact ⟨E,eE,cE,h.extend eE,t⟩)
  have casesG := both.bind (b:=Fintype.card (Guess r)*cost)
    (q:=fun D => ∀ g k, D.Wire (f g k)) (by
    intro D eD ⟨z,t⟩
    exact D.collect cost (fun g E => ∀ k, E.Wire (f g k))
      (fun ext _ out k => (out k).extend ext) (by
        intro E ext g
        exact oneBranch g E (fun h => ext (eD h)) (z.extend ext) (t.extend ext)))
  have all := casesG.bind (b:=Fintype.card (Output p n)*(Fintype.card (Guess r)+1))
    (q:=fun D => ∀ k, D.Wire (result f k)) (by
    intro D _ outputs
    exact D.collect (Fintype.card (Guess r)+1)
      (fun k E => E.Wire (result f k))
      (fun ext _ h => h.extend ext) (by
        intro E ext k
        exact E.orAll (fun g => f g k) (fun g => (outputs g k).extend ext)))
  exact all

theorem total_bound (n p r c T : ℕ) (base : c+2*Fintype.card (Output p n)+2 ≤ T) :
    totalCost n p r c ≤ 2^r*T := by
  have count : Fintype.card (Guess r)=2^r := by simp [Guess]
  have positive : 1≤2^r := Nat.pow_pos (by decide)
  have extra : Fintype.card (Guess r)+1≤2^r+2^r := by rw [count]; omega
  unfold totalCost
  rw [count]
  have constants : 2≤2^r*2 := by simpa using Nat.mul_le_mul_right 2 positive
  calc
    2 + 2^r*c + Fintype.card (Output p n)*(2^r+1) ≤
        2^r*2 + 2^r*c + Fintype.card (Output p n)*(2^r+2^r) :=
      Nat.add_le_add (Nat.add_le_add_right constants _) (Nat.mul_le_mul_left _ (by simpa [count] using extra))
    _ = 2^r*(c+2*Fintype.card (Output p n)+2) := by ring
    _ ≤ 2^r*T := Nat.mul_le_mul_left _ base

theorem exportExact (n p q K r : ℕ) (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (tip : Tips p → Fin n) (u v : Fin q → Tips p) (seed : Fin (r+1) → Tips p)
    (connected : G.Connected) (bip : ∀ a b, G.Adj a b → side a ≠ side b)
    (tipSide : ∀ i, side (tip i)=false)
    (f : Branches n p q K r) (cost : ℕ) (oneBranch : HasBranches f cost)
    (meaning : ∀ (x : Fin (InputCount q K) → Bool),
      Covered G tip u v seed (Allowed (menuOf x)) → ParityConvex (Allowed (menuOf x)) →
      ∀ k, result f k x=true ↔
        ∃ h, FiniteGood G tip u v seed (Allowed (menuOf x)) h ∧ Interpret k h)
    (budget : cost+2*Fintype.card (Output p n)+2 ≤ (32*(n+p+q+K+2))^12) :
    let inputs := q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Tips p → Tips p → Fin (2*n+1) → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 2^r*(32*(n+p+q+K+2))^12 ∧ C.output < inputs+C.size ∧
      (∀ i j w, out i j w < inputs+C.size) ∧
      ∀ menu : Fin q → MenuIndex K → Bool,
        let bits := (List.ofFn (fun e => List.ofFn (menu e))).flatten ++ [false,true]
        let A := fun (e : Fin q) (x : Int) => ∃ j : MenuIndex K, (j.val : Int)-K = x ∧ menu e j = true
        let link := fun i j : Tips p =>
          G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)) ∧
            ∀ x y, A e x → A e y → x % 2 = y % 2
        (∀ i, ∃ k, Relation.ReflTransGen link (seed k) i) →
        (∀ e x y z, A e x → A e z → x % 2 = y % 2 → y % 2 = z % 2 → x ≤ y → y ≤ z → A e y) →
        let good := fun (h : Tips p → Int) =>
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            (∀ a, H a % 3 = ((f a).val : Int)) ∧
            (∀ a a', G.Adj a a' → |H a - H a'| = 1) ∧
            (∀ i, H (tip i) = 6*h i) ∧ h (seed 0) = 0 ∧
            ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ A e (h (v e)-h (u e))
        ((C.wires bits).getD C.output false = true ↔ ∃ h, good h) ∧
        ∀ i j w, ((C.wires bits).getD (out i j w) false = true ↔
          ∃ h, good h ∧ h j - h i = (w.val : Int)-n) := by
  classical
  obtain ⟨D,_,length,outputs⟩ := buildAll oneBranch
  choose depth addr bound _ evaluate using outputs
  refine ⟨⟨D.gates,addr none⟩,fun i j w => addr (some (i,j,w)),D.mono,D.back,?_,
    bound none,fun i j w => bound (some (i,j,w)),?_⟩
  · exact (by simpa [Bank.empty] using length : D.gates.length ≤ totalCost n p r cost).trans
      (total_bound n p r cost _ budget)
  · intro menu bits A link covered convex good
    have bitsEq : bits=List.ofFn (packMenu menu) := (packMenu_list menu).symm
    rw [bitsEq]
    have coverage : Covered G tip u v seed (Allowed (menuOf (packMenu menu))) := by
      rw [packMenu_menu]
      exact covered
    have convexity : ParityConvex (Allowed (menuOf (packMenu menu))) := by
      rw [packMenu_menu]
      exact convex
    have reduction (h : Tips p→ ℤ) : good h ↔
        FiniteGood G tip u v seed (Allowed (menuOf (packMenu menu))) h := by
      rw [packMenu_menu]
      exact good_iff_finite connected bip tipSide
    constructor
    · change D.val (addr none) (packMenu menu)=true ↔ _
      rw [evaluate,meaning _ coverage convexity]
      simp only [Interpret,and_true,reduction]
    · intro i j w
      change D.val (addr (some (i,j,w))) (packMenu menu)=true ↔ _
      rw [evaluate,meaning _ coverage convexity]
      simp only [Interpret,reduction]

end PNP2725.Top

end PEqualNP.Outside.L_lib_2725

namespace PEqualNP.Outside.L_lib_2725

namespace PNP2725.Top

theorem numericBudget (n p q K : ℕ) :
    let m := (p+1)*(2*n+2)
    let cap := q*(2*((2*K+1)*4+(2*K+2))+1)+(q+1)
    let box := m*m+m*(m*m*2)+(m*m+1)
    let Q := Fintype.card (Output p n)
    parityCost p q K+Q*(m*m*cap+box+1)+2*Q+2 ≤ (32*(n+p+q+K+2))^12 := by
  dsimp only
  let S := n+p+q+K+2
  have hS : 2≤S := by omega
  have Spos : 0<S := by omega
  have powUp {x y : ℕ} (h : x≤y) : S^x≤S^y :=
    Nat.pow_le_pow_right (by omega) h
  have one3 : 1≤S^3 := Nat.pow_pos Spos
  have one6 : 1≤S^6 := Nat.pow_pos Spos
  have h2 : S^2≤S^3 := powUp (by decide)
  have h4 : S^4≤S^6 := powUp (by decide)
  have h3 : S^3≤S^9 := powUp (by decide)
  have h9 : S^9≤S^12 := powUp (by decide)
  have p1 : p+1≤S := by omega
  have p2 : p+2≤S := by omega
  have q1 : q+1≤S := by omega
  have q0 : q≤S := by omega
  have n1 : 2*n+1≤2*S := by omega
  have n2 : 2*n+2≤2*S := by omega
  have menu : Fintype.card (MenuIndex K)+1≤2*S := by
    simp only [MenuIndex,Fintype.card_fin]
    omega
  have lines : Fintype.card (Fin q×Bool)≤2*S := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  have ports : Fintype.card (Port p)≤2*S := by
    simp only [Port,Tips,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  have pairs : Fintype.card (Port p×Port p)≤(2*S)*(2*S) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul ports ports
  have parity : parityCost p q K≤32*S^3 := by
    unfold parityCost
    calc
      _ ≤ (2*S)*(2*S)+((2*S)*(2*S))*S+(2*S)*(((2*S)*(2*S))*2)+S :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul lines menu)
          (Nat.mul_le_mul pairs q1)) (Nat.mul_le_mul ports (Nat.mul_le_mul_right 2 pairs))) p2
      _ = 4*S^2+20*S^3+S := by generalize S = t; ring
      _ ≤ 32*S^3 := by
        have sx : S≤S^3 := by simpa only [pow_one] using (powUp (x:=1) (y:=3) (by decide))
        omega
  have qCount : Fintype.card (Output p n)≤3*S^3 := by
    simp only [Output,Tips,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    calc
      _ ≤ S*(S*(2*S))+1 := Nat.add_le_add_right (Nat.mul_le_mul p1 (Nat.mul_le_mul p1 n1)) 1
      _ = 2*S^3+1 := by generalize S = t; ring
      _ ≤ 3*S^3 := by omega
  let M := (p+1)*(2*n+2)
  have mSize : M≤2*S^2 := by
    calc
      _ ≤ S*(2*S) := Nat.mul_le_mul p1 n2
      _ = 2*S^2 := by generalize S = t; ring
  let C := q*(2*((2*K+1)*4+(2*K+2))+1)+(q+1)
  have cSize : C≤22*S^2 := by
    have inner : 2*((2*K+1)*4+(2*K+2))+1≤21*S := by omega
    have sx : S≤S^2 := by simpa only [pow_one] using (powUp (x:=1) (y:=2) (by decide))
    calc
      _ ≤ S*(21*S)+S := Nat.add_le_add (Nat.mul_le_mul q0 inner) q1
      _ = 21*S^2+S := by generalize S = t; ring
      _ ≤ 22*S^2 := by omega
  have perQuery : M*M*C + (M*M+M*(M*M*2)+(M*M+1))+1≤128*S^6 := by
    have pair := Nat.mul_le_mul mSize mSize
    calc
      _ ≤ (2*S^2)*(2*S^2)*(22*S^2)+
          ((2*S^2)*(2*S^2)+(2*S^2)*((2*S^2)*(2*S^2)*2)+((2*S^2)*(2*S^2)+1))+1 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul pair cSize)
          (Nat.add_le_add (Nat.add_le_add pair (Nat.mul_le_mul mSize (Nat.mul_le_mul_right 2 pair)))
            (Nat.add_le_add_right pair 1))) 1
      _ = 104*S^6+8*S^4+2 := by generalize S = t; ring
      _ ≤ 128*S^6 := by omega
  change parityCost p q K + Fintype.card (Output p n)*
      (M*M*C+(M*M+M*(M*M*2)+(M*M+1))+1) + 2*Fintype.card (Output p n)+2 ≤ (32*S)^12
  calc
    _ ≤ 32*S^3+(3*S^3)*(128*S^6)+2*(3*S^3)+2 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add parity (Nat.mul_le_mul qCount perQuery))
        (Nat.mul_le_mul_left 2 qCount)) 2
    _ = 384*S^9+38*S^3+2 := by generalize S = t; ring
    _ ≤ 512*S^9 := by omega
    _ ≤ 32^12*S^12 := Nat.mul_le_mul (by decide) h9
    _ = (32*S)^12 := (mul_pow 32 S 12).symm

end PNP2725.Top

end PEqualNP.Outside.L_lib_2725

open PEqualNP.Outside.L_lib_2725

theorem PEqualNP.Outside.L_lib_2725 : (∀ n p q K r : Nat, let P := Fin (p+1)
  let J := Fin (2*K+1)
  let W := Fin (2*n+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (seed : Fin (r+1) → P),
    G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) → (∀ i, side (tip i) = false) →
    let inputs := q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : P → P → W → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 2^r*(32*(n+p+q+K+2))^12 ∧ C.output < inputs+C.size ∧
      (∀ i j w, out i j w < inputs+C.size) ∧
      ∀ menu : Fin q → J → Bool,
        let bits := (List.ofFn (fun e => List.ofFn (menu e))).flatten ++ [false,true]
        let A := fun (e : Fin q) (x : Int) => ∃ j : J, (j.val : Int)-K = x ∧ menu e j = true
        let link := fun i j : P =>
          G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e=i ∧ v e=j) ∨ (u e=j ∧ v e=i)) ∧
            ∀ x y, A e x → A e y → x % 2 = y % 2
        (∀ i, ∃ k, Relation.ReflTransGen link (seed k) i) →
        (∀ e x y z, A e x → A e z → x % 2 = y % 2 → y % 2 = z % 2 → x ≤ y → y ≤ z → A e y) →
        let good := fun (h : P → Int) =>
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            (∀ a, H a % 3 = ((f a).val : Int)) ∧
            (∀ a a', G.Adj a a' → |H a - H a'| = 1) ∧
            (∀ i, H (tip i) = 6*h i) ∧ h (seed 0) = 0 ∧
            ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ A e (h (v e)-h (u e))
        ((C.wires bits).getD C.output false = true ↔ ∃ h, good h) ∧
        ∀ i j w, ((C.wires bits).getD (out i j w) false = true ↔
          ∃ h, good h ∧ h j - h i = (w.val : Int)-n)) := by
  intro n p q K r P J W G side tip u v seed connected bip tipSide
  exact PNP2725.Top.exportExact n p q K r G side tip u v seed connected bip tipSide
    (PNP2725.Goal.guessBit G tip u v seed) (PNP2725.Goal.guessCost n p q K)
    (fun g D inputs zero one => PNP2725.Goal.buildGuess G tip u v seed g D inputs zero one)
    (by
      intro x coverage convex k
      have same (h : Fin (p+1) → Int) :
          PNP2725.Goal.QueryHolds k h ↔ PNP2725.Top.Interpret k h := by
        rcases k with _ | ⟨i,j,w⟩ <;> rfl
      simpa only [PNP2725.Top.result,← same] using
        PNP2725.Goal.guess_spec connected coverage convex k)
    (PNP2725.Top.numericBudget n p q K)


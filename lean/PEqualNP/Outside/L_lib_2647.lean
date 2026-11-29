import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

namespace PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

open PEqualNP.Outside.L_lib_2647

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

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

variable {n q : ℕ}

def HeightExtension (G : SimpleGraph (Fin n)) (side : Fin n→Bool) : Prop :=
  ∀ (pin : Fin n→Prop) (fixed : Fin n→ℤ),
    (∀ a, pin a → fixed a % 2 = (side a).toNat) →
    (∀ a b, pin a → pin b → fixed b-fixed a ≤ (G.dist a b:ℤ)) →
    ∃ H : Fin n→ℤ, (∀ a, pin a → H a=fixed a) ∧ (∀ a b, G.Adj a b → |H a-H b|=1)

def labelWeight (u v : Fin q→Fin n) (label : Fin n→Bool) (e : Fin q) : ℤ :=
  ((label (v e)).toNat:ℤ)-(label (u e)).toNat

theorem weights_eq_of_label_eq {u v : Fin q→Fin n} {label : Fin n→Bool} {e : Fin q}
    (eq : label (u e)=label (v e)) : labelWeight u v label e=0 := by
  simp [labelWeight,eq]

theorem weights_unit_of_label_ne {u v : Fin q→Fin n} {label : Fin n→Bool} {e : Fin q}
    (ne : label (u e)≠label (v e)) :
    labelWeight u v label e=1 ∨ labelWeight u v label e=-1 := by
  cases l : label (u e) <;> cases r : label (v e) <;> simp [l,r] at ne
  · simp [labelWeight,l,r]
  · simp [labelWeight,l,r]

theorem good_of_labels {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool} {label : Fin n→Bool}
    (extension : HeightExtension G side)
    (ends : ∀ e, side (u e)=false ∧ side (v e)=false)
    (legal : Labels G side u v free zero unit label) :
    Good G side u v free zero unit (labelWeight u v label) := by
  let fixed (a : Fin n) : ℤ := 6*(label a).toNat
  have parity (a : Fin n) (pin : Pin side u v free a) : fixed a % 2 = (side a).toNat := by
    simp only [pin_side ends pin,Bool.toNat_false,Nat.cast_zero,fixed]
    omega
  have bound (a b : Fin n) (pa : Pin side u v free a) (pb : Pin side u v free b) :
      fixed b-fixed a≤ (G.dist a b:ℤ) := by
    by_cases near : G.dist a b<6
    · rw [show fixed b=fixed a by simp only [fixed,legal.1 a b pa pb near]]
      simp
    · have large : (6:ℤ)≤ (G.dist a b:ℤ) := by omega
      cases va : label a <;> cases vb : label b
      all_goals
        simp only [fixed,va,vb,Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one]
        omega
  obtain ⟨H,onPins,edges⟩ := extension (Pin side u v free) fixed parity bound
  have pinnedColor (a : Fin n) (pa : Pin side u v free a) : color (H a)=0 := by
    apply color_zero
    rw [onPins a pa]
    dsimp [fixed]
    omega
  refine ⟨H,fun a => color (H a),fun _ => 1,fun a => (color_val _).symm,edges,?_,?_⟩
  · intro a sa fa
    exact pinnedColor a (Or.inr ⟨sa,fa⟩)
  · intro e
    have pu := pinned_left side u v free e
    have pv := pinned_right side u v free e
    have cu := pinnedColor (u e) pu
    have cv := pinnedColor (v e) pv
    refine ⟨cu,cv,?_,?_,?_,?_⟩
    · change (1:Fin 3)≠color (H (u e))
      rw [cu]
      decide
    · change (1:Fin 3)≠color (H (v e))
      rw [cv]
      decide
    · rw [onPins _ pu,onPins _ pv]
      dsimp [fixed,labelWeight]
      ring
    · rcases legal.2 e with ⟨z,eq⟩|⟨s,ne⟩
      · exact Or.inl ⟨z,weights_eq_of_label_eq eq⟩
      · refine Or.inr ⟨s,?_⟩
        rcases weights_unit_of_label_ne ne with h|h <;> simp [h]

theorem good_exists_iff {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool}
    (extension : HeightExtension G side) (conn : G.Connected)
    (flip : ∀ a b, G.Adj a b → side a≠side b)
    (ends : ∀ e, side (u e)=false ∧ side (v e)=false) :
    (∃ w, Good G side u v free zero unit w) ↔ ∃ label, Labels G side u v free zero unit label := by
  constructor
  · rintro ⟨w,good⟩
    obtain ⟨label,ok,_⟩ := labels_of_good conn flip ends good
    exact ⟨label,ok⟩
  · rintro ⟨label,ok⟩
    exact ⟨labelWeight u v label,good_of_labels extension ends ok⟩

def queryParity (z : Fin 3) : Bool := decide (z.val≠1)

def QueryMatch (u v : Fin q→Fin n) (e : Fin q) (z : Fin 3) (label : Fin n→Bool) : Prop :=
  (label (u e)=label (v e)) ↔ z.val=1

theorem queryMatch_bits (u v : Fin q→Fin n) (e : Fin q) (z : Fin 3) (label : Fin n→Bool) :
    QueryMatch u v e z label ↔ ((label (u e)) != (label (v e))) = queryParity z := by
  by_cases c : z.val=1 <;> cases a : label (u e) <;> cases b : label (v e) <;>
    simp [QueryMatch,queryParity,a,b,c]

theorem good_query_iff {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool}
    (extension : HeightExtension G side) (conn : G.Connected)
    (flip : ∀ a b, G.Adj a b → side a≠side b)
    (ends : ∀ e, side (u e)=false ∧ side (v e)=false) (e : Fin q) (z : Fin 3) :
    (∃ w, Good G side u v free zero unit w ∧ w e=(z.val:ℤ)-1) ↔
    ∃ label, Labels G side u v free zero unit label ∧ QueryMatch u v e z label := by
  constructor
  · rintro ⟨w,g,wz⟩
    obtain ⟨label,legal,equiv⟩ := labels_of_good conn flip ends g
    exact ⟨label,legal,(equiv e).trans (by omega)⟩
  · rintro ⟨label,valid,matchZ⟩
    let w := labelWeight u v label
    have g := good_of_labels extension ends valid
    by_cases one : z.val=1
    · have eq := weights_eq_of_label_eq (matchZ.mpr one)
      exact ⟨w,g,by change labelWeight u v label e=(z.val:ℤ)-1; omega⟩
    · have ne : label (u e)≠label (v e) := fun h => one (matchZ.mp h)
      have wSign : w e=1 ∨ w e=-1 := weights_unit_of_label_ne ne
      have zSign : (z.val:ℤ)-1=1 ∨ (z.val:ℤ)-1=-1 := by have :=z.isLt; omega
      rcases wSign with hw|hw <;> rcases zSign with hz|hz
      all_goals
        first
        | exact ⟨w,g,by omega⟩
        | exact ⟨fun k => -w k,good_neg g,by change -w e=(z.val:ℤ)-1; omega⟩

theorem minus_iff_plus {G : SimpleGraph (Fin n)} {side : Fin n→Bool} {u v : Fin q→Fin n}
    {free : Fin n→Bool} {zero unit : Fin q→Bool} (e : Fin q) :
    (∃ w, Good G side u v free zero unit w ∧ w e=-1) ↔
    (∃ w, Good G side u v free zero unit w ∧ w e=1) := by
  constructor
  · rintro ⟨w,g,hw⟩
    exact ⟨fun k => -w k,good_neg g,by simp [hw]⟩
  · rintro ⟨w,g,hw⟩
    exact ⟨fun k => -w k,good_neg g,by simp [hw]⟩

theorem connected_height_extension {G : SimpleGraph (Fin n)} {side : Fin n→Bool}
    (connected : G.Connected) (bip : ∀ a b, G.Adj a b → side a≠side b) :
    HeightExtension G side := by
  intro pin fixed parity distance
  apply PEqualNP.Outside.L_lib_2647.HeightExtension.extend connected side bip pin fixed ?_ distance
  intro a pa
  have h := parity a pa
  cases e : side a <;>
    simp only [e,PEqualNP.Outside.L_lib_2647.HeightExtension.bitInt,ite_true,ite_false,
      Bool.false_eq_true,Bool.toNat_false,Bool.toNat_true,Nat.cast_zero,Nat.cast_one] at h ⊢
  · simpa only [sub_zero] using h
  · omega

end PNP2647

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def LabelsCircuit {n q : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n→Bool)
    (u v : Fin q→Fin n) : Prop :=
  let inputs := n+2*q+2
  ∃ (C : Circuit) (query : Fin q → Fin 3 → ℕ),
    Monotone2 C ∧ ReadsBack inputs C ∧
    C.size ≤ 256*(n+1)^2*(n+q+1) ∧ C.output < inputs+C.size ∧
    (∀ e z, query e z < inputs+C.size) ∧
    ∀ (free : Fin n→Bool) (zero unit : Fin q→Bool),
      let bits := List.ofFn free ++ List.ofFn zero ++ List.ofFn unit ++ [false,true]
      ((C.wires bits).getD C.output false = true ↔ ∃ label, Labels G side u v free zero unit label) ∧
      ∀ e z, (C.wires bits).getD (query e z) false = true ↔
        ∃ label, Labels G side u v free zero unit label ∧ QueryMatch u v e z label

theorem assemble_exact (build : ∀ (n q : ℕ) (G : SimpleGraph (Fin n)) (side : Fin n→Bool)
    (u v : Fin q→Fin n), G.Connected → (∀ a b, G.Adj a b → side a≠side b) →
    (∀ e, side (u e)=false ∧ side (v e)=false) → LabelsCircuit G side u v) : (∀ n q : Nat, ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (u v : Fin q → Fin n),
  G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
  (∀ e, side (u e) = false ∧ side (v e) = false) →
  let inputs := n+2*q+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (query : Fin q → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 256*(n+1)^2*(n+q+1) ∧ C.output < inputs+C.size ∧
    (∀ e z, query e z < inputs+C.size) ∧
    ∀ (free : Fin n → Bool) (zero unit : Fin q → Bool),
      let bits := List.ofFn free ++ List.ofFn zero ++ List.ofFn unit ++ [false,true]
      let good := fun (w : Fin q → Int) =>
        ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
          (∀ a, H a % 3 = ((f a).val : Int)) ∧
          (∀ a b, G.Adj a b → |H a - H b| = 1) ∧
          (∀ a, side a = false → free a = false → f a = 0) ∧
          ∀ e, f (u e) = 0 ∧ f (v e) = 0 ∧ mid e ≠ f (u e) ∧ mid e ≠ f (v e) ∧
            H (v e) - H (u e) = 6*w e ∧
            ((zero e = true ∧ w e = 0) ∨ (unit e = true ∧ (w e).natAbs = 1))
      ((C.wires bits).getD C.output false = true ↔ ∃ w, good w) ∧
      ∀ e z, (C.wires bits).getD (query e z) false = true ↔
        ∃ w, good w ∧ w e = (z.val : Int)-1) := by
  intro n q G side u v conn bip ends inputs
  obtain ⟨C,query,mono,back,size,outOk,queryOk,sem⟩ := build n q G side u v conn bip ends
  have extend := connected_height_extension conn bip
  refine ⟨C,query,mono,back,size,outOk,queryOk,?_⟩
  intro free zero unit bits good
  have h := sem free zero unit
  constructor
  · exact h.1.trans (good_exists_iff extend conn bip ends).symm
  · intro e z
    exact (h.2 e z).trans (good_query_iff extend conn bip ends e z).symm

end PNP2647

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

theorem budget (n q : ℕ) :
    let Port := Fin n × Bool
    2+Fintype.card (Port×Port)*(q+3)+
      Fintype.card Port*(Fintype.card (Port×Port)*2)+(n+1)+Fintype.card (Fin q×Fin 3)
      ≤ 256*(n+1)^2*(n+q+1) := by
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring_nf
  omega

end PNP2647

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

open PEqualNP.Outside.L_lib_2647

variable {n q : ℕ}

def Wall (u v : Fin q → Fin n) (e : Fin q) (a b : Fin n) : Prop :=
  (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

theorem Wall.swap {u v : Fin q → Fin n} {e : Fin q} {a b : Fin n} (h : Wall u v e a b) :
    Wall u v e b a :=
  h.elim Or.inr Or.inl

def EqEdge (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (u v : Fin q → Fin n)
    (free : Fin n → Bool) (unit : Fin q → Bool) (a b : Fin n) : Prop :=
  (Pin side u v free a ∧ Pin side u v free b ∧ G.dist a b < 6) ∨
    ∃ e, Wall u v e a b ∧ unit e = false

def NeEdge (u v : Fin q → Fin n) (zero : Fin q → Bool) (a b : Fin n) : Prop :=
  ∃ e, Wall u v e a b ∧ zero e = false

theorem EqEdge.symmetric (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (u v : Fin q → Fin n)
    (free : Fin n → Bool) (unit : Fin q → Bool) : Std.Symm (EqEdge G side u v free unit) := by
  constructor
  rintro a b (⟨h₁,h₂,h₃⟩ | ⟨e,wall,h⟩)
  · exact Or.inl ⟨h₂,h₁,by simpa only [G.dist_comm] using h₃⟩
  · exact Or.inr ⟨e,wall.swap,h⟩

theorem NeEdge.symmetric (u v : Fin q → Fin n) (zero : Fin q → Bool) : Std.Symm (NeEdge u v zero) :=
  ⟨fun _ _ ⟨e,wall,h⟩ => ⟨e,wall.swap,h⟩⟩

def Forced (u v : Fin q → Fin n) (a : Fin n) : Prop :=
  ∃ e, u e = a ∨ v e = a

theorem not_pin_iff (side : Fin n → Bool) (u v : Fin q → Fin n)
    (free : Fin n → Bool) (a : Fin n) :
    ¬ Pin side u v free a ↔ ¬ Forced u v a ∧ (side a = true ∨ free a = true) := by
  cases hs : side a <;> cases hf : free a <;> simp [Pin,Forced,hs,hf]

theorem not_eqEdge_iff (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (u v : Fin q → Fin n)
    (free : Fin n → Bool) (unit : Fin q → Bool) (a b : Fin n) :
    ¬ EqEdge G side u v free unit a b ↔
      (6 ≤ G.dist a b ∨ ¬ Pin side u v free a ∨ ¬ Pin side u v free b) ∧
      ∀ e, Wall u v e a b → unit e = true := by
  classical
  unfold EqEdge
  push Not
  constructor
  · rintro ⟨near,unitOK⟩
    refine ⟨?_,?_⟩
    · by_cases h₁ : Pin side u v free a
      · by_cases h₂ : Pin side u v free b
        · exact Or.inl (near h₁ h₂)
        · exact Or.inr (Or.inr h₂)
      · exact Or.inr (Or.inl h₁)
    · intro e he
      have h := unitOK e he
      cases hu : unit e <;> simp_all
  · rintro ⟨near,unitOK⟩
    refine ⟨?_,?_⟩
    · intro h₁ h₂
      rcases near with hd | hd | hd
      · exact hd
      · exact (hd h₁).elim
      · exact (hd h₂).elim
    · intro e he
      rw [unitOK e he]
      decide

theorem not_neEdge_iff (u v : Fin q → Fin n) (zero : Fin q → Bool) (a b : Fin n) :
    ¬ NeEdge u v zero a b ↔ ∀ e, Wall u v e a b → zero e = true := by
  unfold NeEdge
  push Not
  constructor
  · intro h e he
    have hne := h e he
    cases hz : zero e <;> simp_all
  · intro h e he
    rw [h e he]
    decide

theorem not_parity_edge {V : Type*} (E0 E1 : V → V → Prop) (a b : V) (i j : Bool) :
    ¬ ParityGraph.edge E0 E1 (a,i) (b,j) ↔
      (if i = j then ¬ E0 a b else ¬ E1 a b) := by
  by_cases h : i = j <;> simp [ParityGraph.edge,h]

private theorem Wall.label_eq {u v : Fin q → Fin n} {e : Fin q} {a b : Fin n}
    (w : Wall u v e a b) (f : Fin n → Bool) : f a = f b ↔ f (u e) = f (v e) := by
  rcases w with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · exact eq_comm

theorem labels_iff_sat (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (u v : Fin q → Fin n) (free : Fin n → Bool) (zero unit : Fin q → Bool) (f : Fin n → Bool) :
    Labels G side u v free zero unit f ↔
      ParityGraph.Sat (EqEdge G side u v free unit) (NeEdge u v zero) f := by
  constructor
  · intro h
    constructor
    · rintro a b (⟨pa,pb,close⟩ | ⟨e,w,hu⟩)
      · exact h.1 a b pa pb close
      · apply (w.label_eq f).2
        rcases h.2 e with ⟨_,eq⟩ | ⟨yes,_⟩
        · exact eq
        · exact (Bool.false_ne_true (hu.symm.trans yes)).elim
    · rintro a b ⟨e,w,hz⟩
      intro eq
      rcases h.2 e with ⟨yes,_⟩ | ⟨_,ne⟩
      · exact Bool.false_ne_true (hz.symm.trans yes)
      · exact ne ((w.label_eq f).1 eq)
  · intro h
    constructor
    · intro a b pa pb close
      exact h.1 a b (Or.inl ⟨pa,pb,close⟩)
    · intro e
      have w : Wall u v e (u e) (v e) := Or.inl ⟨rfl,rfl⟩
      by_cases eq : f (u e) = f (v e)
      · refine Or.inl ⟨?_,eq⟩
        cases hz : zero e
        · exact (h.2 _ _ ⟨e,w,hz⟩ eq).elim
        · rfl
      · refine Or.inr ⟨?_,eq⟩
        cases hu : unit e
        · exact (eq (h.1 _ _ (Or.inr ⟨e,w,hu⟩))).elim
        · rfl

theorem good_iff_consistent {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    {u v : Fin q → Fin n} {free : Fin n → Bool} {zero unit : Fin q → Bool}
    (extension : HeightExtension G side) (conn : G.Connected)
    (flip : ∀ a b, G.Adj a b → side a ≠ side b)
    (ends : ∀ e, side (u e) = false ∧ side (v e) = false) :
    (∃ w, Good G side u v free zero unit w) ↔
      ParityGraph.Consistent (EqEdge G side u v free unit) (NeEdge u v zero) := by
  exact (good_exists_iff extension conn flip ends).trans
    ((exists_congr (labels_iff_sat G side u v free zero unit)).trans
      (ParityGraph.sat_iff (EqEdge.symmetric G side u v free unit) (NeEdge.symmetric u v zero)))

theorem good_query_iff_reach {G : SimpleGraph (Fin n)} {side : Fin n → Bool}
    {u v : Fin q → Fin n} {free : Fin n → Bool} {zero unit : Fin q → Bool}
    (extension : HeightExtension G side) (conn : G.Connected)
    (flip : ∀ a b, G.Adj a b → side a ≠ side b)
    (ends : ∀ e, side (u e) = false ∧ side (v e) = false) (e : Fin q) (z : Fin 3) :
    (∃ w, Good G side u v free zero unit w ∧ w e = (z.val : ℤ)-1) ↔
      ParityGraph.Consistent (EqEdge G side u v free unit) (NeEdge u v zero) ∧
        ¬ ParityGraph.reach (EqEdge G side u v free unit) (NeEdge u v zero)
          (u e,false) (v e,!(queryParity z)) := by
  exact (good_query_iff extension conn flip ends e z).trans
    ((exists_congr fun f => and_congr (labels_iff_sat G side u v free zero unit f)
      (queryMatch_bits u v e z f)).trans
      (ParityGraph.query_iff (EqEdge.symmetric G side u v free unit) (NeEdge.symmetric u v zero)
        (u e) (v e) (queryParity z)))

end PNP2647

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

open PEqualNP.Outside.L_lib_2647

variable {n q N : ℕ}
variable (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (u v : Fin q → Fin n)
variable (freeAddr : Fin n → Fin N) (zeroAddr unitAddr : Fin q → Fin N)

private noncomputable def notPinned (a : Fin n) : BitFn N := by
  classical
  exact if Forced u v a then fun _ => false
    else if side a = true then fun _ => true else fun x => x (freeAddr a)

private theorem notPinned_true (a : Fin n) (x : Fin N → Bool) :
    notPinned side u v freeAddr a x = true ↔ ¬ Pin side u v (fun i => x (freeAddr i)) a := by
  classical
  rw [not_pin_iff]
  by_cases forced : Forced u v a <;> cases s : side a <;> simp [notPinned,forced,s]

private theorem notPinned_wire {B : Bank N} (inputExt : (Bank.empty N).Ext B)
    (falseWire : B.Wire (fun _ => false)) (trueWire : B.Wire (fun _ => true)) (a : Fin n) :
    B.Wire (notPinned side u v freeAddr a) := by
  classical
  by_cases forced : Forced u v a
  · simpa [notPinned,forced] using falseWire
  · cases s : side a
    · simpa [notPinned,forced,s] using Bank.literal inputExt (freeAddr a)
    · simpa [notPinned,forced,s] using trueWire

private noncomputable def clearClose (a b : Fin n) : BitFn N :=
  if G.dist a b < 6 then fun x => notPinned side u v freeAddr a x || notPinned side u v freeAddr b x
    else fun _ => true

private theorem clearClose_true (a b : Fin n) (x : Fin N → Bool) :
    clearClose G side u v freeAddr a b x = true ↔
      6 ≤ G.dist a b ∨ ¬ Pin side u v (fun i => x (freeAddr i)) a ∨
        ¬ Pin side u v (fun i => x (freeAddr i)) b := by
  by_cases near : G.dist a b < 6
  · simp only [clearClose,near,ite_true,Bool.or_eq_true,notPinned_true,
      Nat.not_le_of_lt near,false_or]
  · simp [clearClose,near,Nat.le_of_not_gt near]

private theorem clearClose_build (B : Bank N) (inputExt : (Bank.empty N).Ext B)
    (falseWire : B.Wire (fun _ => false)) (trueWire : B.Wire (fun _ => true)) (a b : Fin n) :
    B.Grow 1 (fun D => D.Wire (clearClose G side u v freeAddr a b)) := by
  by_cases near : G.dist a b < 6
  · simpa [clearClose,near] using
      Bank.orWire (notPinned_wire side u v freeAddr inputExt falseWire trueWire a)
        (notPinned_wire side u v freeAddr inputExt falseWire trueWire b)
  · exact (Bank.Grow.pure B trueWire).weaken (by decide) (fun _ h => by
      simpa [clearClose,near] using h)

private noncomputable def wallBit (addr : Fin q → Fin N) (a b : Fin n) (e : Fin q) : BitFn N := by
  classical
  exact if Wall u v e a b then fun x => x (addr e) else fun _ => true

private theorem wallBit_wire {B : Bank N} (inputExt : (Bank.empty N).Ext B)
    (trueWire : B.Wire (fun _ => true)) (addr : Fin q → Fin N) (a b : Fin n) (e : Fin q) :
    B.Wire (wallBit u v addr a b e) := by
  classical
  by_cases hit : Wall u v e a b
  · simpa [wallBit,hit] using Bank.literal inputExt (addr e)
  · simpa [wallBit,hit] using trueWire

private theorem wallBits_true (addr : Fin q → Fin N) (a b : Fin n) (x : Fin N → Bool) :
    Bank.all (wallBit u v addr a b) x = true ↔ (∀ e, Wall u v e a b → x (addr e) = true) := by
  classical
  rw [Bank.all_true]
  constructor
  · intro h e wall
    simpa [wallBit,wall] using h e
  · intro h e
    by_cases hit : Wall u v e a b
    · simp [wallBit,hit,h e hit]
    · simp [wallBit,hit]

noncomputable def baseArc (a b : Fin n × Bool) : BitFn N := by
  classical
  exact if a=b then fun _ => false
    else if a.2=b.2 then fun x => clearClose G side u v freeAddr a.1 b.1 x &&
      Bank.all (wallBit u v unitAddr a.1 b.1) x
    else Bank.all (wallBit u v zeroAddr a.1 b.1)

theorem baseArc_spec (a b : Fin n × Bool) (x : Fin N → Bool) :
    baseArc G side u v freeAddr zeroAddr unitAddr a b x = true ↔
      ¬ (a=b ∨ ParityGraph.edge
        (EqEdge G side u v (fun i => x (freeAddr i)) (fun e => x (unitAddr e)))
        (NeEdge u v (fun e => x (zeroAddr e))) a b) := by
  classical
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  by_cases same : (a,i) = (b,j)
  · simp [baseArc,same]
  · by_cases sign : i=j
    · subst j
      simp [baseArc,same,clearClose_true,wallBits_true,not_parity_edge,not_eqEdge_iff]
    · simp [baseArc,same,sign,wallBits_true,not_parity_edge,not_neEdge_iff]

private theorem buildArc (B : Bank N) (inputExt : (Bank.empty N).Ext B)
    (falseWire : B.Wire (fun _ => false)) (trueWire : B.Wire (fun _ => true))
    (a b : Fin n × Bool) : B.Grow (q+3) (fun D =>
      D.Wire (baseArc G side u v freeAddr zeroAddr unitAddr a b)) := by
  classical
  by_cases self : a=b
  · exact (Bank.Grow.pure B falseWire).weaken (Nat.zero_le _) (fun _ h => by
      simpa [baseArc,self] using h)
  · by_cases sign : a.2=b.2
    · have first := B.andAll (wallBit u v unitAddr a.1 b.1)
        (wallBit_wire u v inputExt trueWire unitAddr a.1 b.1)
      have second := first.bind (b := 2) (by
        intro D bd walls
        have close := clearClose_build G side u v freeAddr D
          (fun h => bd (inputExt h)) (falseWire.extend bd) (trueWire.extend bd) a.1 b.1
        exact close.bind (b := 1) (fun _ de closeWire => Bank.andWire closeWire (walls.extend de)))
      simpa [baseArc,self,sign,Nat.add_assoc] using second
    · have pass := B.andAll (wallBit u v zeroAddr a.1 b.1)
        (wallBit_wire u v inputExt trueWire zeroAddr a.1 b.1)
      exact pass.weaken (by simp) (fun _ h => by simpa [baseArc,self,sign] using h)

theorem buildBaseArcs (B : Bank N) (inputExt : (Bank.empty N).Ext B)
    (falseWire : B.Wire (fun _ => false)) (trueWire : B.Wire (fun _ => true)) :
    B.Grow (Fintype.card ((Fin n × Bool) × (Fin n × Bool)) * (q+3))
      (fun D => ∀ a b, D.Wire (baseArc G side u v freeAddr zeroAddr unitAddr a b)) := by
  have each := B.collect (q+3) (fun (p : (Fin n × Bool) × (Fin n × Bool)) D =>
    D.Wire (baseArc G side u v freeAddr zeroAddr unitAddr p.1 p.2))
    (fun bd _ h => h.extend bd) (fun D bd p =>
      buildArc G side u v freeAddr zeroAddr unitAddr D
        (fun h => bd (inputExt h)) (falseWire.extend bd) (trueWire.extend bd) p.1 p.2)
  exact each.weaken le_rfl (fun _ h a b => h (a,b))

end PNP2647

end PEqualNP.Outside.L_lib_2647

namespace PEqualNP.Outside.L_lib_2647

namespace PNP2647

open PEqualNP.Outside.L_lib_2647
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev Port (n : ℕ) := Fin n × Bool
abbrev CircuitInputs (n q : ℕ) := n+(q+(q+2))

def freeAddress {n q : ℕ} (i : Fin n) : Fin (CircuitInputs n q) := Fin.castAdd _ i

def zeroAddress {n q : ℕ} (e : Fin q) : Fin (CircuitInputs n q) :=
  Fin.natAdd n (Fin.castAdd _ e)

def unitAddress {n q : ℕ} (e : Fin q) : Fin (CircuitInputs n q) :=
  Fin.natAdd n (Fin.natAdd q (Fin.castAdd 2 e))

def packBits {n q : ℕ} (free : Fin n → Bool) (zero unit : Fin q → Bool) :
    Fin (CircuitInputs n q) → Bool :=
  Fin.append free (Fin.append zero (Fin.append unit (![false,true] : Fin 2 → Bool)))

theorem packBits_free {n q : ℕ} (f : Fin n → Bool) (z u : Fin q → Bool) :
    (fun i => packBits f z u (freeAddress i)) = f := by
  funext i
  simp [packBits,freeAddress]

theorem packBits_zero {n q : ℕ} (f : Fin n → Bool) (z u : Fin q → Bool) :
    (fun i => packBits f z u (zeroAddress i)) = z := by
  funext i
  simp [packBits,zeroAddress]

theorem packBits_unit {n q : ℕ} (f : Fin n → Bool) (z u : Fin q → Bool) :
    (fun i => packBits f z u (unitAddress i)) = u := by
  funext i
  simp [packBits,unitAddress]

theorem packBits_list {n q : ℕ} (f : Fin n → Bool) (z u : Fin q → Bool) :
    List.ofFn (packBits f z u) = List.ofFn f ++ List.ofFn z ++ List.ofFn u ++ [false,true] := by
  have c : List.ofFn (![false,true] : Fin 2 → Bool) = [false,true] := by decide
  simp only [packBits,List.ofFn_fin_append,c,List.append_assoc]

variable {n q : ℕ}

def StartOK (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (u v : Fin q → Fin n)
    (f : Floyd.Wires (Port n) (CircuitInputs n q)) : Prop :=
  ∀ (x : Fin (CircuitInputs n q) → Bool) a b, f a b x = true ↔
    ¬ (a=b ∨ ParityGraph.edge
       (EqEdge G side u v (fun i => x (freeAddress i)) (fun e => x (unitAddress e)))
       (NeEdge u v (fun e => x (zeroAddress e))) a b)

abbrev StartCost (n q : ℕ) := Fintype.card (Port n × Port n) * (q+3)

def HasStart (f : Floyd.Wires (Port n) (CircuitInputs n q)) : Prop :=
  ∀ B : Bank (CircuitInputs n q), (Bank.empty (CircuitInputs n q)).Ext B →
    B.Wire (fun _ => false) → B.Wire (fun _ => true) →
    B.Grow (StartCost n q) (fun D => ∀ a b, D.Wire (f a b))

noncomputable def vertices (n : ℕ) : List (Port n) := (Finset.univ : Finset (Port n)).toList

noncomputable def noPath (f : Floyd.Wires (Port n) (CircuitInputs n q)) :
    Floyd.Wires (Port n) (CircuitInputs n q) := Floyd.run f (vertices n)

theorem noPath_spec {G : SimpleGraph (Fin n)} {side : Fin n → Bool} {u v : Fin q → Fin n}
    {f : Floyd.Wires (Port n) (CircuitInputs n q)} (base : StartOK G side u v f)
    (x : Fin (CircuitInputs n q) → Bool) (a b : Port n) :
    noPath f a b x = true ↔
      ¬ ParityGraph.reach
        (EqEdge G side u v (fun i => x (freeAddress i)) (fun e => x (unitAddress e)))
        (NeEdge u v (fun e => x (zeroAddress e))) a b := by
  let Arc := ParityGraph.edge
    (EqEdge G side u v (fun i => x (freeAddress i)) (fun e => x (unitAddress e)))
    (NeEdge u v (fun e => x (zeroAddress e)))
  let Step := fun a b => a = b ∨ Arc a b
  have ref : ∀ a, Step a a := fun _ => Or.inl rfl
  have done := Floyd.run_correct f x Step (base x) (vertices n) a b
  have all : (vertices n).toFinset = Finset.univ := by simp [vertices]
  rw [all,Floyd.all ref,Bank.pathReflexive Arc] at done
  exact done

noncomputable def feasible (f : Floyd.Wires (Port n) (CircuitInputs n q)) :
    BitFn (CircuitInputs n q) := Bank.all (fun a : Fin n => noPath f (a,false) (a,true))

noncomputable def answer (f : Floyd.Wires (Port n) (CircuitInputs n q))
    (u v : Fin q → Fin n) (e : Fin q) (z : Fin 3) : BitFn (CircuitInputs n q) :=
  fun x => feasible f x && noPath f (u e,false) (v e,!(queryParity z)) x

theorem feasible_spec {G : SimpleGraph (Fin n)} {side : Fin n → Bool} {u v : Fin q → Fin n}
    {f : Floyd.Wires (Port n) (CircuitInputs n q)} (base : StartOK G side u v f)
    (free : Fin n→Bool) (zero unit : Fin q→Bool) :
    feasible f (packBits free zero unit) = true ↔ ∃ label, Labels G side u v free zero unit label := by
  rw [feasible,Bank.all_true]
  simp only [noPath_spec base,packBits_free,packBits_zero,packBits_unit]
  exact (ParityGraph.sat_iff (EqEdge.symmetric G side u v free unit)
    (NeEdge.symmetric u v zero)).symm.trans ((exists_congr (labels_iff_sat G side u v free zero unit)).symm)

theorem answer_spec {G : SimpleGraph (Fin n)} {side : Fin n → Bool} {u v : Fin q → Fin n}
    {f : Floyd.Wires (Port n) (CircuitInputs n q)} (base : StartOK G side u v f)
    (free : Fin n→Bool) (zero unit : Fin q→Bool) (e : Fin q) (z : Fin 3) :
    answer f u v e z (packBits free zero unit) = true ↔
      ∃ label, Labels G side u v free zero unit label ∧ QueryMatch u v e z label := by
  unfold answer feasible
  simp only [Bool.and_eq_true,Bank.all_true,noPath_spec base,packBits_free,packBits_zero,packBits_unit]
  exact (ParityGraph.query_iff (EqEdge.symmetric G side u v free unit)
    (NeEdge.symmetric u v zero) (u e) (v e) (queryParity z)).symm.trans
    ((exists_congr fun label =>
      and_congr (labels_iff_sat G side u v free zero unit label) (queryMatch_bits u v e z label)).symm)

def growCost (n q : ℕ) : ℕ :=
  2 + StartCost n q + (Fintype.card (Port n) * (Fintype.card (Port n × Port n)*2)) +
    (n+1) + Fintype.card (Fin q × Fin 3)

theorem buildOutputs {f : Floyd.Wires (Port n) (CircuitInputs n q)}
    (initial : HasStart f) (u v : Fin q→Fin n) :
    (Bank.empty (CircuitInputs n q)).Grow (growCost n q) (fun D =>
      D.Wire (feasible f) ∧ ∀ p : Fin q × Fin 3, D.Wire (answer f u v p.1 p.2)) := by
  classical
  let J := Bank.empty (CircuitInputs n q)
  have both := (J.constant false).bind (b := 1)
    (q := fun B => B.Wire (fun _ => false) ∧ B.Wire (fun _ => true)) (by
    intro B _ z
    exact (B.constant true).bind (b := 0) (fun D e t =>
      Bank.Grow.pure D ⟨z.extend e,t⟩) |>.weaken (by omega) (fun _ h => h))
  have base := both.bind (b := StartCost n q) (fun B e ⟨z,t⟩ => initial B e z t)
  have closure := base.bind (b := _) (fun B _ h => B.buildRun f (vertices n) h)
  have final := closure.bind (b := n+1)
    (q := fun D => D.Wire (feasible f) ∧ ∀ a b, D.Wire (noPath f a b)) (by
      intro B _ wires
      have h := B.andAll (fun a : Fin n => noPath f (a,false) (a,true)) (fun a => wires _ _)
      have preserve := h.bind (b := 0) (q := fun D =>
        D.Wire (feasible f) ∧ ∀ a b, D.Wire (noPath f a b)) (fun D e solved =>
          Bank.Grow.pure D ⟨solved,fun a b => (wires a b).extend e⟩)
      simpa [Nat.add_zero] using preserve)
  have ans := final.bind (b := Fintype.card (Fin q × Fin 3))
    (q := fun D => D.Wire (feasible f) ∧ ∀ p : Fin q × Fin 3, D.Wire (answer f u v p.1 p.2)) (by
    intro B _ ⟨ok,path⟩
    have allAnswers := B.collect 1
      (fun (p : Fin q × Fin 3) D => D.Wire (answer f u v p.1 p.2))
      (fun e _ h => h.extend e) (by
        intro D e p
        exact Bank.andWire (ok.extend e) ((path (u p.1,false) (v p.1,!(queryParity p.2))).extend e))
    have keep := allAnswers.bind (b := 0) (q := fun D =>
      D.Wire (feasible f) ∧ ∀ p : Fin q × Fin 3, D.Wire (answer f u v p.1 p.2)) (fun D e h =>
        Bank.Grow.pure D ⟨ok.extend e,h⟩)
    simpa only [Nat.mul_one,Nat.add_zero] using keep)
  simpa [growCost,vertices,Nat.add_assoc] using ans

theorem labels_circuit {G : SimpleGraph (Fin n)} {side : Fin n → Bool} {u v : Fin q → Fin n}
    {f : Floyd.Wires (Port n) (CircuitInputs n q)} (base : StartOK G side u v f)
    (initial : HasStart f) (budget : growCost n q ≤ 256*(n+1)^2*(n+q+1)) :
    LabelsCircuit G side u v := by
  classical
  obtain ⟨D,_,cost,output,allQueries⟩ := buildOutputs initial u v
  obtain ⟨_,out,outBound,_,outEval⟩ := output
  choose d addr bound _ evaluate using allQueries
  have inputEq : CircuitInputs n q = n+2*q+2 := by unfold CircuitInputs; omega
  refine ⟨⟨D.gates,out⟩,fun e z => addr (e,z),D.mono,?_,?_,?_,?_,?_⟩
  · exact inputEq ▸ D.back
  · exact (by simpa [Bank.empty] using cost : D.gates.length ≤ growCost n q).trans budget
  · exact inputEq ▸ outBound
  · intro e z
    exact inputEq ▸ bound (e,z)
  · intro free zero unit bits
    have same : bits = List.ofFn (packBits free zero unit) := (packBits_list free zero unit).symm
    rw [same]
    constructor
    · change D.val out (packBits free zero unit) = true ↔ _
      rw [outEval]
      exact feasible_spec base free zero unit
    · intro e z
      change D.val (addr (e,z)) (packBits free zero unit) = true ↔ _
      rw [evaluate]
      exact answer_spec base free zero unit e z

end PNP2647

end PEqualNP.Outside.L_lib_2647

open PEqualNP.Outside.L_lib_2647

theorem PEqualNP.Outside.L_lib_2647 : (∀ n q : Nat, ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (u v : Fin q → Fin n),
  G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
  (∀ e, side (u e) = false ∧ side (v e) = false) →
  let inputs := n+2*q+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (query : Fin q → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 256*(n+1)^2*(n+q+1) ∧ C.output < inputs+C.size ∧
    (∀ e z, query e z < inputs+C.size) ∧
    ∀ (free : Fin n → Bool) (zero unit : Fin q → Bool),
      let bits := List.ofFn free ++ List.ofFn zero ++ List.ofFn unit ++ [false,true]
      let good := fun (w : Fin q → Int) =>
        ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
          (∀ a, H a % 3 = ((f a).val : Int)) ∧
          (∀ a b, G.Adj a b → |H a - H b| = 1) ∧
          (∀ a, side a = false → free a = false → f a = 0) ∧
          ∀ e, f (u e) = 0 ∧ f (v e) = 0 ∧ mid e ≠ f (u e) ∧ mid e ≠ f (v e) ∧
            H (v e) - H (u e) = 6*w e ∧
            ((zero e = true ∧ w e = 0) ∨ (unit e = true ∧ (w e).natAbs = 1))
      ((C.wires bits).getD C.output false = true ↔ ∃ w, good w) ∧
      ∀ e z, (C.wires bits).getD (query e z) false = true ↔
        ∃ w, good w ∧ w e = (z.val : Int)-1) := by
  exact PNP2647.assemble_exact (fun n q G side u v _ _ _ => by
    let fa := PNP2647.freeAddress (n:=n) (q:=q)
    let za := PNP2647.zeroAddress (n:=n) (q:=q)
    let ua := PNP2647.unitAddress (n:=n) (q:=q)
    let initial := PNP2647.baseArc G side u v fa za ua
    exact PNP2647.labels_circuit (f:=initial)
      (fun x a b => PNP2647.baseArc_spec G side u v fa za ua a b x)
      (PNP2647.buildBaseArcs G side u v fa za ua)
      (PNP2647.budget n q))

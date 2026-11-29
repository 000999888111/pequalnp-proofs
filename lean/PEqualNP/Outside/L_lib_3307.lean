import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3307_aux

abbrev Colors := Fin 3

def proper {v : ℕ} (G : SimpleGraph (Fin v)) (c : Fin v → Colors) :=
  ∀ i j, G.Adj i j → c i ≠ c j

def Avoid {n v : ℕ} (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) (S : Finset (Fin n)) :=
  ∃ (c : Fin v → Colors) (a : Colors), proper G c ∧ ∀ i ∈ S, c (p i) ≠ a

def Fits {n v : ℕ} (t : ℕ) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) :=
  Function.Injective p ∧ ∀ S : Finset (Fin n), S.card ≤ t ↔ Avoid G p S

def portsBefore {n v : ℕ} (p : Fin n → Fin v) (k : ℕ) :=
  Finset.univ.filter (fun i => (p i).val < k)

noncomputable def boundary {v : ℕ} (G : SimpleGraph (Fin v)) (k : ℕ) : Finset (Fin v) := by
  classical
  exact Finset.univ.filter (fun i => i.val < k ∧ ∃ j : Fin v, k ≤ j.val ∧ G.Adj i j)

theorem beforeMem {n v : ℕ} (p : Fin n → Fin v) (k : ℕ) (i : Fin n) :
    i ∈ portsBefore p k ↔ (p i).val < k := by simp [portsBefore]

theorem boundaryMem {v : ℕ} (G : SimpleGraph (Fin v)) (k : ℕ) (i : Fin v) :
    i ∈ boundary G k ↔ i.val < k ∧ ∃ j : Fin v, k ≤ j.val ∧ G.Adj i j := by
  classical
  simp [boundary]

theorem combineColor {n v : ℕ} (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) (k : ℕ)
    {L R : Finset (Fin n)} (hp : L ⊆ portsBefore p k) (hq : R ⊆ (portsBefore p k)ᶜ)
    {c d : Fin v → Colors} (pc : proper G c) (pd : proper G d)
    (match' : ∀ a ∈ boundary G k, c a = d a)
    (ac : ∀ i ∈ L, c (p i) ≠ 0) (ad : ∀ i ∈ R, d (p i) ≠ 0) :
    Avoid G p (L ∪ R) := by
  let col (i : Fin v) := if i.val < k then c i else d i
  refine ⟨col,0,?_,?_⟩
  · intro i j ij
    by_cases α : i.val < k <;> by_cases β : j.val < k
    · simpa [col,α,β] using pc i j ij
    · have eq := match' i ((boundaryMem G k i).mpr ⟨α,j,Nat.le_of_not_gt β,ij⟩)
      simp [col,α,β,eq,pd i j ij]
    · have eq := match' j ((boundaryMem G k j).mpr ⟨β,i,Nat.le_of_not_gt α,G.adj_symm ij⟩)
      simp [col,α,β,eq,pd i j ij]
    · simpa [col,α,β] using pd i j ij
  · intro j jj
    rcases Finset.mem_union.mp jj with jl | jr
    · have eq := (beforeMem p k j).mp (hp jl)
      simpa [col,eq] using ac j jl
    · have eq : ¬(p j).val < k := fun h => Finset.mem_compl.mp (hq jr) ((beforeMem p k j).mpr h)
      simpa [col,eq] using ad j jr

def flip : Colors ≃ Colors := Equiv.swap 1 2

theorem flipZero : flip 0 = 0 := by decide

theorem flipFixed {c : Colors} (h : flip c = c) : c = 0 := by
  revert c
  decide

theorem boundTally {n t q : ℕ} (t_le : t ≤ n) (q_le : q ≤ n) :
    min q t - (t-(n-q)) = min (min q (n-q)) (min t (n-t)) := by omega

theorem thresholdLower {n v t : ℕ} (nt : t ≤ n)
    (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) (f : Fits t G p) (k : ℕ) :
    2 * min (min (portsBefore p k).card (n-(portsBefore p k).card)) (min t (n-t)) + 1
      ≤ 3^(boundary G k).card := by
  classical
  let P := portsBefore p k
  let q := P.card
  have q_le : q ≤ n := by simpa using Finset.card_le_univ P
  let low := t-(n-q)
  let count := min (min q (n-q)) (min t (n-t)) + 1
  have before (j : Fin count) : low + j.val ≤ q ∧ low+j.val ≤ t := by
    have jlt := j.isLt
    dsimp [count] at jlt
    have z := boundTally nt q_le
    dsimp [low]
    omega
  have after (j : Fin count) : t-(low+j.val) ≤ Pᶜ.card := by
    have comp : Pᶜ.card = n-q := by simpa [q,Fintype.card_fin] using Finset.card_compl P
    rw [comp]
    dsimp [low]
    omega
  have panels (j : Fin count) : ∃ L R : Finset (Fin n),
      L ⊆ P ∧ R ⊆ Pᶜ ∧ L.card = low+j.val ∧ R.card = t-(low+j.val) := by
    obtain ⟨L,hl,hcard⟩ := Finset.exists_subset_card_eq (before j).1
    obtain ⟨R,hr,rcard⟩ := Finset.exists_subset_card_eq (after j)
    exact ⟨L,R,hl,hr,hcard,rcard⟩
  choose L R lP rP lsz rsz using panels
  have apart (a b : Fin count) : Disjoint (L a) (R b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.mem_compl.mp (rP b hj) (lP a hi)
  have inputs (i : Fin count) : ∃ c : Fin v → Colors, proper G c ∧
      ∀ a ∈ L i ∪ R i, c (p a) ≠ 0 := by
    have size : (L i ∪ R i).card = t := by
      rw [Finset.card_union_of_disjoint (apart i i),lsz,rsz]
      exact Nat.add_sub_of_le (before i).2
    obtain ⟨c,b,pc,away⟩ := (f.2 _).mp size.le
    let e := Equiv.swap b (0 : Colors)
    refine ⟨e ∘ c,fun a b hp ne => pc a b hp (e.injective ne),?_⟩
    intro a ha h
    have e0 : e b = 0 := Equiv.swap_apply_left _ _
    exact away a ha (e.injective (h.trans e0.symm))
  choose col hcol av using inputs
  let color (j : Fin count) (b : Bool) (a : Fin v) :=
    if b then flip (col j a) else col j a
  have colorProper (j : Fin count) (b : Bool) : proper G (color j b) := by
    intro i l ij eq
    cases b
    · exact hcol j i l ij eq
    · exact hcol j i l ij (flip.injective eq)
  have colorAvoid (j : Fin count) (b : Bool) (a : Fin n) (ha : a ∈ L j ∪ R j) :
      color j b (p a) ≠ 0 := by
    cases b
    · exact av j a ha
    · intro eq
      exact av j a ha (flip.injective (eq.trans flipZero.symm))
  let T := boundary G k
  let sig (j : Fin count) (b : Bool) (a : T) := color j b a.val
  have separate (i j : Fin count) (c d : Bool) (lt : i < j) : sig i c ≠ sig j d := by
    intro eq
    have target := combineColor G p k (lP j) (rP i) (colorProper j d) (colorProper i c)
      (fun a ha => (congrFun eq (⟨a,ha⟩ : T)).symm)
      (fun a ha => colorAvoid j d a (Finset.mem_union_left _ ha))
      (fun a ha => colorAvoid i c a (Finset.mem_union_right _ ha))
    have bound := (f.2 _).mpr target
    rw [Finset.card_union_of_disjoint (apart j i),lsz,rsz] at bound
    have le' := (before i).2
    change i.val < j.val at lt
    omega
  let I : Finset (Fin count) := Finset.univ
  let pair (i : Fin count) : Finset (T → Colors) := {sig i false,sig i true}
  have disj : (I : Set (Fin count)).PairwiseDisjoint pair := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro x xi xj
    have q1 : ∃ c : Bool, x = sig i c := by
      rcases Finset.mem_insert.mp xi with a | b
      · exact ⟨false,a⟩
      · exact ⟨true,Finset.mem_singleton.mp b⟩
    have q2 : ∃ d : Bool, x = sig j d := by
      rcases Finset.mem_insert.mp xj with a | b
      · exact ⟨false,a⟩
      · exact ⟨true,Finset.mem_singleton.mp b⟩
    obtain ⟨c,a⟩ := q1
    obtain ⟨d,b⟩ := q2
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact separate i j c d lt (a.symm.trans b)
    · exact separate j i d c lt (b.symm.trans a)
  have fixed (i : Fin count) (eq : sig i false = sig i true) : sig i false = fun _ => 0 := by
    funext a
    exact flipFixed (congrFun eq a).symm
  let bad := I.filter (fun i => sig i false = sig i true)
  have onlyOne : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have same := (fixed i (Finset.mem_filter.mp hi).2).trans (fixed j (Finset.mem_filter.mp hj).2).symm
    rcases lt_trichotomy i j with b | rfl | b
    · exact (separate i j false false b same).elim
    · rfl
    · exact (separate j i false false b same.symm).elim
  have per (i : Fin count) : (pair i).card + (if i ∈ bad then 1 else 0) = 2 := by
    by_cases e : sig i false = sig i true <;>
      simp [pair,bad,I,e,Finset.card_insert_of_notMem]
  have all : (I.biUnion pair).card ≤ 3^T.card := by
    have hc := Finset.card_le_univ (I.biUnion pair)
    have z : Fintype.card (T → Colors) = 3^T.card := by simp [Fintype.card_fin]
    exact hc.trans_eq z
  have total : (I.biUnion pair).card + bad.card = 2*count := by
    rw [Finset.card_biUnion disj]
    have ha : bad.card = ∑ i ∈ I, if i ∈ bad then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp [I]
    rw [ha,← Finset.sum_add_distrib]
    simp [per,I,Fintype.card_fin,Nat.mul_comm]
  dsimp [count,T,q,P] at all total ⊢
  omega

inductive SlotKind
  | terminal
  | joint
  | first
  | second
  deriving DecidableEq

instance : Fintype SlotKind :=
  ⟨{.terminal,.joint,.first,.second},by intro i; cases i <;> simp⟩

abbrev ForkVertex (n : ℕ) := Fin n × SlotKind

structure OccLinks (n : ℕ) where
  before : Fin n → Option (Fin n)
  after : Fin n → Option (Fin n)
  peer : Fin n → Option (Fin n)
  inverse : ∀ i j, before i = some j ↔ after j = some i
  peerSymm : ∀ i j, peer i = some j ↔ peer j = some i
  notSelf : ∀ i, peer i ≠ some i

def around {n : ℕ} (d : OccLinks n) (v : ForkVertex n) : List (ForkVertex n) :=
  let i := v.1
  match v.2 with
  | .terminal => [(i,.first),(i,.second)] ++ ((d.peer i).toList.map fun j => (j,.terminal))
  | .joint => [(i,.first),(i,.second)] ++ ((d.after i).toList.flatMap fun j => [(j,.first),(j,.second)])
  | .first => [(i,.second),(i,.terminal),(i,.joint)] ++ ((d.before i).toList.map fun j => (j,.joint))
  | .second => [(i,.first),(i,.terminal),(i,.joint)] ++ ((d.before i).toList.map fun j => (j,.joint))

theorem listMemOpt {α : Type*} (o : Option α) (a : α) : a ∈ o.toList ↔ o = some a := by
  cases o <;> simp [eq_comm]

def gluingGraph {n : ℕ} (d : OccLinks n) : SimpleGraph (ForkVertex n) where
  Adj u v := v ∈ around d u
  symm := ⟨fun u v h => by
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    cases a <;> cases b <;> simp [around,eq_comm] at h ⊢ <;> try exact h
    · exact ((d.peerSymm i j).mp h.symm).symm
    · exact h.imp id (fun e => ((d.inverse j i).mpr e.symm).symm)
    · exact h.imp id (fun e => ((d.inverse j i).mpr e.symm).symm)
    · exact h.imp id (fun e => ((d.inverse i j).mp e.symm).symm)
    · exact h.imp id (fun e => ((d.inverse i j).mp e.symm).symm)⟩
  loopless := ⟨fun u h => by
    rcases u with ⟨i,a⟩
    cases a <;> simp [around,d.notSelf i] at h⟩

instance {n : ℕ} (d : OccLinks n) : DecidableRel (gluingGraph d).Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ around d u))

theorem degreeTerm {n : ℕ} (d : OccLinks n) (i : Fin n) : (around d (i,.terminal)).length ≤ 3 := by
  cases h : d.peer i <;> simp [around,h]

theorem degreeOther {n : ℕ} (d : OccLinks n) (v : ForkVertex n) : (around d v).length ≤ 4 := by
  rcases v with ⟨i,a⟩
  cases a with
  | terminal => exact (degreeTerm d i).trans (by decide)
  | joint => cases h : d.after i <;> simp [around,h]
  | first => cases h : d.before i <;> simp [around,h]
  | second => cases h : d.before i <;> simp [around,h]

theorem countDegree {n t : ℕ} (d : OccLinks n) (p : Fin t → Fin n) (u : ForkVertex n) :
    ((Finset.univ.filter (fun v => (gluingGraph d).Adj u v)).card +
      (if ∃ i, (p i,SlotKind.terminal) = u then 1 else 0)) ≤ 4 := by
  have f : Finset.univ.filter (fun v => (gluingGraph d).Adj u v) = (around d u).toFinset := by
    apply Finset.ext
    intro v
    exact Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans List.mem_toFinset.symm)
  have cb := List.toFinset_card_le (around d u)
  rw [f]
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    have co := degreeTerm d (p i)
    omega
  · have co := degreeOther d u
    omega

def graphColor {n : ℕ} (d : OccLinks n) (f : ForkVertex n → Fin 3) : Prop :=
  ∀ u v, (gluingGraph d).Adj u v → f u ≠ f v

def occurrenceColor {n : ℕ} (d : OccLinks n) (c : Fin n → Fin 3) : Prop :=
  (∀ i j, d.before i = some j → c i = c j) ∧ (∀ i j, d.peer i = some j → c i ≠ c j)

theorem outsideThePair (a b c d : Fin 3) (ab : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) : c = d := by
  revert a b c d
  decide

theorem extractColor {n : ℕ} (d : OccLinks n) (f : ForkVertex n → Fin 3) (ok : graphColor d f) :
    occurrenceColor d (fun i => f (i,.terminal)) := by
  have termJoint (i : Fin n) : f (i,.terminal) = f (i,.joint) := by
    apply outsideThePair (f (i,.first)) (f (i,.second))
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
  constructor
  · intro i j ij
    change f (i,.terminal) = f (j,.terminal)
    rw [termJoint j]
    apply outsideThePair (f (i,.first)) (f (i,.second))
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
    · apply ok; simp [gluingGraph,around]
    · symm; apply ok; simp [gluingGraph,around,ij]
    · symm; apply ok; simp [gluingGraph,around,ij]
  · intro i j ij
    apply ok
    simp [gluingGraph,around,ij]

def forkFill {n : ℕ} (c : Fin n → Fin 3) (v : ForkVertex n) : Fin 3 :=
  match v.2 with
  | .terminal | .joint => c v.1
  | .first => c v.1 + 1
  | .second => c v.1 + 2

theorem shift01 (a : Fin 3) : a ≠ a+1 := by revert a; decide
theorem shift02 (a : Fin 3) : a ≠ a+2 := by revert a; decide
theorem shift12 (a : Fin 3) : a+1 ≠ a+2 := by revert a; decide

theorem fillColor {n : ℕ} (d : OccLinks n) (c : Fin n → Fin 3) (ok : occurrenceColor d c) :
    graphColor d (forkFill c) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [gluingGraph,around] at h <;> simp [forkFill]
  · exact ok.2 i j h
  · subst j; exact shift01 _
  · subst j; exact shift02 _
  · rcases h with rfl | later
    · exact shift01 _
    · rw [← ok.1 j i ((d.inverse _ _).mpr later)]
      exact shift01 _
  · rcases h with rfl | later
    · exact shift02 _
    · rw [← ok.1 j i ((d.inverse _ _).mpr later)]
      exact shift02 _
  · subst j; exact (shift01 _).symm
  · rcases h with rfl | earlier
    · exact (shift01 _).symm
    · rw [ok.1 i j earlier]
      exact (shift01 _).symm
  · subst j; exact shift12 _
  · subst j; exact (shift02 _).symm
  · rcases h with rfl | earlier
    · exact (shift02 _).symm
    · rw [ok.1 i j earlier]
      exact (shift02 _).symm
  · subst j; exact (shift12 _).symm

section Order
variable {n : ℕ} {α : Type*} (tag : Fin n → α)

def previousTo (a b : Fin n) :=
  a < b ∧ tag a = tag b ∧ ∀ x, a < x → x < b → tag x ≠ tag b

noncomputable def prevSet (b : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun a => a < b ∧ tag a = tag b)

noncomputable def nextSet (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun b => a < b ∧ tag a = tag b)

theorem prevMem (a b : Fin n) : a ∈ prevSet tag b ↔ a < b ∧ tag a = tag b := by
  classical
  simp [prevSet]

theorem nextMem (a b : Fin n) : b ∈ nextSet tag a ↔ a < b ∧ tag a = tag b := by
  classical
  simp [nextSet]

noncomputable def prev (b : Fin n) : Option (Fin n) := (prevSet tag b).max
noncomputable def next (a : Fin n) : Option (Fin n) := (nextSet tag a).min

theorem prevSpec (a b : Fin n) : prev tag b = some a ↔ previousTo tag a b := by
  constructor
  · intro eq
    change (prevSet tag b).max = (a : WithBot (Fin n)) at eq
    obtain ⟨le,sa⟩ := (prevMem tag a b).mp (Finset.mem_of_max eq)
    refine ⟨le,sa,?_⟩
    intro x ax xb same
    exact ax.not_ge (Finset.le_max_of_eq ((prevMem tag x b).mpr ⟨xb,same⟩) eq)
  · rintro ⟨le,sa,no⟩
    obtain ⟨z,eq⟩ := Finset.max_of_mem ((prevMem tag a b).mpr ⟨le,sa⟩)
    have az := Finset.le_max_of_eq ((prevMem tag a b).mpr ⟨le,sa⟩) eq
    obtain ⟨zb,zt⟩ := (prevMem tag z b).mp (Finset.mem_of_max eq)
    have za : z ≤ a := le_of_not_gt (fun lt => no z lt zb zt)
    have e : z = a := le_antisymm za az
    exact e ▸ eq

theorem nextSpec (a b : Fin n) : next tag a = some b ↔ previousTo tag a b := by
  constructor
  · intro eq
    change (nextSet tag a).min = (b : WithTop (Fin n)) at eq
    obtain ⟨ab,t⟩ := (nextMem tag a b).mp (Finset.mem_of_min eq)
    refine ⟨ab,t,?_⟩
    intro x ax xb same
    exact xb.not_ge (Finset.min_le_of_eq ((nextMem tag a x).mpr ⟨ax,t.trans same.symm⟩) eq)
  · rintro ⟨ab,t,no⟩
    obtain ⟨z,eq⟩ := Finset.min_of_mem ((nextMem tag a b).mpr ⟨ab,t⟩)
    have zb := Finset.min_le_of_eq ((nextMem tag a b).mpr ⟨ab,t⟩) eq
    obtain ⟨az,zt⟩ := (nextMem tag a z).mp (Finset.mem_of_min eq)
    have bz : b ≤ z := le_of_not_gt (fun h => no z az h (zt.symm.trans t))
    have e : z = b := le_antisymm zb bz
    exact e ▸ eq

theorem alongOccurrences {f : Fin n → Fin 3} (here : ∀ i j, prev tag i = some j → f i = f j)
    (a b : Fin n) (eq : tag a = tag b) : f a = f b := by
  classical
  have forward : ∀ d : ℕ, ∀ i j : Fin n, j.val-i.val = d → i ≤ j → tag i = tag j → f i = f j := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i j dist le same
      by_cases ji : i = j
      · exact congrArg f ji
      · have lt := lt_of_le_of_ne le ji
        by_cases no : ∀ x, i < x → x < j → tag x ≠ tag j
        · exact (here j i ((prevSpec tag i j).mpr ⟨lt,same,no⟩)).symm
        · push Not at no
          obtain ⟨x,ix,xj,eq⟩ := no
          have ixv : i.val < x.val := ix
          have xjv : x.val < j.val := xj
          exact (ih (x.val-i.val) (by omega) i x rfl ix.le (same.trans eq.symm)).trans
            (ih (j.val-x.val) (by omega) x j rfl xj.le eq)
  rcases le_total a b with ab | ba
  · exact forward _ a b rfl ab eq
  · exact (forward _ b a rfl ba eq.symm).symm

noncomputable def withLinks (mate : Fin n → Option (Fin n))
    (ms : ∀ i j, mate i = some j ↔ mate j = some i) (ne : ∀ i, mate i ≠ some i) : OccLinks n where
  before := prev tag
  after := next tag
  peer := mate
  inverse := fun i j => (prevSpec tag j i).trans (nextSpec tag j i).symm
  peerSymm := ms
  notSelf := ne

end Order

def kindIndex : SlotKind ≃ Fin 4 where
  toFun := fun a => match a with
    | .terminal => 0
    | .joint => 1
    | .first => 2
    | .second => 3
  invFun := fun j => ![SlotKind.terminal,SlotKind.joint,SlotKind.first,SlotKind.second] j
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

def indexed {n : ℕ} : ForkVertex n ≃ Fin (n*4) :=
  (Equiv.prodCongr (Equiv.refl _) kindIndex).trans finProdFinEquiv

theorem idxVal {n : ℕ} (a : ForkVertex n) :
    (indexed a).val = (kindIndex a.2).val+4*a.1.val := rfl

theorem nearOccurrences {n w : ℕ} (d : OccLinks n)
    (prevNear : ∀ i j, d.before i = some j → i.val ≤ j.val+w ∧ j.val ≤ i.val+w)
    (peerNear : ∀ i j, d.peer i = some j → i.val ≤ j.val+w ∧ j.val ≤ i.val+w)
    {a b : ForkVertex n} (e : (gluingGraph d).Adj a b) :
    max (indexed a).val (indexed b).val ≤ min (indexed a).val (indexed b).val+4*(w+1) := by
  have near (i j : Fin n) (h : i=j) : i.val ≤ j.val+w ∧ j.val ≤ i.val+w := by simp [h]
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  have gap : i.val ≤ j.val+w ∧ j.val ≤ i.val+w := by
    cases s <;> cases t <;> simp [gluingGraph,around] at e <;> try exact near i j e.symm
    · exact peerNear i j e
    · exact e.elim (fun h => near i j h.symm) (fun h => (prevNear j i ((d.inverse _ _).mpr h)).symm)
    · exact e.elim (fun h => near i j h.symm) (fun h => (prevNear j i ((d.inverse _ _).mpr h)).symm)
    · exact e.elim (fun h => near i j h.symm) (prevNear i j)
    · exact e.elim (fun h => near i j h.symm) (prevNear i j)
  rw [idxVal,idxVal]
  change max ((kindIndex s).val+4*i.val) ((kindIndex t).val+4*j.val) ≤
    min ((kindIndex s).val+4*i.val) ((kindIndex t).val+4*j.val)+4*(w+1)
  have p := (kindIndex s).isLt
  have q := (kindIndex t).isLt
  omega

abbrev Cell (b w : ℕ) := Fin b × Fin w × Fin 2

def which {b w : ℕ} (a : Cell b w) := a.1.val

def oppositeCell {b w : ℕ} (a : Cell b w) : Cell b w :=
  (a.1,a.2.1,if a.2.2=0 then 1 else 0)

theorem oppositeTwice {b w : ℕ} (a : Cell b w) : oppositeCell (oppositeCell a) = a := by
  obtain ⟨i,j,k⟩ := a
  fin_cases k <;> simp [oppositeCell]

theorem oppositeDiff {b w : ℕ} (a : Cell b w) : oppositeCell a ≠ a := by
  obtain ⟨i,j,k⟩ := a
  intro h
  have z := congrArg (fun x : Cell b w => x.2.2) h
  fin_cases k <;> norm_num [oppositeCell] at z

def cellCode {b w : ℕ} : Cell b w ≃ Fin (b*(w*2)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem cellCodeIn {b w : ℕ} (a : Cell b w) :
    (w*2)*a.1.val ≤ (cellCode a).val ∧ (cellCode a).val < (w*2)*(a.1.val+1) := by
  let loc : Fin (w*2) := finProdFinEquiv a.2
  have eq : (cellCode a).val = loc.val+(w*2)*a.1.val := rfl
  have ok := loc.isLt
  rw [eq,Nat.mul_add,Nat.mul_one]
  omega

theorem cellNear {b w : ℕ} {a c : Cell b w} (gap : which a ≤ which c + 1) :
    (cellCode a).val ≤ (cellCode c).val + 4*w := by
  have mid : (w*2)*(a.1.val+1) ≤ (w*2)*(c.1.val+2) := Nat.mul_le_mul_left _ (by
    change a.1.val ≤ c.1.val+1 at gap
    omega)
  have zl := (cellCodeIn a).2
  have zr := (cellCodeIn c).1
  have eq : (w*2)*(c.1.val+2) = (w*2)*c.1.val+4*w := by rw [Nat.mul_add]; omega
  rw [eq] at mid
  omega

section Build
variable {b w : ℕ} {α : Type*} (tag : Cell b w → α) (active : Fin b → Fin w → Bool)

def mate (i : Fin (b*(w*2))) : Option (Fin (b*(w*2))) :=
  let a := cellCode.symm i
  if active a.1 a.2.1 then some (cellCode (oppositeCell a)) else none

theorem mateSymm (i j : Fin (b*(w*2))) : mate active i = some j ↔ mate active j = some i := by
  have forward (i j : Fin (b*(w*2))) (eq : mate active i = some j) : mate active j = some i := by
    obtain ⟨a,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective i
    unfold mate at eq
    simp only [Equiv.symm_apply_apply] at eq
    split at eq
    · rename_i h
      obtain rfl := Option.some.inj eq
      have hh : active (oppositeCell a).1 (oppositeCell a).2.1 = true := h
      simp [mate,oppositeTwice,hh]
    · cases eq
  exact ⟨forward i j,forward j i⟩

theorem mateNoSelf (i : Fin (b*(w*2))) : mate active i ≠ some i := by
  obtain ⟨a,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective i
  intro h
  unfold mate at h
  simp only [Equiv.symm_apply_apply] at h
  split at h
  · exact oppositeDiff a (cellCode.injective (Option.some.inj h))
  · cases h

noncomputable def linksFor : OccLinks (b*(w*2)) :=
  withLinks (tag ∘ cellCode.symm) (mate active) (mateSymm active) (mateNoSelf active)

def allowed (f : α → Fin 3) : Prop :=
  ∀ i j, active i j = true → f (tag (i,j,0)) ≠ f (tag (i,j,1))

noncomputable def ranked : SimpleGraph (Fin ((b*(w*2))*4)) :=
  (gluingGraph (linksFor tag active)).comap indexed.symm

theorem realizeAllowed (f : α → Fin 3) (ok : allowed tag active f) :
    ∃ c : Fin ((b*(w*2))*4) → Fin 3, proper (ranked tag active) c ∧
      ∀ a : Cell b w, c (indexed (cellCode a,.terminal)) = f (tag a) := by
  let L := linksFor tag active
  let g (i : Fin (b*(w*2))) := f (tag (cellCode.symm i))
  have valid : occurrenceColor L g := by
    constructor
    · intro i j h
      have h' := (prevSpec (tag ∘ cellCode.symm) j i).mp h
      exact congrArg f h'.2.1.symm
    · intro i j h
      obtain ⟨a,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective i
      change mate active (cellCode a) = some j at h
      unfold mate at h
      simp only [Equiv.symm_apply_apply] at h
      split at h
      · rename_i ha
        obtain rfl := Option.some.inj h
        obtain ⟨i,j,k⟩ := a
        change active i j = true at ha
        have ge := ok i j ha
        simp only [g,Equiv.symm_apply_apply]
        fin_cases k
        · exact ge
        · exact ge.symm
      · cases h
  let c := forkFill g ∘ indexed.symm
  refine ⟨c,?_ ,?_⟩
  · intro i j adj
    exact fillColor L g valid (indexed.symm i) (indexed.symm j) adj
  · intro a
    simp [c,forkFill,g]

theorem decodeAllowed (c : Fin ((b*(w*2))*4) → Fin 3) (ok : proper (ranked tag active) c) :
    ∃ f : α → Fin 3, allowed tag active f ∧
      ∀ a : Cell b w, c (indexed (cellCode a,.terminal)) = f (tag a) := by
  classical
  let L := linksFor tag active
  let cc := c ∘ indexed
  have ok' : graphColor L cc := by
    intro a b ad
    apply ok (indexed a) (indexed b)
    change (gluingGraph L).Adj (indexed.symm (indexed a)) (indexed.symm (indexed b))
    simpa only [Equiv.symm_apply_apply] using ad
  let g (i : Fin (b*(w*2))) := cc (i,.terminal)
  have valid : occurrenceColor L g := extractColor L cc ok'
  let f (z : α) := if h : ∃ a : Cell b w, tag a = z then g (cellCode (Classical.choose h)) else 0
  have found (a : Cell b w) : g (cellCode a) = f (tag a) := by
    have ex : ∃ u : Cell b w, tag u = tag a := ⟨a,rfl⟩
    unfold f
    rw [dite_eq_left ex]
    apply alongOccurrences (tag ∘ cellCode.symm) valid.1
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact (Classical.choose_spec ex).symm
  refine ⟨f,?_,found⟩
  intro i j hj
  rw [← found (i,j,0),← found (i,j,1)]
  apply valid.2
  simp [L,linksFor,withLinks,mate,hj,oppositeCell]

theorem rankedBand (loc : ∀ a c : Cell b w, tag a = tag c → which a ≤ which c + 1 ∧ which c ≤ which a + 1) :
    ∀ i j, (ranked tag active).Adj i j → max i.val j.val ≤ min i.val j.val + 4*(4*w+1) := by
  intro i j adj
  let L := linksFor tag active
  have prevNear (i j : Fin (b*(w*2))) (h : L.before i = some j) :
      i.val ≤ j.val+4*w ∧ j.val ≤ i.val+4*w := by
    have h' := (prevSpec (tag ∘ cellCode.symm) j i).mp h
    obtain ⟨a,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective i
    obtain ⟨c,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective j
    have same := h'.2.1.symm
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at same
    exact ⟨cellNear (loc a c same).1,cellNear (loc a c same).2⟩
  have peerNear (i j : Fin (b*(w*2))) (h : L.peer i = some j) :
      i.val ≤ j.val+4*w ∧ j.val ≤ i.val+4*w := by
    obtain ⟨a,rfl⟩ := (cellCode (b:=b) (w:=w)).surjective i
    change mate active (cellCode a) = some j at h
    unfold mate at h
    simp only [Equiv.symm_apply_apply] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨cellNear (by simp [which,oppositeCell]),cellNear (by simp [which,oppositeCell])⟩
    · cases h
  have h := nearOccurrences L prevNear peerNear (a:=indexed.symm i) (b:=indexed.symm j) adj
  simpa only [Equiv.apply_symm_apply] using h

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => G.Adj v u)).card

theorem rankedDegree {n : ℕ} (p : Fin n → Cell b w) (i : Fin ((b*(w*2))*4)) :
    degree (ranked tag active) i +
      (if ∃ j, indexed (cellCode (p j),.terminal) = i then 1 else 0) ≤ 4 := by
  classical
  let a := indexed.symm i
  have dz : degree (ranked tag active) i =
      (Finset.univ.filter (fun u => (gluingGraph (linksFor tag active)).Adj a u)).card := by
    unfold degree
    apply Finset.card_bij (fun u _ => indexed.symm u)
    · intro u hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact (Finset.mem_filter.mp hm).2
    · intro u _ v _ h
      exact indexed.symm.injective h
    · intro u hm
      refine ⟨indexed u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,indexed.symm_apply_apply u⟩
      change (gluingGraph (linksFor tag active)).Adj a (indexed.symm (indexed u))
      rw [Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hm).2
  have eq : (∃ j, indexed (cellCode (p j),SlotKind.terminal) = i) ↔
      (∃ j, (cellCode (p j),SlotKind.terminal) = a) := by
    constructor
    · rintro ⟨j,h⟩
      exact ⟨j,by simpa only [a,Equiv.symm_apply_apply] using congrArg indexed.symm h⟩
    · rintro ⟨j,h⟩
      exact ⟨j,by simpa only [a,Equiv.apply_symm_apply] using congrArg indexed h⟩
  have bound := countDegree (linksFor tag active) (cellCode ∘ p) a
  simp only [Function.comp_apply] at bound
  rw [dz]
  by_cases onPort : ∃ j, indexed (cellCode (p j),SlotKind.terminal) = i
  · rw [ite_eq_left onPort]
    rw [ite_eq_left (eq.mp onPort)] at bound
    exact bound
  · rw [ite_eq_right onPort]
    rw [ite_eq_right (fun h => onPort (eq.mpr h))] at bound
    exact bound

end Build

abbrev C3 := Fin 3

def bitCol (x : Bool) : C3 := if x then 1 else 0

theorem bitColInjective : Function.Injective bitCol := by
  intro a b e
  cases a <;> cases b <;> simp [bitCol] at e ⊢

def onEdges {n : ℕ} (d : List (Fin n × Fin n)) (c : Fin n → C3) : Prop :=
  ∀ e ∈ d, c e.1 ≠ c e.2

instance instDecidableOnEdges {n : ℕ} (d : List (Fin n × Fin n)) (c : Fin n → C3) :
    Decidable (onEdges d c) := inferInstanceAs (Decidable (∀ e ∈ d, c e.1 ≠ c e.2))

def testEdges (a : C3) : List (Fin 8 × Fin 8) :=
  if a = 0 then [(0,5),(3,4),(3,5),(4,5)]
  else if a = 1 then [(0,5),(2,6),(3,5),(3,6),(4,5),(4,6)]
  else [(0,5),(1,7),(2,6),(3,6),(3,7),(4,5),(4,7),(5,7),(6,7)]

def testCol (p : C3) (b : Bool) (x y z : C3) : Fin 8 → C3 :=
  ![0,1,2,p,bitCol b,x,y,z]

theorem testGate (a p : C3) (b : Bool) :
    (∃ x y z : C3, onEdges (testEdges a) (testCol p b x y z)) ↔
      (b = true ↔ p = a) := by
  fin_cases a <;> fin_cases p <;> cases b <;> decide

def andEdges : List (Fin 9 × Fin 9) :=
  [(0,6),(1,7),(3,8),(4,6),(4,7),(5,6),(5,8),(6,7),(6,8)]

def andCol (a b c : Bool) (x y z : C3) : Fin 9 → C3 :=
  ![0,1,2,bitCol a,bitCol b,bitCol c,x,y,z]

theorem andGate (a b c : Bool) :
    (∃ x y z : C3, onEdges andEdges (andCol a b c x y z)) ↔ c = (a && b) := by
  cases a <;> cases b <;> cases c <;> decide

theorem negateGate (a b : Bool) : bitCol a ≠ bitCol b ↔ b = !a := by
  cases a <;> cases b <;> decide

theorem equalityGate (a b c : C3) :
    (∃ x y : C3, x ≠ y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ c ≠ x ∧ c ≠ y) ↔
      a = b ∧ b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

section Count

abbrev Color3 := Fin 3

def hits {n : ℕ} (a : Fin n → Color3) (c : Color3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a i = c)

theorem hitMem {n : ℕ} (a : Fin n → Color3) (c : Color3) (i : Fin n) :
    i ∈ hits a c ↔ a i = c := by simp [hits]

def enough {n : ℕ} (r : ℕ) (a : Fin n → Color3) := ∀ c, r ≤ (hits a c).card

theorem enoughAvoid {n r : ℕ} (room : 3*r ≤ n) (S : Finset (Fin n))
    (small : S.card ≤ n-r) :
    ∃ a : Fin n → Color3, enough r a ∧ ∀ i ∈ S, a i ≠ 0 := by
  have size : r ≤ Sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨A,aS,aSize⟩ := Finset.exists_subset_card_eq size
  have rem : r ≤ Aᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin,aSize]
    omega
  obtain ⟨B,bA,bSize⟩ := Finset.exists_subset_card_eq rem
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun _ ia ib => Finset.mem_compl.mp (bA ib) ia
  let col (i : Fin n) : Color3 := if i ∈ A then 0 else if i ∈ B then 1 else 2
  refine ⟨col,?_,?_⟩
  · intro c
    fin_cases c
    · have include' : A ⊆ hits col 0 := fun i hi => (hitMem col 0 i).mpr (by simp [col,hi])
      exact aSize ▸ Finset.card_le_card include'
    · have include' : B ⊆ hits col 1 := fun i hi =>
        (hitMem col 1 i).mpr (by simp [col,hi,Finset.mem_compl.mp (bA hi)])
      exact bSize ▸ Finset.card_le_card include'
    · have include' : (A ∪ B)ᶜ ⊆ hits col 2 := by
        intro i hi
        have e := Finset.mem_compl.mp hi
        have h1 : i ∉ A := fun h => e (Finset.mem_union_left B h)
        have h2 : i ∉ B := fun h => e (Finset.mem_union_right A h)
        exact (hitMem col 2 i).mpr (by simp [col,h1,h2])
      have size := Finset.card_le_card include'
      rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint dis,aSize,bSize] at size
      change r ≤ (hits col 2).card
      omega
  · intro i hs
    have off : i ∉ A := fun h => (Finset.mem_compl.mp (aS h)) hs
    by_cases h : i ∈ B <;> simp [col,off,h]

theorem avoidSize {n r : ℕ} {a : Fin n → Color3} (big : enough r a)
    {S : Finset (Fin n)} {c : Color3} (off : ∀ i ∈ S, a i ≠ c) :
    S.card ≤ n-r := by
  have sub : hits a c ⊆ Sᶜ := by
    intro i hi
    exact Finset.mem_compl.mpr (fun si => off i si ((hitMem a c i).mp hi))
  have eq := (big c).trans (Finset.card_le_card sub)
  have room : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [Finset.card_compl,Fintype.card_fin] at eq
  omega

theorem enoughVotes {n r : ℕ} (a : Fin n → Color3) :
    enough r a ↔ ∃ U : Color3 → Finset (Fin n), ∀ c, (U c).card = r ∧ U c ⊆ hits a c := by
  constructor
  · intro h
    have each (c : Color3) : ∃ U : Finset (Fin n), U.card = r ∧ U ⊆ hits a c := by
      obtain ⟨U,sub,sz⟩ := Finset.exists_subset_card_eq (h c)
      exact ⟨U,sz,sub⟩
    choose U ue using each
    exact ⟨U,ue⟩
  · rintro ⟨U,h⟩ c
    exact (h c).1 ▸ Finset.card_le_card (h c).2

end Count

def binaryValue : List Bool → ℕ
  | [] => 0
  | b::tl => b.toNat + 2 * binaryValue tl

def binaryWord : ℕ → ℕ → List Bool
  | 0,_ => []
  | w+1,a => decide (a%2=1) :: binaryWord w (a/2)

theorem binaryWordLen (w a : ℕ) : (binaryWord w a).length = w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp [binaryWord,ih]

theorem binaryWordExact (w a : ℕ) (small : a < 2^w) :
    binaryValue (binaryWord w a) = a := by
  induction w generalizing a with
  | zero => simp at small; simp [binaryWord,binaryValue,small]
  | succ w ih =>
    have low : a/2 < 2^w := by rw [pow_succ] at small; omega
    simp only [binaryWord,binaryValue]
    rw [ih _ low]
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega

theorem binaryWordBound (v : List Bool) : binaryValue v < 2^v.length := by
  induction v with
  | nil => decide
  | cons b tl ih =>
    simp only [binaryValue,List.length_cons,pow_succ]
    cases b <;> simp_all <;> omega

def fullBit (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

def carryBit (a b c : Bool) : Bool := (a && b) || ((a || b) && c)

theorem carryEq (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (fullBit a b c).toNat + 2*(carryBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

def addWord : List Bool → List Bool → Bool → List Bool
  | [],_,carry => [carry]
  | _,[],carry => [carry]
  | a::as,b::bs,carry => fullBit a b carry :: addWord as bs (carryBit a b carry)

theorem addWordLength (as bs : List Bool) (carry : Bool) (eq : as.length = bs.length) :
    (addWord as bs carry).length = as.length+1 := by
  induction as generalizing bs carry with
  | nil => rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at eq
      simp [addWord,ih _ _ eq]

theorem addWordValue (as bs : List Bool) (carry : Bool) (eq : as.length = bs.length) :
    binaryValue (addWord as bs carry) = binaryValue as + binaryValue bs + carry.toNat := by
  induction as generalizing bs carry with
  | nil =>
    have zz : bs = [] := List.length_eq_zero_iff.mp eq.symm
    simp [zz,addWord,binaryValue]
  | cons a as ih =>
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      have s : as.length = bs.length := by simpa using eq
      simp only [addWord,binaryValue,ih _ _ s]
      have e := carryEq a b carry
      omega

def totalVotes (bs : List Bool) : ℕ := (bs.map Bool.toNat).sum

def sumTree : ℕ → List Bool → List Bool
  | 0,bs => [bs.headD false]
  | h+1,bs => addWord (sumTree h (bs.take (2^h))) (sumTree h (bs.drop (2^h))) false

theorem sumTreeLen (h : ℕ) (bs : List Bool) :
    (sumTree h bs).length = h+1 := by
  induction h generalizing bs with
  | zero => rfl
  | succ h ih =>
    unfold sumTree
    rw [addWordLength _ _ _ ((ih _).trans (ih _).symm),ih]

theorem voteSplit (xs : List Bool) (n : ℕ) :
    totalVotes (xs.take n) + totalVotes (xs.drop n) = totalVotes xs := by
  unfold totalVotes
  rw [← List.sum_append,← List.map_append,List.take_append_drop]

theorem sumTreeValue (h : ℕ) (bs : List Bool) (len : bs.length = 2^h) :
    binaryValue (sumTree h bs) = totalVotes bs := by
  induction h generalizing bs with
  | zero =>
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
    simp [sumTree,totalVotes,binaryValue]
  | succ h ih =>
    have len' : bs.length = 2^h * 2 := by simpa [pow_succ] using len
    have takeLen : (bs.take (2^h)).length = 2^h := by
      rw [List.length_take,len',min_eq_left (by omega)]
    have dropLen : (bs.drop (2^h)).length = 2^h := by
      rw [List.length_drop,len']; omega
    unfold sumTree
    rw [addWordValue _ _ _ ((sumTreeLen _ _).trans (sumTreeLen _ _).symm),
      ih _ takeLen,ih _ dropLen]
    exact (Nat.add_zero _).trans (voteSplit bs (2^h))

def adderCells : ℕ → ℕ
  | 0 => 0
  | h+1 => 2 * adderCells h + (h+1)

theorem adderCellExact (h : ℕ) : adderCells h + h+2 = 2^(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [adderCells,pow_succ]
    omega

theorem adderCellBound (h : ℕ) : adderCells h ≤ 2*2^h := by
  have eq := adderCellExact h
  rw [pow_succ] at eq
  omega

abbrev Wire (α : Type*) (n : ℕ) := Fin 3 ⊕ (α ⊕ Fin n)

def palette {α : Type*} {n : ℕ} (a : Fin 3) : Wire α n := Sum.inl a
def pin {α : Type*} {n : ℕ} (a : α) : Wire α n := Sum.inr (Sum.inl a)
def privateWire {α : Type*} {n : ℕ} (a : Fin n) : Wire α n := Sum.inr (Sum.inr a)

structure Template (α : Type*) where
  aux : ℕ
  edges : List (Wire α aux × Wire α aux)

def wireColor {α : Type*} {n : ℕ} (f : α → Fin 3) (x : Fin n → Fin 3) : Wire α n → Fin 3 :=
  Sum.elim id (Sum.elim f x)

def properList {α : Type*} (e : List (α × α)) (c : α → Fin 3) : Prop :=
  ∀ a ∈ e, c a.1 ≠ c a.2

theorem properListAppend {α : Type*} (e f : List (α × α)) (c : α → Fin 3) :
    properList (e ++ f) c ↔ properList e c ∧ properList f c := by
  simp only [properList,List.mem_append]
  constructor
  · intro h
    exact ⟨fun i he => h i (Or.inl he),fun i hf => h i (Or.inr hf)⟩
  · rintro ⟨he,hf⟩ i (hh|hh)
    · exact he i hh
    · exact hf i hh

theorem mapEdges {α β : Type*} (g : α → β) (e : List (α × α)) (c : β → Fin 3) :
    properList (e.map (Prod.map g g)) c ↔ properList e (c ∘ g) := by
  constructor
  · intro p i ij
    exact p (Prod.map g g i) (List.mem_map.mpr ⟨i,ij,rfl⟩)
  · intro p i ij
    obtain ⟨a,he,rfl⟩ := List.mem_map.mp ij
    exact p a he

def satisfied {α : Type*} (T : Template α) (f : α → Fin 3) : Prop :=
  ∃ x : Fin T.aux → Fin 3, properList T.edges (wireColor f x)

def shiftWire {α : Type*} {m n : ℕ} (f : Fin m → Fin n) : Wire α m → Wire α n :=
  Sum.map id (Sum.map id f)

theorem shiftColors {α : Type*} {m n : ℕ} (f : Fin m → Fin n) (c : α → Fin 3) (h : Fin n → Fin 3) :
    wireColor c h ∘ shiftWire f = wireColor c (h ∘ f) := by
  funext a
  rcases a with _ | _ | _ <;> rfl

def plain {α : Type*} (e : List (Wire α 0 × Wire α 0)) : Template α := ⟨0,e⟩

def together {α : Type*} (L R : Template α) : Template α :=
  ⟨L.aux+R.aux,
    L.edges.map (Prod.map (shiftWire (Fin.castAdd R.aux)) (shiftWire (Fin.castAdd R.aux))) ++
      R.edges.map (Prod.map (shiftWire (Fin.natAdd L.aux)) (shiftWire (Fin.natAdd L.aux)))⟩

theorem togetherSpec {α : Type*} (L R : Template α) (c : α → Fin 3) :
    satisfied (together L R) c ↔ satisfied L c ∧ satisfied R c := by
  unfold satisfied together
  simp only [properListAppend,mapEdges,shiftColors]
  constructor
  · rintro ⟨x,p,q⟩
    exact ⟨⟨x ∘ Fin.castAdd R.aux,p⟩,⟨x ∘ Fin.natAdd L.aux,q⟩⟩
  · rintro ⟨⟨x,p⟩,⟨y,q⟩⟩
    let c : Fin (L.aux+R.aux) → Fin 3 := Fin.addCases x y
    have a : c ∘ Fin.castAdd R.aux = x := by funext i; simp [c]
    have b : c ∘ Fin.natAdd L.aux = y := by funext i; simp [c]
    exact ⟨c,a.symm ▸ p,b.symm ▸ q⟩

theorem togetherLen {α : Type*} (L R : Template α) :
    (together L R).edges.length = L.edges.length+R.edges.length := by simp [together]

def renameWire {α β : Type*} {n : ℕ} (f : α → β) : Wire α n → Wire β n :=
  Sum.map id (Sum.map f id)

def rename {α β : Type*} (f : α → β) (T : Template α) : Template β :=
  ⟨T.aux,T.edges.map (Prod.map (renameWire f) (renameWire f))⟩

theorem renameSpec {α β : Type*} (f : α → β) (T : Template α) (c : β → Fin 3) :
    satisfied (rename f T) c ↔ satisfied T (c ∘ f) := by
  have tr (z : Fin T.aux → Fin 3) :
      wireColor c z ∘ renameWire f = wireColor (c ∘ f) z := by
    funext a
    rcases a with _ | _ | _ <;> rfl
  unfold satisfied rename
  simp only [mapEdges,tr]

theorem renameLen {α β : Type*} (f : α → β) (T : Template α) :
    (rename f T).edges.length = T.edges.length := by simp [rename]

def hideWire {α : Type*} {n h : ℕ} : Wire (α ⊕ Fin h) n → Wire α (h+n)
  | .inl a => palette a
  | .inr (.inl (.inl a)) => pin a
  | .inr (.inl (.inr i)) => privateWire (Fin.castAdd n i)
  | .inr (.inr i) => privateWire (Fin.natAdd h i)

def hide {α : Type*} {h : ℕ} (T : Template (α ⊕ Fin h)) : Template α :=
  ⟨h+T.aux,T.edges.map (Prod.map hideWire hideWire)⟩

theorem hideLen {α : Type*} {h : ℕ} (T : Template (α ⊕ Fin h)) :
    (hide T).edges.length = T.edges.length := by simp [hide]

theorem hideSpec {α : Type*} {h : ℕ} (T : Template (α ⊕ Fin h)) (c : α → Fin 3) :
    satisfied (hide T) c ↔ ∃ z : Fin h → Fin 3, satisfied T (Sum.elim c z) := by
  have tr (z : Fin (h+T.aux) → Fin 3) :
      wireColor c z ∘ hideWire = wireColor (Sum.elim c (z ∘ Fin.castAdd T.aux)) (z ∘ Fin.natAdd h) := by
    funext a
    rcases a with _ | (_ | _) | _ <;> rfl
  unfold satisfied hide
  simp only [mapEdges,tr]
  constructor
  · rintro ⟨z,ok⟩
    exact ⟨z ∘ Fin.castAdd T.aux,z ∘ Fin.natAdd h,ok⟩
  · rintro ⟨x,y,ok⟩
    let z : Fin (h+T.aux) → Fin 3 := Fin.addCases x y
    have a : z ∘ Fin.castAdd T.aux = x := by funext i; simp [z]
    have b : z ∘ Fin.natAdd h = y := by funext i; simp [z]
    exact ⟨z,a.symm ▸ b.symm ▸ ok⟩

def allOf {α : Type*} (T : List (Template α)) : Template α :=
  T.foldr together (plain [])

theorem allSat {α : Type*} (T : List (Template α)) (c : α → Fin 3) :
    satisfied (allOf T) c ↔ ∀ G ∈ T, satisfied G c := by
  induction T with
  | nil =>
    constructor
    · intro _ _ mem
      cases mem
    · intro _
      refine ⟨Fin.elim0,?_⟩
      intro e mem
      cases mem
  | cons G T ih =>
    change satisfied (together G (allOf T)) c ↔ _
    rw [togetherSpec,ih]
    simp

theorem allLength {α : Type*} (T : List (Template α)) :
    (allOf T).edges.length = (T.map (fun G => G.edges.length)).sum := by
  induction T with
  | nil => rfl
  | cons G T ih =>
    change (together G (allOf T)).edges.length = _
    simp [togetherLen,ih]

def fromEdges {α : Type*} {n m : ℕ} (w : Fin n → Wire α m)
    (e : List (Fin n × Fin n)) : Template α :=
  ⟨m,e.map (Prod.map w w)⟩

theorem fromEdgesSpec {α : Type*} {n m : ℕ} (w : Fin n → Wire α m)
    (e : List (Fin n × Fin n)) (c : α → Fin 3) :
    satisfied (fromEdges w e) c ↔ ∃ x : Fin m → Fin 3, onEdges e (wireColor c x ∘ w) := by
  unfold satisfied fromEdges
  simp only [mapEdges]
  rfl

def testRecipe {α : Type*} (a : Fin 3) (x y : α) : Template α :=
  fromEdges (m:=3) ![palette 0,palette 1,palette 2,pin x,pin y,privateWire 0,privateWire 1,privateWire 2] (testEdges a)

def andRecipe {α : Type*} (a b c : α) : Template α :=
  fromEdges (m:=3) ![palette 0,palette 1,palette 2,pin a,pin b,pin c,privateWire 0,privateWire 1,privateWire 2] andEdges

def notRecipe {α : Type*} (a b : α) : Template α := plain [(pin a,pin b)]

def colorAvoidRecipe {α : Type*} (a : α) (c : Fin 3) : Template α := plain [(pin a,palette c)]

theorem avoidRecipeSpec {α : Type*} (a : α) (c : Fin 3) (f : α → Fin 3) :
    satisfied (colorAvoidRecipe a c) f ↔ f a ≠ c := by
  unfold satisfied colorAvoidRecipe plain properList
  simp [wireColor,pin,palette]

theorem notRecipeSpec {α : Type*} (a b : α) (f : α → Fin 3) :
    satisfied (notRecipe a b) f ↔ f a ≠ f b := by
  unfold satisfied notRecipe plain properList
  simp [wireColor,pin]

theorem testRecipeSpec {α : Type*} (a : Fin 3) (x y : α) (c : α → Fin 3) (b : Bool)
    (x' : c y = bitCol b) :
    satisfied (testRecipe a x y) c ↔ (b = true ↔ c x = a) := by
  rw [testRecipe,fromEdgesSpec,← testGate a (c x) b]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z 0,z 1,z 2,?_⟩
    convert h using 2
    funext j
    fin_cases j <;> simp [testCol,wireColor,palette,pin,privateWire,x']
  · rintro ⟨u,v,w,h⟩
    refine ⟨![u,v,w],?_⟩
    convert h using 2
    funext j
    fin_cases j <;> simp [testCol,wireColor,palette,pin,privateWire,x']

theorem andRecipeSpec {α : Type*} (a b c : α) (f : α → Fin 3) (x y z : Bool)
    (ha : f a = bitCol x) (hb : f b = bitCol y) (hc : f c = bitCol z) :
    satisfied (andRecipe a b c) f ↔ z = (x && y) := by
  rw [andRecipe,fromEdgesSpec,← andGate x y z]
  constructor
  · rintro ⟨v,h⟩
    refine ⟨v 0,v 1,v 2,?_⟩
    convert h using 2
    funext j
    fin_cases j <;> simp [andCol,wireColor,palette,pin,privateWire,ha,hb,hc]
  · rintro ⟨u,v,w,hz⟩
    refine ⟨![u,v,w],?_⟩
    convert hz using 2
    funext j
    fin_cases j <;> simp [andCol,wireColor,palette,pin,privateWire,ha,hb,hc]

def eqRecipe {α : Type*} (a b : α) : Template α :=
  fromEdges (m:=2) ![pin a,pin b,privateWire 0,privateWire 1]
    [(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem eqRecipeSpec {α : Type*} (a b : α) (f : α → Fin 3) :
    satisfied (eqRecipe a b) f ↔ f a = f b := by
  rw [eqRecipe,fromEdgesSpec]
  have mx (x : Fin 2 → Fin 3) :
      onEdges [(0,2),(0,3),(1,2),(1,3),(2,3)]
        (wireColor f x ∘ ![pin a,pin b,privateWire 0,privateWire 1]) ↔
      f a ≠ x 0 ∧ f a ≠ x 1 ∧ f b ≠ x 0 ∧ f b ≠ x 1 ∧ x 0 ≠ x 1 := by
    simp only [onEdges,List.mem_cons,List.mem_nil_iff,or_false]
    constructor
    · intro p
      exact ⟨p (0,2) (by simp),p (0,3) (by simp),p (1,2) (by simp),p (1,3) (by simp),p (2,3) (by simp)⟩
    · rintro ⟨a,b,c,d,e⟩ i (rfl|rfl|rfl|rfl|rfl) <;> assumption
  simp only [mx]
  constructor
  · rintro ⟨x,u,v,w,z,l⟩
    exact outsideThePair _ _ _ _ l u v w z
  · intro eq
    refine ⟨![f a+1,f a+2],shift01 _,shift02 _,?_,?_,shift12 _⟩
    · exact eq ▸ shift01 (f a)
    · exact eq ▸ shift02 (f a)

def fixedRecipe {α : Type*} (a : α) (b : Bool) : Template α :=
  together (colorAvoidRecipe a 2) (colorAvoidRecipe a (bitCol (!b)))

def readBit (x : Fin 3) : Bool := decide (x=1)

theorem readBitCol (b : Bool) : readBit (bitCol b) = b := by cases b <;> decide

theorem bitNormalize (c : Fin 3) (h : c ≠ 2) : c = bitCol (readBit c) := by
  revert c
  decide

theorem fixedRecipeSpec {α : Type*} (a : α) (b : Bool) (f : α → Fin 3) :
    satisfied (fixedRecipe a b) f ↔ f a = bitCol b := by
  rw [fixedRecipe,togetherSpec,avoidRecipeSpec,avoidRecipeSpec]
  generalize f a = j
  cases b <;> fin_cases j <;> decide

inductive BExpr (α : Type*)
  | read (a : α)
  | literal (b : Bool)
  | neg (t : BExpr α)
  | and (l r : BExpr α)

def runExpr {α : Type*} (f : α → Fin 3) : BExpr α → Bool
  | .read a => readBit (f a)
  | .literal b => b
  | .neg t => !(runExpr f t)
  | .and l r => runExpr f l && runExpr f r

def typedExpr {α : Type*} (f : α → Fin 3) : BExpr α → Prop
  | .read a => f a ≠ 2
  | .literal _ => True
  | .neg t => typedExpr f t
  | .and l r => typedExpr f l ∧ typedExpr f r

def atTemp {α : Type*} {n : ℕ} (i : Fin n) : Option α → Option α ⊕ Fin n
  | none => Sum.inr i
  | some a => Sum.inl (some a)

def exprRecipe {α : Type*} : BExpr α → Template (Option α)
  | .read a => together (colorAvoidRecipe (some a) 2) (eqRecipe none (some a))
  | .literal b => fixedRecipe none b
  | .neg t =>
    hide (together (rename (atTemp (0 : Fin 1)) (exprRecipe t))
      (together (colorAvoidRecipe (Sum.inl none) 2) (notRecipe (Sum.inr 0) (Sum.inl none))))
  | .and l r =>
    hide (together (rename (atTemp (0 : Fin 2)) (exprRecipe l))
      (together (rename (atTemp (1 : Fin 2)) (exprRecipe r))
        (together (colorAvoidRecipe (Sum.inl none) 2) (andRecipe (Sum.inr 0) (Sum.inr 1) (Sum.inl none)))))

theorem exprSpec {α : Type*} (t : BExpr α) (f : Option α → Fin 3) :
    satisfied (exprRecipe t) f ↔ typedExpr (f ∘ some) t ∧ f none = bitCol (runExpr (f ∘ some) t) := by
  induction t generalizing f with
  | read a =>
    simp only [exprRecipe,togetherSpec,avoidRecipeSpec,eqRecipeSpec,runExpr,typedExpr,Function.comp_apply]
    exact and_congr_right (fun b => ⟨fun h => h.trans (bitNormalize _ b),
      fun h => h.trans (bitNormalize _ b).symm⟩)
  | literal b => simp [exprRecipe,fixedRecipeSpec,runExpr,typedExpr]
  | neg t ih =>
    simp only [exprRecipe,hideSpec,togetherSpec,renameSpec,ih,avoidRecipeSpec,notRecipeSpec,
      runExpr,typedExpr,Function.comp_apply,atTemp,Sum.elim_inl,Sum.elim_inr]
    change (∃ h : Fin 1 → Fin 3,
      (typedExpr (f ∘ some) t ∧ h 0 = bitCol (runExpr (f ∘ some) t)) ∧
      f none ≠ 2 ∧ h 0 ≠ f none) ↔ _
    constructor
    · rintro ⟨h,⟨tt,hh⟩,ft,ne⟩
      refine ⟨tt,(bitNormalize _ ft).trans ?_⟩
      rw [hh,bitNormalize _ ft,negateGate] at ne
      exact congrArg bitCol ne
    · rintro ⟨tt,hf⟩
      refine ⟨fun _ => bitCol (runExpr (f ∘ some) t),⟨tt,rfl⟩,?_⟩
      rw [hf]
      exact ⟨by cases (runExpr (f ∘ some) t) <;> decide,(negateGate _ _).mpr rfl⟩
  | and l r il ir =>
    simp only [exprRecipe,hideSpec,togetherSpec,renameSpec,il,ir,avoidRecipeSpec,
      runExpr,typedExpr,Function.comp_apply,atTemp,Sum.elim_inl,Sum.elim_inr]
    let a := runExpr (f ∘ some) l
    let b := runExpr (f ∘ some) r
    change (∃ h : Fin 2 → Fin 3, (typedExpr (f ∘ some) l ∧ h 0 = bitCol a) ∧
      (typedExpr (f ∘ some) r ∧ h 1 = bitCol b) ∧
      f none ≠ 2 ∧ satisfied (andRecipe (Sum.inr 0) (Sum.inr 1) (Sum.inl none)) (Sum.elim f h))
      ↔ (typedExpr (f ∘ some) l ∧ typedExpr (f ∘ some) r) ∧ f none = bitCol (a && b)
    constructor
    · rintro ⟨h,⟨lt,lh⟩,⟨rt,rh⟩,ft,gate⟩
      refine ⟨⟨lt,rt⟩,(bitNormalize _ ft).trans ?_⟩
      have eq := (andRecipeSpec (Sum.inr 0) (Sum.inr 1) (Sum.inl none)
        (Sum.elim f h) a b (readBit (f none)) lh rh (bitNormalize _ ft)).mp gate
      exact congrArg bitCol eq
    · rintro ⟨⟨lt,rt⟩,hf⟩
      let h : Fin 2 → Fin 3 := ![bitCol a,bitCol b]
      refine ⟨h,⟨lt,rfl⟩,⟨rt,rfl⟩,?_,?_⟩
      · rw [hf]; cases (a && b) <;> decide
      · exact (andRecipeSpec (Sum.inr 0) (Sum.inr 1) (Sum.inl none)
          (Sum.elim f h) a b (a && b) rfl rfl hf).mpr rfl

def atOutput {α : Type*} (o : α) : Option α → α := fun v => v.getD o

def toWire {α : Type*} (o : α) (t : BExpr α) : Template α :=
  rename (atOutput o) (exprRecipe t)

theorem toWireSpec {α : Type*} (o : α) (t : BExpr α) (f : α → Fin 3) :
    satisfied (toWire o t) f ↔ typedExpr f t ∧ f o = bitCol (runExpr f t) := by
  rw [toWire,renameSpec,exprSpec]
  rfl

def orExpr {α : Type*} (a b : BExpr α) := BExpr.neg (BExpr.and (.neg a) (.neg b))
def xorExpr {α : Type*} (a b : BExpr α) := BExpr.and (orExpr a b) (.neg (.and a b))

def plusOneCell {α : Type*} (a b c u v : α) : Template α :=
  together (toWire u (xorExpr (xorExpr (.read a) (.read b)) (.read c)))
    (toWire v (orExpr (.and (.read a) (.read b)) (.and (orExpr (.read a) (.read b)) (.read c))))

theorem plusCellSpec {α : Type*} (a b c u v : α) (f : α → Fin 3) :
    satisfied (plusOneCell a b c u v) f ↔
      (f a ≠ 2 ∧ f b ≠ 2 ∧ f c ≠ 2) ∧
      f u = bitCol (fullBit (readBit (f a)) (readBit (f b)) (readBit (f c))) ∧
      f v = bitCol (carryBit (readBit (f a)) (readBit (f b)) (readBit (f c))) := by
  simp only [plusOneCell,togetherSpec,toWireSpec,typedExpr,runExpr,xorExpr,orExpr,fullBit,carryBit]
  generalize readBit (f a) = x
  generalize readBit (f b) = y
  generalize readBit (f c) = z
  cases x <;> cases y <;> cases z <;> simp <;> tauto

theorem plusCellLen {α : Type*} (a b c u v : α) :
    (plusOneCell a b c u v).edges.length ≤ 512 := by
  simp [plusOneCell,togetherLen,toWire,renameLen,exprRecipe,hideLen,xorExpr,orExpr,
    eqRecipe,colorAvoidRecipe,notRecipe,andRecipe,fromEdges,plain,andEdges]

def bitsNumber {w : ℕ} (a : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, 2^i.val * (a i).toNat

theorem numberSucc {w : ℕ} (l : Fin (w+1) → Bool) :
    bitsNumber l = (l 0).toNat+2*bitsNumber (fun i => l i.succ) := by
  unfold bitsNumber
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    simp [pow_succ]
    ring

theorem bitsLess {w : ℕ} (a : Fin w → Bool) : bitsNumber a < 2^w := by
  induction w with
  | zero => simp [bitsNumber]
  | succ w ih =>
    rw [numberSucc,pow_succ]
    have bd := ih (fun i => a i.succ)
    cases h : a 0 <;> simp [h] <;> omega

theorem bitsUnique {w : ℕ} (a b : Fin w → Bool) (eq : bitsNumber a = bitsNumber b) : a = b := by
  induction w with
  | zero => funext i; exact Fin.elim0 i
  | succ w ih =>
    rw [numberSucc a,numberSucc b] at eq
    have lo (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide
    have h : (a 0).toNat = (b 0).toNat := by have p := lo (a 0); have q := lo (b 0); omega
    have firstEq : a 0 = b 0 := by
      cases ea : a 0 <;> cases eb : b 0 <;> simp_all
    have rest : (fun i : Fin w => a i.succ) = fun i => b i.succ := ih _ _ (by omega)
    funext j
    refine Fin.cases firstEq (fun i => congrFun rest i) j

def bitsOf : {w : ℕ} → ℕ → Fin w → Bool
  | 0,_ => Fin.elim0
  | w+1,a => Fin.cases (decide (a%2=1)) (bitsOf (w:=w) (a/2))

theorem bitsOfValue {w : ℕ} (a : ℕ) (small : a < 2^w) : bitsNumber (bitsOf (w:=w) a) = a := by
  induction w generalizing a with
  | zero => simp [bitsNumber]; omega
  | succ w ih =>
    have mid : a/2 < 2^w := by rw [pow_succ] at small; omega
    rw [numberSucc]
    change (decide (a%2=1)).toNat+2*bitsNumber (bitsOf (w:=w) (a/2)) = a
    rw [ih _ mid]
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega

theorem fullVectorSound {w : ℕ} (a b : Fin w → Bool) (u c : Fin (w+1) → Bool)
    (same : ∀ i : Fin w, (a i).toNat + (b i).toNat + (c i.castSucc).toNat =
      (u i.castSucc).toNat + 2*(c i.succ).toNat) (last : u (Fin.last w) = c (Fin.last w)) :
    bitsNumber u = bitsNumber a + bitsNumber b + (c 0).toNat := by
  induction w with
  | zero =>
    simp [bitsNumber,show Fin.last 0 = (0 : Fin 1) by rfl] at last ⊢
    exact congrArg Bool.toNat last
  | succ w ih =>
    have tail := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => u i.succ) (fun i => c i.succ) (fun i => by simpa using same i.succ) last
    have base := same 0
    rw [numberSucc u, numberSucc a, numberSucc b]
    change (a 0).toNat+(b 0).toNat+(c 0).toNat = (u 0).toNat+2*(c (Fin.succ 0)).toNat at base
    omega

def carryAt {w : ℕ} (a b : Fin w → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => if h : i < w then carryBit (a ⟨i,h⟩) (b ⟨i,h⟩) (carryAt a b i) else false

def addOutput {w : ℕ} (a b : Fin w → Bool) (i : Fin (w+1)) :=
  if h : i.val < w then fullBit (a ⟨i.val,h⟩) (b ⟨i.val,h⟩) (carryAt a b i.val) else carryAt a b i.val

theorem addOutputValue {w : ℕ} (a b : Fin w → Bool) :
    bitsNumber (addOutput a b) = bitsNumber a+bitsNumber b := by
  have eq := fullVectorSound a b (addOutput a b) (fun i => carryAt a b i.val) (by
    intro i
    simp [addOutput,carryAt,i.isLt,carryEq])
    (by simp [addOutput])
  simpa [carryAt] using eq

def addRecipe {α : Type*} {w : ℕ} (a b : Fin w → α) (o : Fin (w+1) → α) : Template α :=
  hide (together (fixedRecipe (Sum.inr 0) false)
    (together (eqRecipe (Sum.inl (o (Fin.last w))) (Sum.inr (Fin.last w)))
      (allOf (List.ofFn (fun i : Fin w =>
        plusOneCell (Sum.inl (a i)) (Sum.inl (b i)) (Sum.inr i.castSucc) (Sum.inl (o i.castSucc)) (Sum.inr i.succ))))))

theorem allLenBound {α : Type*} (T : List (Template α)) (M : ℕ)
    (h : ∀ t ∈ T, t.edges.length ≤ M) :
    (allOf T).edges.length ≤ M*T.length := by
  induction T with
  | nil => simp [allOf,plain]
  | cons x xs ih =>
    change (together x (allOf xs)).edges.length ≤ M*(xs.length+1)
    rw [togetherLen,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (h x (by simp)) (ih (fun t ht => h t (by simp [ht]))) |>.trans_eq (Nat.add_comm _ _)

set_option maxHeartbeats 1500000 in
theorem addRecipeLen {α : Type*} {w : ℕ} (a b : Fin w → α) (o : Fin (w+1) → α) :
    (addRecipe a b o).edges.length ≤ 7+512*w := by
  unfold addRecipe
  rw [hideLen,togetherLen,togetherLen]
  have adders (rs : List (Template (α ⊕ Fin (w+1))))
      (eq : rs = List.ofFn (fun i : Fin w => plusOneCell (Sum.inl (a i)) (Sum.inl (b i))
        (Sum.inr i.castSucc) (Sum.inl (o i.castSucc)) (Sum.inr i.succ))) :
      (allOf rs).edges.length ≤ 512*w := by
    subst rs
    have hb := allLenBound (List.ofFn (fun i : Fin w => plusOneCell (Sum.inl (a i)) (Sum.inl (b i))
        (Sum.inr i.castSucc) (Sum.inl (o i.castSucc)) (Sum.inr i.succ))) 512
      (fun t h => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact plusCellLen _ _ _ _ _)
    simpa only [List.length_ofFn] using hb
  have st : (fixedRecipe (Sum.inr (0 : Fin (w+1)) : α ⊕ Fin (w+1)) false).edges.length = 2 := rfl
  have en : (eqRecipe (Sum.inl (o (Fin.last w)) : α ⊕ Fin (w+1)) (Sum.inr (Fin.last w))).edges.length = 5 := rfl
  rw [st,en]
  have hb := adders _ rfl
  omega

theorem addRecipeSpec {α : Type*} {w : ℕ} (a b : Fin w → α) (o : Fin (w+1) → α)
    (f : α → Fin 3) (inputs : ∀ i, f (a i) ≠ 2 ∧ f (b i) ≠ 2) :
    satisfied (addRecipe a b o) f ↔ ∀ i, f (o i) = bitCol (addOutput (readBit ∘ f ∘ a) (readBit ∘ f ∘ b) i) := by
  let A := readBit ∘ f ∘ a
  let B := readBit ∘ f ∘ b
  have ex :
      satisfied (addRecipe a b o) f ↔ ∃ z : Fin (w+1) → Fin 3,
      z 0 = bitCol false ∧ f (o (Fin.last w)) = z (Fin.last w) ∧
      ∀ i : Fin w,
        (f (a i) ≠ 2 ∧ f (b i) ≠ 2 ∧ z i.castSucc ≠ 2) ∧
        f (o i.castSucc) = bitCol (fullBit (A i) (B i) (readBit (z i.castSucc))) ∧
        z i.succ = bitCol (carryBit (A i) (B i) (readBit (z i.castSucc))) := by
    simp only [addRecipe,hideSpec,togetherSpec,fixedRecipeSpec,eqRecipeSpec,allSat,Sum.elim_inl,Sum.elim_inr]
    constructor <;> rintro ⟨z,z0,ze,hz⟩ <;> refine ⟨z,z0,ze,?_⟩
    · intro i
      exact (plusCellSpec _ _ _ _ _ (Sum.elim f z)).mp (hz _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · intro K hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      exact (plusCellSpec _ _ _ _ _ (Sum.elim f z)).mpr (hz i)
  rw [ex]
  change (∃ z, _) ↔ ∀ i, f (o i) = bitCol (addOutput A B i)
  constructor
  · rintro ⟨z,zero,ending,step⟩ i
    have v (j : Fin (w+1)) : z j = bitCol (carryAt A B j.val) := by
      induction j using Fin.induction with
      | zero => exact zero
      | succ j ih =>
        have eq := (step j).2.2
        rw [ih,readBitCol] at eq
        exact eq.trans (by simp [carryAt,j.isLt])
    by_cases small : i.val < w
    · let j : Fin w := ⟨i.val,small⟩
      have e : j.castSucc = i := Fin.ext rfl
      have val := (step j).2.1
      rw [v,readBitCol,e] at val
      exact val.trans (by simp [addOutput,small,j])
    · have eq : i = Fin.last w := Fin.ext (by have := i.isLt; simp; omega)
      subst i
      rw [ending,v]
      simp [addOutput]
  · intro eq
    refine ⟨fun i => bitCol (carryAt A B i.val),rfl,?_,?_⟩
    · rw [eq]
      simp [addOutput]
    · intro i
      refine ⟨⟨(inputs i).1,(inputs i).2,?_⟩,?_,?_⟩
      · exact (show ∀ b : Bool, bitCol b ≠ 2 from by decide) _
      · rw [eq,readBitCol]
        simp [addOutput,i.isLt]
      · rw [readBitCol]
        simp [carryAt,i.isLt]

def bitsAt {α : Type*} {n : ℕ} (f : α → Fin 3) (a : Fin n → α) := readBit ∘ f ∘ a

def typedAt {α : Type*} {n : ℕ} (f : α → Fin 3) (a : Fin n → α) := ∀ i, f (a i) ≠ 2

theorem typedColor {b : Bool} : (bitCol b) ≠ 2 := by cases b <;> decide

theorem addNumeric {α : Type*} {w : ℕ} (a b : Fin w → α) (o : Fin (w+1) → α)
    (f : α → Fin 3) (ai : typedAt f a) (bi : typedAt f b) :
    satisfied (addRecipe a b o) f ↔ typedAt f o ∧
      bitsNumber (bitsAt f o) = bitsNumber (bitsAt f a) + bitsNumber (bitsAt f b) := by
  rw [addRecipeSpec a b o f (fun i => ⟨ai i,bi i⟩)]
  constructor
  · intro h
    have vals : bitsAt f o = addOutput (bitsAt f a) (bitsAt f b) := by
      funext i
      exact (congrArg readBit (h i)).trans (readBitCol _)
    exact ⟨fun i => (h i).symm ▸ typedColor,by rw [vals,addOutputValue]⟩
  · rintro ⟨typed,value⟩ i
    have wordEq := bitsUnique (bitsAt f o) (addOutput (bitsAt f a) (bitsAt f b))
      (value.trans (addOutputValue _ _).symm)
    exact (bitNormalize _ (typed i)).trans (congrArg bitCol (congrFun wordEq i))

abbrev TreePorts (h : ℕ) := Fin (2^h) ⊕ Fin (h+1)

def splitPowers (h : ℕ) : Fin (2^h+2^h) ≃ Fin (2^(h+1)) :=
  finCongr (by rw [pow_succ]; omega)

def eastInput (h : ℕ) (i : Fin (2^h)) : Fin (2^(h+1)) :=
  splitPowers h (i.castAdd (2^h))

def westInput (h : ℕ) (i : Fin (2^h)) : Fin (2^(h+1)) :=
  splitPowers h (i.natAdd (2^h))

abbrev twinType (h : ℕ) := TreePorts (h+1) ⊕ Fin ((h+1)+(h+1))

def eastBridge (h : ℕ) : TreePorts h → twinType h
  | .inl i => Sum.inl (Sum.inl (eastInput h i))
  | .inr i => Sum.inr (i.castAdd (h+1))

def westBridge (h : ℕ) : TreePorts h → twinType h
  | .inl i => Sum.inl (Sum.inl (westInput h i))
  | .inr i => Sum.inr (i.natAdd (h+1))

def eastOut (h : ℕ) (i : Fin (h+1)) : twinType h := Sum.inr (i.castAdd (h+1))
def westOut (h : ℕ) (i : Fin (h+1)) : twinType h := Sum.inr (i.natAdd (h+1))
def trunkOut (h : ℕ) (i : Fin (h+2)) : twinType h := Sum.inl (Sum.inr i)

def treeRecipe : (h : ℕ) → Template (TreePorts h)
  | 0 => together (colorAvoidRecipe (Sum.inl 0) 2) (eqRecipe (Sum.inl 0) (Sum.inr 0))
  | h+1 => hide (together (rename (eastBridge h) (treeRecipe h))
      (together (rename (westBridge h) (treeRecipe h)) (addRecipe (eastOut h) (westOut h) (trunkOut h))))

theorem treeLen (h : ℕ) : (treeRecipe h).edges.length + 7 ≤ 13*2^h+512*adderCells h := by
  induction h with
  | zero => decide
  | succ h ih =>
    change (hide (together (rename (eastBridge h) (treeRecipe h))
      (together (rename (westBridge h) (treeRecipe h)) (addRecipe (eastOut h) (westOut h) (trunkOut h))))).edges.length + 7 ≤ _
    rw [hideLen,togetherLen,togetherLen,renameLen,renameLen,adderCells,pow_succ]
    have p := addRecipeLen (eastOut h) (westOut h) (trunkOut h)
    omega

theorem treeWidth (h : ℕ) : (treeRecipe h).edges.length ≤ 1037*2^h := by
  have p := treeLen h
  have q := adderCellBound h
  omega

def rawVotes {n : ℕ} (a : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (a i).toNat

theorem treeSplit (h : ℕ) (a : Fin (2^(h+1)) → Bool) :
    rawVotes a = rawVotes (a ∘ eastInput h) + rawVotes (a ∘ westInput h) := by
  unfold rawVotes
  rw [← Fintype.sum_equiv (splitPowers h) (fun i => (a (splitPowers h i)).toNat) _ (fun _ => rfl)]
  rw [Fin.sum_univ_add]
  rfl

theorem treeSpec (h : ℕ) (f : TreePorts h → Fin 3) :
    satisfied (treeRecipe h) f ↔ typedAt f Sum.inl ∧ typedAt f Sum.inr ∧
      bitsNumber (bitsAt f Sum.inr) = rawVotes (bitsAt f Sum.inl) := by
  induction h with
  | zero =>
    change satisfied (together (colorAvoidRecipe (Sum.inl 0) 2) (eqRecipe (Sum.inl 0) (Sum.inr 0))) f ↔
      typedAt f (Sum.inl : Fin 1 → _) ∧ typedAt f (Sum.inr : Fin 1 → _) ∧
      bitsNumber (bitsAt f (Sum.inr : Fin 1 → _)) = rawVotes (bitsAt f (Sum.inl : Fin 1 → _))
    simp only [togetherSpec,avoidRecipeSpec,eqRecipeSpec,typedAt,bitsAt,
      bitsNumber,rawVotes,Fin.sum_univ_one,Function.comp_apply,Fin.val_zero,pow_zero,one_mul]
    constructor
    · rintro ⟨p,q⟩
      refine ⟨fun i => by have : i = 0 := Fin.ext (by have := i.isLt; omega); simpa [this] using p,?_⟩
      refine ⟨fun i => by have : i = 0 := Fin.ext (by have := i.isLt; omega); simpa [this,← q] using p,?_⟩
      rw [q]
    · rintro ⟨p,q,eq⟩
      refine ⟨p 0,?_⟩
      have hA := bitNormalize _ (p 0)
      have hB := bitNormalize _ (q 0)
      have e : readBit (f (Sum.inl 0)) = readBit (f (Sum.inr 0)) := by
        cases a : readBit (f (Sum.inl 0)) <;> cases b : readBit (f (Sum.inr 0)) <;> simp [a,b] at eq ⊢
      exact hA.trans ((congrArg bitCol e).trans hB.symm)
  | succ h ih =>
    change satisfied (hide (together (rename (eastBridge h) (treeRecipe h))
      (together (rename (westBridge h) (treeRecipe h)) (addRecipe (eastOut h) (westOut h) (trunkOut h))))) f ↔ _
    rw [hideSpec]
    simp only [togetherSpec,renameSpec,ih]
    constructor
    · rintro ⟨z,⟨et,eo,ev⟩,⟨wt,wo,wv⟩,merge⟩
      let g := Sum.elim f z
      have p := (addNumeric (eastOut h) (westOut h) (trunkOut h) g eo wo).mp merge
      refine ⟨fun i => ?_,p.1,?_⟩
      · obtain ⟨j,rfl⟩ := (splitPowers h).surjective i
        refine Fin.addCases (fun k => et k) (fun k => wt k) j
      · have val := p.2
        change bitsNumber (bitsAt f Sum.inr) =
          bitsNumber (bitsAt (g ∘ eastBridge h) Sum.inr) + bitsNumber (bitsAt (g ∘ westBridge h) Sum.inr) at val
        rw [ev,wv] at val
        exact val.trans (treeSplit h (bitsAt f Sum.inl)).symm
    · rintro ⟨types,typedOut,value⟩
      let A := rawVotes ((bitsAt f Sum.inl) ∘ eastInput h)
      let B := rawVotes ((bitsAt f Sum.inl) ∘ westInput h)
      have fit {a : Fin (2^h) → Bool} : rawVotes a < 2^(h+1) := by
        have ub : rawVotes a ≤ 2^h := by
          unfold rawVotes
          calc
            _ ≤ ∑ _ : Fin (2^h), 1 := Finset.sum_le_sum (fun i _ => by cases (a i) <;> decide)
            _ = _ := by simp
        rw [pow_succ]
        have pos : 0 < (2:ℕ)^h := by positivity
        omega
      let l (i : Fin (h+1)) := bitCol (bitsOf A i)
      let r (i : Fin (h+1)) := bitCol (bitsOf B i)
      let z : Fin ((h+1)+(h+1)) → Fin 3 := Fin.addCases l r
      let g := Sum.elim f z
      have leq (i : Fin (h+1)) : g (eastOut h i) = l i := by simp [g,eastOut,z]
      have req (i : Fin (h+1)) : g (westOut h i) = r i := by
        change Fin.addCases l r (Fin.natAdd (h+1) i) = r i
        exact Fin.addCases_right i
      have ls : bitsAt g (eastOut h) = bitsOf A := by
        funext i
        change readBit (g (eastOut h i)) = _
        rw [leq,readBitCol]
      have rs : bitsAt g (westOut h) = bitsOf B := by
        funext i
        change readBit (g (westOut h i)) = _
        rw [req,readBitCol]
      have typedL : typedAt g (eastOut h) := fun i => (leq i).symm ▸ typedColor
      have typedR : typedAt g (westOut h) := fun i => (req i).symm ▸ typedColor
      have av : bitsNumber (bitsAt g (eastOut h)) = A := by rw [ls]; exact bitsOfValue A fit
      have bv : bitsNumber (bitsAt g (westOut h)) = B := by rw [rs]; exact bitsOfValue B fit
      refine ⟨z,⟨fun i => types (eastInput h i),typedL,av⟩,
        ⟨fun i => types (westInput h i),typedR,bv⟩,?_⟩
      apply (addNumeric (eastOut h) (westOut h) (trunkOut h) g typedL typedR).mpr
      refine ⟨typedOut,?_⟩
      change bitsNumber (bitsAt f Sum.inr) = bitsNumber (bitsAt g (eastOut h)) + bitsNumber (bitsAt g (westOut h))
      rw [av,bv]
      exact value.trans (treeSplit h (bitsAt f Sum.inl))

noncomputable def hideType {α β : Type*} [Fintype β] (T : Template (α ⊕ β)) : Template α :=
  hide (rename (Sum.map id (Fintype.equivFin β)) T)

theorem hideTypeSpec {α β : Type*} [Fintype β] (T : Template (α ⊕ β)) (f : α → Fin 3) :
    satisfied (hideType T) f ↔ ∃ z : β → Fin 3, satisfied T (Sum.elim f z) := by
  let e := Fintype.equivFin β
  have tr (z : Fin (Fintype.card β) → Fin 3) :
      Sum.elim f z ∘ Sum.map id e = Sum.elim f (z ∘ e) := by
    funext a
    cases a <;> rfl
  simp only [hideType,hideSpec,renameSpec]
  change (∃ z, satisfied T (Sum.elim f z ∘ Sum.map id e)) ↔ _
  simp only [tr]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨z ∘ e,h⟩
  · rintro ⟨z,h⟩
    refine ⟨z ∘ e.symm,?_⟩
    have eq : (z ∘ e.symm) ∘ e = z := by funext a; simp
    rwa [eq]

theorem hideTypeLen {α β : Type*} [Fintype β] (T : Template (α ⊕ β)) :
    (hideType T).edges.length = T.edges.length := by simp [hideType,hideLen,renameLen]

def checks {α : Type*} {n : ℕ} (a : Fin n → α) : Template α :=
  allOf (List.ofFn (fun i => colorAvoidRecipe (a i) 2))

theorem checksSpec {α : Type*} {n : ℕ} (a : Fin n → α) (f : α → Fin 3) :
    satisfied (checks a) f ↔ typedAt f a := by
  rw [checks,allSat]
  constructor
  · intro h i
    exact (avoidRecipeSpec _ _ _).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact (avoidRecipeSpec _ _ _).mpr (h i)

theorem checksLen {α : Type*} {n : ℕ} (a : Fin n → α) :
    (checks a).edges.length ≤ n := by
  unfold checks
  have b := allLenBound (List.ofFn (fun i => colorAvoidRecipe (a i) 2)) 1
    (fun p h => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; rfl)
  simpa using b

def voteRecipe {α : Type*} (q : Fin 3) (present : Bool) (x v t : α) : Template α :=
  if present then together (colorAvoidRecipe t 2) (together (colorAvoidRecipe v 2)
    (together (testRecipe q x t) (andRecipe v t v)))
  else fixedRecipe v false

theorem voteLen {α : Type*} (q : Fin 3) (p : Bool) (x v t : α) :
    (voteRecipe q p x v t).edges.length ≤ 20 := by
  fin_cases q <;> cases p <;>
    simp [voteRecipe,togetherLen,colorAvoidRecipe,testRecipe,andRecipe,fixedRecipe,fromEdges,testEdges,andEdges,plain]

theorem voteSound {α : Type*} (q : Fin 3) (p : Bool) (x v t : α) (f : α → Fin 3)
    (h : satisfied (voteRecipe q p x v t) f) :
    f v ≠ 2 ∧ (readBit (f v) = true → p = true ∧ f x = q) := by
  cases p
  · have off := (fixedRecipeSpec v false f).mp h
    rw [off,readBitCol]
    exact ⟨typedColor,by simp⟩
  · change satisfied (together (colorAvoidRecipe t 2) (together (colorAvoidRecipe v 2)
      (together (testRecipe q x t) (andRecipe v t v)))) f at h
    rw [togetherSpec,togetherSpec,togetherSpec,avoidRecipeSpec,avoidRecipeSpec] at h
    obtain ⟨ct,cv,test,ok⟩ := h
    refine ⟨cv,fun on => ⟨rfl,?_⟩⟩
    have eq := (andRecipeSpec v t v f _ _ _ (bitNormalize _ cv) (bitNormalize _ ct) (bitNormalize _ cv)).mp ok
    have tt : readBit (f t) = true := by simpa [on] using eq.symm
    exact ((testRecipeSpec q x t f _ (bitNormalize _ ct)).mp test).mp tt

theorem voteComplete {α : Type*} (q : Fin 3) (p : Bool) (x v t : α) (f : α → Fin 3)
    (test : f t = bitCol (decide (f x = q))) (vt : f v ≠ 2)
    (good : readBit (f v) = true → p = true ∧ f x = q) :
    satisfied (voteRecipe q p x v t) f := by
  cases p
  · apply (fixedRecipeSpec v false f).mpr
    have eq : readBit (f v) = false := by cases h : readBit (f v) <;> simp_all
    exact (bitNormalize _ vt).trans (congrArg bitCol eq)
  · unfold voteRecipe
    rw [ite_eq_left rfl,togetherSpec,togetherSpec,togetherSpec,avoidRecipeSpec,avoidRecipeSpec]
    refine ⟨test.symm ▸ typedColor,vt,?_ ,?_⟩
    · exact (testRecipeSpec q x t f _ test).mpr (by simp)
    · apply (andRecipeSpec v t v f _ _ _ (bitNormalize _ vt) test (bitNormalize _ vt)).mpr
      cases hb : readBit (f v)
      · rfl
      · simp [(good hb).2]

theorem rawVotesUpper {n : ℕ} (u : Fin n → Bool) : rawVotes u ≤ n := by
  unfold rawVotes
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum (fun i _ => by cases u i <;> decide)
    _ = _ := by simp

def padBits {d w : ℕ} (a : Fin w → Bool) (i : Fin d) : Bool :=
  if h : i.val < w then a ⟨i.val,h⟩ else false

theorem padNumber {d w : ℕ} (le : w ≤ d) (a : Fin w → Bool) :
    bitsNumber (padBits (d:=d) a) = bitsNumber a := by
  let e : Fin (w+(d-w)) ≃ Fin d := finCongr (by omega)
  unfold bitsNumber
  rw [← Fintype.sum_equiv e (fun i => (2:ℕ)^(e i).val * (padBits a (e i)).toNat) _ (fun _ => rfl),
    Fin.sum_univ_add]
  have p : (∑ i : Fin w, (2:ℕ)^(e (i.castAdd (d-w))).val *
      (padBits a (e (i.castAdd (d-w)))).toNat) = ∑ i : Fin w, 2^i.val*(a i).toNat := by
    exact Finset.sum_congr rfl (fun i _ => by simp [e,padBits,i.isLt])
  have q : (∑ i : Fin (d-w), (2:ℕ)^(e (i.natAdd w)).val * (padBits a (e (i.natAdd w))).toNat) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : ¬w+i.val < w := by omega
    simp [e,padBits,hi]
  rw [p,q,add_zero]

theorem numberLast {w : ℕ} (a : Fin (w+1) → Bool) :
    bitsNumber a = bitsNumber (a ∘ Fin.castSucc) + 2^w * (a (Fin.last w)).toNat := by
  unfold bitsNumber
  rw [Fin.sum_univ_castSucc]
  rfl

abbrev AccTmp (h : ℕ) := (Fin (2^h) × Bool) ⊕ (Fin (h+1) ⊕ Bool)

def tmpVote {α : Type*} {h : ℕ} (i : Fin (2^h)) : α ⊕ AccTmp h := Sum.inr (Sum.inl (i,false))
def tmpTest {α : Type*} {h : ℕ} (i : Fin (2^h)) : α ⊕ AccTmp h := Sum.inr (Sum.inl (i,true))
def tmpSum {α : Type*} {h : ℕ} (i : Fin (h+1)) : α ⊕ AccTmp h := Sum.inr (Sum.inr (Sum.inl i))
def tmpZero {α : Type*} {h : ℕ} : α ⊕ AccTmp h := Sum.inr (Sum.inr (Sum.inr false))
def tmpOver {α : Type*} {h : ℕ} : α ⊕ AccTmp h := Sum.inr (Sum.inr (Sum.inr true))

def padWire {α : Type*} {h d : ℕ} (i : Fin d) : α ⊕ AccTmp h :=
  if hi : i.val < h+1 then tmpSum ⟨i.val,hi⟩ else tmpZero

def outWire {α : Type*} {h d : ℕ} (a : Fin d → α) : Fin (d+1) → α ⊕ AccTmp h :=
  Fin.lastCases tmpOver (Sum.inl ∘ a)

def accCore {α : Type*} {h d : ℕ} (q : Fin 3) (port : Fin (2^h) → α)
    (present : Fin (2^h) → Bool) (before after : Fin d → α) : Template (α ⊕ AccTmp h) :=
  allOf [
    checks (Sum.inl ∘ before),fixedRecipe tmpZero false,fixedRecipe tmpOver false,
    allOf (List.ofFn (fun i => voteRecipe q (present i) (Sum.inl (port i)) (tmpVote i) (tmpTest i))),
    rename (Sum.elim tmpVote tmpSum) (treeRecipe h),
    addRecipe (Sum.inl ∘ before) padWire (outWire after)]

noncomputable def accumulator {α : Type*} {h d : ℕ} (q : Fin 3) (port : Fin (2^h) → α)
    (present : Fin (2^h) → Bool) (before after : Fin d → α) : Template α :=
  hideType (accCore q port present before after)

theorem accumulatorLen {α : Type*} {h d : ℕ} (q : Fin 3) (port : Fin (2^h) → α)
    (present : Fin (2^h) → Bool) (before after : Fin d → α) :
    (accumulator q port present before after).edges.length ≤ 11+513*d+1057*2^h := by
  classical
  unfold accumulator accCore
  simp only [hideTypeLen,allLength,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,renameLen]
  have votes (x : List (Template (α ⊕ AccTmp h)))
      (eq : x = List.ofFn (fun i => voteRecipe q (present i) (Sum.inl (port i)) (tmpVote i) (tmpTest i))) :
      (x.map (fun G => G.edges.length)).sum ≤ 20*2^h := by
    rw [← allLength,eq]
    exact (allLenBound _ 20 (fun t mm => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mm; exact voteLen _ _ _ _ _)).trans_eq
      (by rw [List.length_ofFn])
  have k := checksLen (Sum.inl ∘ before : Fin d → α ⊕ AccTmp h)
  have t := treeWidth h
  have a := addRecipeLen (Sum.inl ∘ before) (padWire (h:=h)) (outWire after)
  have v := votes _ rfl
  have z : (fixedRecipe (tmpZero (α:=α) (h:=h)) false).edges.length = 2 := rfl
  have o : (fixedRecipe (tmpOver (α:=α) (h:=h)) false).edges.length = 2 := rfl
  rw [z,o]
  omega

theorem allSatCons {α : Type*} (T : Template α) (Ts : List (Template α)) (f : α → Fin 3) :
    satisfied (allOf (T::Ts)) f ↔ satisfied T f ∧ satisfied (allOf Ts) f :=
  togetherSpec T (allOf Ts) f

theorem allSatNil {α : Type*} (f : α → Fin 3) : satisfied (allOf ([] : List (Template α))) f :=
  (allSat _ f).mpr (by simp)

theorem accCoreParts {α : Type*} {h d : ℕ} (q : Fin 3) (port : Fin (2^h) → α)
    (present : Fin (2^h) → Bool) (before after : Fin d → α) (g : α ⊕ AccTmp h → Fin 3) :
    satisfied (accCore q port present before after) g ↔
      typedAt g (Sum.inl ∘ before) ∧ g tmpZero = bitCol false ∧ g tmpOver = bitCol false ∧
      (∀ i, satisfied (voteRecipe q (present i) (Sum.inl (port i)) (tmpVote i) (tmpTest i)) g) ∧
      (typedAt g tmpVote ∧ typedAt g tmpSum ∧ bitsNumber (bitsAt g tmpSum) = rawVotes (bitsAt g tmpVote)) ∧
      satisfied (addRecipe (Sum.inl ∘ before) padWire (outWire after)) g := by
  simp only [accCore,allSatCons,checksSpec,fixedRecipeSpec,renameSpec,treeSpec,allSatNil,and_true]
  have vx : satisfied (allOf (List.ofFn (fun i => voteRecipe q (present i) (Sum.inl (port i))
      (tmpVote i) (tmpTest i)))) g ↔ ∀ i,
      satisfied (voteRecipe q (present i) (Sum.inl (port i)) (tmpVote i) (tmpTest i)) g := by
    rw [allSat]
    constructor
    · intro p i
      exact p _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · intro p K hK
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hK
      exact p i
  rw [vx]
  rfl

theorem accPad {α : Type*} {h d : ℕ} (g : α ⊕ AccTmp h → Fin 3)
    (bz : g tmpZero = bitCol false) (le : h+1 ≤ d) (s : typedAt g tmpSum) :
    typedAt g (padWire : Fin d → α ⊕ AccTmp h) ∧
      bitsNumber (bitsAt g (padWire : Fin d → α ⊕ AccTmp h)) = bitsNumber (bitsAt g tmpSum) := by
  constructor
  · intro i
    unfold padWire
    split
    · exact s _
    · exact bz.symm ▸ typedColor
  · have eq : bitsAt g (padWire : Fin d → α ⊕ AccTmp h) = padBits (bitsAt g tmpSum) := by
      funext i
      unfold bitsAt padWire padBits
      by_cases good : i.val < h+1
      · simp only [Function.comp_apply,dite_eq_left good]
      · simp only [Function.comp_apply,dite_eq_right good,bz,readBitCol]
    rw [eq,padNumber le]

theorem accOut {α : Type*} {h d : ℕ} (g : α ⊕ AccTmp h → Fin 3) (a : Fin d → α)
    (bz : g tmpOver = bitCol false) :
    bitsNumber (bitsAt g (outWire a)) = bitsNumber (bitsAt g (Sum.inl ∘ a)) := by
  rw [numberLast]
  have eq : bitsAt g (outWire a) ∘ Fin.castSucc = bitsAt g (Sum.inl ∘ a) := by
    funext j
    simp [bitsAt,outWire]
  rw [eq]
  simp [bitsAt,outWire,bz,readBitCol]

theorem accOutputTyped {α : Type*} {h d : ℕ} (g : α ⊕ AccTmp h → Fin 3)
    (a : Fin d → α) (bz : g tmpOver = bitCol false) (typed : typedAt g (Sum.inl ∘ a)) :
    typedAt g (outWire a) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [outWire,bz] using (typedColor (b:=false))
  · simpa [outWire] using typed j

theorem accumulatorSpec {α : Type*} {h d : ℕ} (le : h+1 ≤ d) (q : Fin 3) (port : Fin (2^h) → α)
    (present : Fin (2^h) → Bool) (before after : Fin d → α) (f : α → Fin 3) :
    satisfied (accumulator q port present before after) f ↔
      typedAt f before ∧ typedAt f after ∧ ∃ x : Fin (2^h) → Bool,
        (∀ i, x i = true → present i = true ∧ f (port i) = q) ∧
        bitsNumber (bitsAt f after) = bitsNumber (bitsAt f before) + rawVotes x := by
  classical
  rw [accumulator,hideTypeSpec]
  constructor
  · rintro ⟨z,hz⟩
    let g := Sum.elim f z
    obtain ⟨beforeT,bz,bo,votes,vp,step⟩ := (accCoreParts q port present before after g).mp hz
    have ⟨pt,pv⟩ := accPad g bz le vp.2.1
    have ⟨ct,cv⟩ := (addNumeric (Sum.inl ∘ before) (padWire (h:=h)) (outWire after) g beforeT pt).mp step
    rw [accOut g after bo,pv,vp.2.2] at cv
    refine ⟨beforeT,fun i => ?_,bitsAt g tmpVote,fun i => (voteSound q _ _ _ _ g (votes i)).2,cv⟩
    have eq := ct i.castSucc
    simpa [outWire,g] using eq
  · rintro ⟨beforeT,afterT,x,permissions,eq⟩
    have fit : rawVotes x < 2^(h+1) := by
      rw [pow_succ]
      have a := rawVotesUpper x
      have pp : 0 < (2:ℕ)^h := by positivity
      omega
    let z : AccTmp h → Fin 3 :=
      Sum.elim (fun p => bitCol (if p.2 then decide (f (port p.1) = q) else x p.1))
        (Sum.elim (fun i => bitCol (bitsOf (rawVotes x) i)) (fun _ => bitCol false))
    let g := Sum.elim f z
    have zero : g tmpZero = bitCol false := rfl
    have over : g tmpOver = bitCol false := rfl
    have vt : typedAt g tmpVote := fun _ => typedColor
    have st : typedAt g tmpSum := fun _ => typedColor
    have vr (i : Fin (2^h)) : bitsAt g tmpVote i = x i := readBitCol _
    have sr : bitsAt g tmpSum = bitsOf (rawVotes x) := funext (fun _ => readBitCol _)
    have eqV : bitsAt g tmpVote = x := funext vr
    have revealed : bitsNumber (bitsAt g tmpSum) = rawVotes (bitsAt g tmpVote) := by
      rw [sr,eqV,bitsOfValue _ fit]
    have ⟨pt,pv⟩ := accPad g zero le st
    refine ⟨z,(accCoreParts q port present before after g).mpr ⟨beforeT,zero,over,?_,⟨vt,st,revealed⟩,?_⟩⟩
    · intro i
      exact voteComplete q (present i) _ _ _ g rfl (vt i) (by rw [show readBit (g (tmpVote i)) = x i from vr i]; exact permissions i)
    · apply (addNumeric (Sum.inl ∘ before) (padWire (h:=h)) (outWire after) g beforeT pt).mpr
      refine ⟨accOutputTyped g after over afterT,?_⟩
      rw [accOut g after over,pv,revealed,eqV]
      exact eq

section Pack
variable {blocks exposed width : ℕ} {α : Type*}
variable (T : Fin blocks → Template (Bool × α)) (outPins : Fin exposed → α) (defaultPin : α)

abbrev Global :=
  (ℕ × (Fin 3 ⊕ α)) ⊕ (Σ i : Fin blocks, Fin (T i).aux)

def pubVar (b : ℕ) (a : α) : Global T := Sum.inl (b,Sum.inr a)
def pubPal (b : ℕ) (a : Fin 3) : Global T := Sum.inl (b,Sum.inl a)

def translate (b : Fin blocks) : Wire (Bool × α) (T b).aux → Global T
  | .inl a => pubPal T b.val a
  | .inr (.inl (s,a)) => pubVar T (b.val + s.toNat) a
  | .inr (.inr j) => Sum.inr ⟨b,j⟩

def palEdges (b : ℕ) : List (Global T × Global T) :=
  [(pubPal T b 0,pubPal T b 1),(pubPal T b 0,pubPal T b 2),(pubPal T b 1,pubPal T b 2),
   (pubPal T b 0,pubPal T (b+1) 1),(pubPal T b 0,pubPal T (b+1) 2),
   (pubPal T b 1,pubPal T (b+1) 0),(pubPal T b 1,pubPal T (b+1) 2),
   (pubPal T b 2,pubPal T (b+1) 0),(pubPal T b 2,pubPal T (b+1) 1)]

def assembled (b : Fin blocks) : List (Global T × Global T) :=
  palEdges T b.val ++ (T b).edges.map (Prod.map (translate T b) (translate T b))

def slotEdge (b : Fin blocks) (i : Fin width) : Option (Global T × Global T) :=
  if exposed ≤ i.val then (assembled T b)[i.val-exposed]? else none

def slotActive (b : Fin blocks) (i : Fin width) : Bool :=
  (slotEdge (exposed:=exposed) T b i).isSome

def slotTag (c : Cell blocks width) : Global T :=
  let (b,i,k) := c
  match slotEdge (exposed:=exposed) T b i with
  | some (a,z) => if k=0 then a else z
  | none => if h : i.val < exposed then pubVar T b.val (outPins ⟨i.val,h⟩) else pubVar T b.val defaultPin

def labelScope : Global T → ℕ
  | .inl (b,_) => b
  | .inr x => x.1.val

theorem edgeScoped (b : Fin blocks) (z : Global T × Global T) (h : z ∈ assembled T b) :
    b.val ≤ labelScope T z.1 ∧ labelScope T z.1 ≤ b.val+1 ∧
      b.val ≤ labelScope T z.2 ∧ labelScope T z.2 ≤ b.val+1 := by
  have local' (a : Wire (Bool × α) (T b).aux) :
      b.val ≤ labelScope T (translate T b a) ∧ labelScope T (translate T b a) ≤ b.val+1 := by
    rcases a with a | (⟨s,a⟩ | a)
    · simp [translate,labelScope,pubPal]
    · cases s <;> simp [translate,labelScope,pubVar]
    · simp [translate,labelScope]
  rcases List.mem_append.mp h with pal | body
  · simp only [palEdges,List.mem_cons,List.mem_nil_iff,or_false] at pal
    rcases pal with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [labelScope,pubPal]
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp body
    exact ⟨(local' v.1).1,(local' v.1).2,(local' v.2).1,(local' v.2).2⟩

theorem slotScoped (c : Cell blocks width) :
    which c ≤ labelScope T (slotTag T outPins defaultPin c) ∧
      labelScope T (slotTag T outPins defaultPin c) ≤ which c+1 := by
  obtain ⟨b,i,k⟩ := c
  cases eq : slotEdge (exposed:=exposed) T b i with
  | none => by_cases q : i.val < exposed <;> simp [slotTag,eq,q,which,labelScope,pubVar]
  | some z =>
    have mem : z ∈ assembled T b := by
      unfold slotEdge at eq
      split at eq
      · exact List.mem_of_getElem? eq
      · cases eq
    obtain ⟨l,r⟩ := z
    obtain ⟨a,c,d,e⟩ := edgeScoped T b (l,r) mem
    by_cases q : k = 0
    · simpa [slotTag,eq,q,which] using And.intro a c
    · simpa [slotTag,eq,q,which] using And.intro d e

theorem slotLocal (a c : Cell blocks width) (eq : slotTag T outPins defaultPin a = slotTag T outPins defaultPin c) :
    which a ≤ which c+1 ∧ which c ≤ which a+1 := by
  have h := slotScoped T outPins defaultPin a
  have j := slotScoped T outPins defaultPin c
  rw [eq] at h
  omega

theorem exposedTag (le : exposed ≤ width) (b : Fin blocks) (i : Fin exposed) :
    slotTag T outPins defaultPin (b,i.castLE le,0) = pubVar T b.val (outPins i) := by
  have small : ¬exposed ≤ i.val := not_le_of_gt i.isLt
  simp [slotTag,slotEdge,small,i.isLt]

theorem slotSpec (size : ∀ b : Fin blocks, exposed+(assembled T b).length ≤ width)
    (c : Global T → Fin 3) :
    allowed (slotTag (width:=width) T outPins defaultPin) (slotActive (exposed:=exposed) T) c ↔
      ∀ b, properList (assembled T b) c := by
  constructor
  · intro yes b e he
    obtain ⟨j,hj,h⟩ := List.getElem_of_mem he
    let idx : Fin width := ⟨exposed+j,by have := size b; omega⟩
    have eq : slotEdge (exposed:=exposed) T b idx = some e := by
      unfold slotEdge idx
      simp [hj,h]
    have hit := yes b idx (by simp [slotActive,eq])
    simpa [slotTag,eq] using hit
  · intro all b i act
    unfold slotActive at act
    cases eq : slotEdge (exposed:=exposed) T b i with
    | none => simp [eq] at act
    | some e =>
      have mem : e ∈ assembled T b := by
        unfold slotEdge at eq
        split at eq
        · exact List.mem_of_getElem? eq
        · contradiction
      simpa [slotTag,eq] using all b e mem

theorem eachPal (b : Fin blocks) (c : Global T → Fin 3) (valid : properList (palEdges T b.val) c) :
    Function.Injective (fun i : Fin 3 => c (pubPal T b.val i)) := by
  have a := valid (pubPal T b.val 0,pubPal T b.val 1) (by simp [palEdges])
  have d := valid (pubPal T b.val 0,pubPal T b.val 2) (by simp [palEdges])
  have e := valid (pubPal T b.val 1,pubPal T b.val 2) (by simp [palEdges])
  intro i j eq
  fin_cases i <;> fin_cases j <;> try rfl
  · exact (a eq).elim
  · exact (d eq).elim
  · exact (a eq.symm).elim
  · exact (e eq).elim
  · exact (d eq.symm).elim
  · exact (e eq.symm).elim

theorem nextPal (b : Fin blocks) (c : Global T → Fin 3) (valid : properList (palEdges T b.val) c)
    (i : Fin 3) : c (pubPal T (b.val+1) i) = c (pubPal T b.val i) := by
  fin_cases i
  · exact outsideThePair _ _ _ _ (valid (pubPal T b.val 1,pubPal T b.val 2) (by simp [palEdges]))
      (valid (pubPal T b.val 1,pubPal T (b.val+1) 0) (by simp [palEdges])).symm
      (valid (pubPal T b.val 2,pubPal T (b.val+1) 0) (by simp [palEdges])).symm
      (valid (pubPal T b.val 0,pubPal T b.val 1) (by simp [palEdges]))
      (valid (pubPal T b.val 0,pubPal T b.val 2) (by simp [palEdges]))
  · exact outsideThePair _ _ _ _ (valid (pubPal T b.val 0,pubPal T b.val 2) (by simp [palEdges]))
      (valid (pubPal T b.val 0,pubPal T (b.val+1) 1) (by simp [palEdges])).symm
      (valid (pubPal T b.val 2,pubPal T (b.val+1) 1) (by simp [palEdges])).symm
      (valid (pubPal T b.val 0,pubPal T b.val 1) (by simp [palEdges])).symm
      (valid (pubPal T b.val 1,pubPal T b.val 2) (by simp [palEdges]))
  · exact outsideThePair _ _ _ _ (valid (pubPal T b.val 0,pubPal T b.val 1) (by simp [palEdges]))
      (valid (pubPal T b.val 0,pubPal T (b.val+1) 2) (by simp [palEdges])).symm
      (valid (pubPal T b.val 1,pubPal T (b.val+1) 2) (by simp [palEdges])).symm
      (valid (pubPal T b.val 0,pubPal T b.val 2) (by simp [palEdges])).symm
      (valid (pubPal T b.val 1,pubPal T b.val 2) (by simp [palEdges])).symm

theorem normalizedPack (positive : 0 < blocks) (c : Global T → Fin 3)
    (ok : ∀ b, properList (assembled T b) c) :
    ∃ π : Equiv.Perm (Fin 3), ∀ b : Fin blocks, satisfied (T b)
      (fun x => π (c (pubVar T (b.val + x.1.toNat) x.2))) := by
  have hp (b : Fin blocks) : properList (palEdges T b.val) c :=
    ((properListAppend _ _ c).mp (ok b)).1
  let root : Fin blocks := ⟨0,positive⟩
  let pal' (i : Fin 3) := c (pubPal T 0 i)
  let π := (Equiv.ofBijective pal' ⟨eachPal T root c (hp root),
    Finite.injective_iff_surjective.mp (eachPal T root c (hp root))⟩).symm
  have uniform (n : ℕ) (lt : n ≤ blocks) (a : Fin 3) : c (pubPal T n a) = pal' a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let b : Fin blocks := ⟨n,by omega⟩
      exact (nextPal T b c (hp b) a).trans (ih (by omega))
  refine ⟨π,fun b => ⟨fun i => π (c (Sum.inr ⟨b,i⟩)),?_⟩⟩
  have body := (mapEdges (translate T b) (T b).edges c).mp ((properListAppend _ _ c).mp (ok b)).2
  have tr (z : Wire (Bool × α) (T b).aux) :
      wireColor (fun x => π (c (pubVar T (b.val + x.1.toNat) x.2))) (fun i => π (c (Sum.inr ⟨b,i⟩))) z =
        π (c (translate T b z)) := by
    rcases z with a | (⟨s,a⟩ | i)
    · change a = π (c (pubPal T b.val a))
      rw [uniform b.val (Nat.le_of_lt b.isLt) a]
      exact (π.apply_symm_apply _).symm
    · rfl
    · rfl
  intro e he eq
  exact body e he (π.injective (by simpa only [tr,Function.comp_apply] using eq))

theorem fillPack (f : ℕ → α → Fin 3)
    (ok : ∀ b : Fin blocks, satisfied (T b) (fun x => f (b.val+x.1.toNat) x.2)) :
    ∃ c : Global T → Fin 3, (∀ b, properList (assembled T b) c) ∧ ∀ b a, c (pubVar T b a) = f b a := by
  classical
  choose u hu using ok
  let c : Global T → Fin 3 := Sum.elim (fun x => x.2.elim id (f x.1)) (fun v => u v.1 v.2)
  refine ⟨c,fun b => (properListAppend _ _ c).mpr ⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro e he
    simp only [palEdges,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [c,pubPal]
  · apply (mapEdges (translate T b) _ c).mpr
    have eq : c ∘ translate T b = wireColor (fun x => f (b.val+x.1.toNat) x.2) (u b) := by
      funext a
      rcases a with _ | (⟨s,p⟩|_) <;> rfl
    exact eq.symm ▸ hu b

end Pack

abbrev Key (h d : ℕ) := Fin (2^h) ⊕ Fin 3 × Fin d

def inputKey {h d : ℕ} (i : Fin (2^h)) : Bool × Key h d := (false,Sum.inl i)
def stateKey {h d : ℕ} (q : Fin 3) (side : Bool) (i : Fin d) : Bool × Key h d := (side,Sum.inr (q,i))
def hereKey {h d : ℕ} (q : Fin 3) : Fin d → Bool × Key h d := stateKey q false
def thereKey {h d : ℕ} (q : Fin 3) : Fin d → Bool × Key h d := stateKey q true

def lockedBits {α : Type*} {d : ℕ} (a : Fin d → α) (z : ℕ) : Template α :=
  allOf (List.ofFn (fun j => fixedRecipe (a j) (bitsOf z j)))

theorem lockSpec {α : Type*} {d : ℕ} (a : Fin d → α) (z : ℕ) (f : α → Fin 3) :
    satisfied (lockedBits a z) f ↔ ∀ i, f (a i) = bitCol (bitsOf z i) := by
  rw [lockedBits,allSat]
  constructor
  · intro p i
    exact (fixedRecipeSpec _ _ _).mp (p _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro p K hK
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hK
    exact (fixedRecipeSpec _ _ _).mpr (p i)

theorem lockLen {α : Type*} {d : ℕ} (a : Fin d → α) (z : ℕ) :
    (lockedBits a z).edges.length ≤ 2*d := by
  have h := allLenBound (List.ofFn (fun j => fixedRecipe (a j) (bitsOf z j))) 2
    (fun s mem => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem; rfl)
  simpa only [lockedBits,List.length_ofFn] using h

def blockPos {B h : ℕ} (b : Fin B) (i : Fin (2^h)) : Fin (B*2^h) := finProdFinEquiv (b,i)

def usedInput {B h : ℕ} (n : ℕ) (b : Fin B) (i : Fin (2^h)) : Bool :=
  decide ((blockPos b i).val < n)

noncomputable def counterPart {B h d : ℕ} (n r : ℕ) (b : Fin B) (q : Fin 3) :
    Template (Bool × Key h d) :=
  allOf [
    accumulator q inputKey (usedInput n b) (hereKey q) (thereKey q),
    (if b.val=0 then lockedBits (hereKey q) 0 else plain []),
    (if b.val+1=B then lockedBits (thereKey q) r else plain [])]

noncomputable def counter {B h d : ℕ} (n r : ℕ) (b : Fin B) : Template (Bool × Key h d) :=
  allOf [counterPart n r b 0,counterPart n r b 1,counterPart n r b 2]

theorem counterPartLen {B h d : ℕ} (n r : ℕ) (b : Fin B) (q : Fin 3) :
    (counterPart (h:=h) (d:=d) n r b q).edges.length ≤ 11+517*d+1057*2^h := by
  have k := accumulatorLen (h:=h) (d:=d) q inputKey (usedInput n b) (hereKey q) (thereKey q)
  have a := lockLen (hereKey (h:=h) (d:=d) q) 0
  have z := lockLen (thereKey (h:=h) (d:=d) q) r
  have a' : (if b.val=0 then lockedBits (hereKey (h:=h) (d:=d) q) 0 else plain []).edges.length ≤ 2*d := by
    by_cases atStart : b.val=0
    · rw [ite_eq_left atStart]
      exact a
    · rw [ite_eq_right atStart]
      exact Nat.zero_le _
  have z' : (if b.val+1=B then lockedBits (thereKey (h:=h) (d:=d) q) r else plain []).edges.length ≤ 2*d := by
    by_cases atEnd : b.val+1=B
    · rw [ite_eq_left atEnd]
      exact z
    · rw [ite_eq_right atEnd]
      exact Nat.zero_le _
  simp only [counterPart,allLength,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

theorem counterLen {B h d : ℕ} (n r : ℕ) (b : Fin B) (room : 2^h ≤ d) (pos : 0 < d) :
    2^h+9+(counter (h:=h) (d:=d) n r b).edges.length ≤ 5000*d := by
  simp only [counter,allLength,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  have a := counterPartLen (h:=h) (d:=d) n r b 0
  have b' := counterPartLen (h:=h) (d:=d) n r b 1
  have c := counterPartLen (h:=h) (d:=d) n r b 2
  omega

def State (h d : ℕ) := ℕ → Key h d → Fin 3

def localState {B h d : ℕ} (f : State h d) (b : Fin B) : Bool × Key h d → Fin 3 :=
  fun x => f (b.val+x.1.toNat) x.2

def reading {h d : ℕ} (f : State h d) (b : ℕ) (q : Fin 3) : ℕ :=
  bitsNumber (fun i : Fin d => readBit (f b (Sum.inr (q,i))))

def portAt {n B h d : ℕ} (cap : n ≤ B*2^h) (f : State h d) (i : Fin n) : Fin 3 :=
  let a := finProdFinEquiv.symm (i.castLE cap)
  f a.1.val (Sum.inl a.2)

theorem counterSpec {B h d : ℕ} (n r : ℕ) (b : Fin B)
    (f : State h d) (le : h+1 ≤ d) :
    satisfied (counter n r b) (localState f b) ↔
      ∀ q : Fin 3,
      (∀ i : Fin d, f b.val (Sum.inr (q,i)) ≠ 2) ∧
      (∀ i : Fin d, f (b.val+1) (Sum.inr (q,i)) ≠ 2) ∧
      (∃ sel : Fin (2^h) → Bool, (∀ i, sel i = true →
        (blockPos b i).val < n ∧ f b.val (Sum.inl i) = q) ∧
        reading f (b.val+1) q = reading f b.val q + rawVotes sel) ∧
      (b.val = 0 → ∀ i : Fin d, f b.val (Sum.inr (q,i)) = bitCol (bitsOf 0 i)) ∧
      (b.val+1 = B → ∀ i : Fin d, f (b.val+1) (Sum.inr (q,i)) = bitCol (bitsOf r i)) := by
  have sub (q : Fin 3) : satisfied (counterPart n r b q) (localState f b) ↔
      (∀ i : Fin d, f b.val (Sum.inr (q,i)) ≠ 2) ∧
      (∀ i : Fin d, f (b.val+1) (Sum.inr (q,i)) ≠ 2) ∧
      (∃ sel : Fin (2^h) → Bool, (∀ i, sel i = true →
        (blockPos b i).val < n ∧ f b.val (Sum.inl i) = q) ∧
        reading f (b.val+1) q = reading f b.val q + rawVotes sel) ∧
      (b.val = 0 → ∀ i : Fin d, f b.val (Sum.inr (q,i)) = bitCol (bitsOf 0 i)) ∧
      (b.val+1 = B → ∀ i : Fin d, f (b.val+1) (Sum.inr (q,i)) = bitCol (bitsOf r i)) := by
    simp only [counterPart,allSatCons,accumulatorSpec le,allSatNil,and_true]
    have a : satisfied (if b.val=0 then lockedBits (hereKey q) 0 else plain []) (localState f b) ↔
        (b.val = 0 → ∀ i : Fin d, f b.val (Sum.inr (q,i)) = bitCol (bitsOf 0 i)) := by
      by_cases yes : b.val=0
      · simp [yes,lockSpec,hereKey,stateKey,localState]
      · rw [ite_eq_right yes]
        exact iff_of_true (allSatNil _) (fun h => (yes h).elim)
    have z : satisfied (if b.val+1=B then lockedBits (thereKey q) r else plain []) (localState f b) ↔
        (b.val+1 = B → ∀ i : Fin d, f (b.val+1) (Sum.inr (q,i)) = bitCol (bitsOf r i)) := by
      by_cases yes : b.val+1=B
      · simp [yes,lockSpec,thereKey,stateKey,localState]
      · rw [ite_eq_right yes]
        exact iff_of_true (allSatNil _) (fun h => (yes h).elim)
    rw [a,z]
    simp only [typedAt,bitsAt,localState,stateKey,inputKey,hereKey,thereKey,reading,
      usedInput,decide_eq_true_eq,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,and_assoc]
    rfl
  simp only [counter,allSatCons,allSatNil,and_true]
  constructor
  · intro ⟨a,b,c⟩ q
    fin_cases q
    · exact (sub 0).mp a
    · exact (sub 1).mp b
    · exact (sub 2).mp c
  · intro a
    exact ⟨(sub 0).mpr (a 0),(sub 1).mpr (a 1),(sub 2).mpr (a 2)⟩

def votePrefix {B h : ℕ} (sel : Fin B → Fin (2^h) → Bool) (k : ℕ) : ℕ :=
  ∑ b ∈ Finset.range k, if hb : b < B then rawVotes (sel ⟨b,hb⟩) else 0

theorem prefixStep {B h : ℕ} (sel : Fin B → Fin (2^h) → Bool) (b : Fin B) :
    votePrefix sel (b.val+1) = votePrefix sel b.val+rawVotes (sel b) := by
  unfold votePrefix
  rw [Finset.sum_range_succ,dite_eq_left b.isLt]

theorem prefixTotal {B h : ℕ} (sel : Fin B → Fin (2^h) → Bool) :
    votePrefix sel B = rawVotes (fun j : Fin (B*2^h) =>
      let a := finProdFinEquiv.symm j
      sel a.1 a.2) := by
  unfold votePrefix rawVotes
  have e : (∑ b ∈ Finset.range B, if hb : b < B then ∑ i, (sel ⟨b,hb⟩ i).toNat else 0) =
      ∑ b : Fin B, ∑ i, (sel b i).toNat := by
    apply Finset.sum_bij (fun i hi => (⟨i,Finset.mem_range.mp hi⟩ : Fin B))
    · simp
    · intro a ha b hb eq
      exact congrArg Fin.val eq
    · intro i _
      exact ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
    · intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [e]
  calc
    _ = ∑ x : Fin B × Fin (2^h), (sel x.1 x.2).toNat :=
      (Fintype.sum_prod_type (f:=fun x : Fin B × Fin (2^h) => (sel x.1 x.2).toNat)).symm
    _ = _ := by
      apply Fintype.sum_equiv finProdFinEquiv
      intro i
      simp

theorem prefixMonotone {B h : ℕ} (sel : Fin B → Fin (2^h) → Bool) :
    Monotone (votePrefix sel) := by
  intro x y le
  unfold votePrefix
  exact Finset.sum_le_sum_of_subset (Finset.range_mono le)

theorem votesCount {B : ℕ} (t : Fin B → Bool) :
    rawVotes t = (Finset.univ.filter (fun i => t i = true)).card := by
  unfold rawVotes
  have eq : (fun i => (t i).toNat) = fun i => if t i = true then 1 else 0 := by
    funext i
    cases t i <;> simp
  rw [eq,← Finset.sum_filter]
  simp

theorem countCastVotes {n M : ℕ} (cap : n ≤ M) (g : Fin M → Bool)
    (hp : ∀ i, g i = true → i.val < n) :
    rawVotes g = (Finset.univ.filter (fun i : Fin n => g (i.castLE cap) = true)).card := by
  rw [votesCount]
  apply Finset.card_bij (fun i h => (⟨i.val,hp i (Finset.mem_filter.mp h).2⟩ : Fin n))
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro a _ b _ he
    exact Fin.ext (congrArg (fun x : Fin n => x.val) he)
  · intro i hi
    exact ⟨i.castLE cap,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,rfl⟩

theorem counterSound {n r B h d : ℕ} (pos : 0 < B) (cap : n ≤ B*2^h)
    (le : h+1 ≤ d) (fit : r < 2^d) (f : State h d)
    (ok : ∀ b : Fin B, satisfied (counter n r b) (localState f b)) :
    enough r (portAt cap f) := by
  classical
  intro q
  have spec (b : Fin B) := ((counterSpec n r b f le).mp (ok b)) q
  choose sel vSel delta using fun b => (spec b).2.2.1
  have root : reading f 0 q = 0 := by
    let b : Fin B := ⟨0,pos⟩
    have eq (i : Fin d) : f 0 (Sum.inr (q,i)) = bitCol (bitsOf 0 i) := (spec b).2.2.2.1 rfl i
    unfold reading
    simp_rw [eq,readBitCol]
    exact bitsOfValue 0 (by positivity)
  have finish : reading f B q = r := by
    let b : Fin B := ⟨B-1,by omega⟩
    have e : b.val+1 = B := by change B-1+1=B; omega
    have he (i : Fin d) : f B (Sum.inr (q,i)) = bitCol (bitsOf r i) :=
      e ▸ (spec b).2.2.2.2 e i
    unfold reading
    simp_rw [he,readBitCol]
    exact bitsOfValue r fit
  have sum' (i : ℕ) (ix : i ≤ B) : reading f i q = votePrefix sel i := by
    induction i with
    | zero => simpa [votePrefix] using root
    | succ i ih =>
      let b : Fin B := ⟨i,by omega⟩
      have delta' := delta b
      rw [prefixStep sel b,← ih (by omega)]
      exact delta'
  let g (j : Fin (B*2^h)) : Bool := let a := finProdFinEquiv.symm j; sel a.1 a.2
  have exact' : rawVotes g = r := (prefixTotal sel).symm.trans ((sum' B le_rfl).symm.trans finish)
  have raw (j : Fin (B*2^h)) (hv : g j = true) :
      j.val < n ∧ let a := finProdFinEquiv.symm j; f a.1.val (Sum.inl a.2) = q := by
    obtain ⟨⟨b,i⟩,rfl⟩ := (finProdFinEquiv (m:=B) (n:=2^h)).surjective j
    simp only [g,Equiv.symm_apply_apply] at hv ⊢
    exact vSel b i hv
  rw [← exact',countCastVotes cap g (fun j h => (raw j h).1)]
  apply Finset.card_le_card
  intro j hj
  exact (hitMem _ q _).mpr (raw (j.castLE cap) (Finset.mem_filter.mp hj).2).2

theorem counterComplete {n r B h d : ℕ} (cap : n ≤ B*2^h)
    (le : h+1 ≤ d) (fit : r < 2^d) (a : Fin n → Fin 3) (big : enough r a) :
    ∃ f : State h d, portAt cap f = a ∧ ∀ b : Fin B, satisfied (counter n r b) (localState f b) := by
  classical
  obtain ⟨U,hu⟩ := (enoughVotes a).mp big
  let g (q : Fin 3) (j : Fin (B*2^h)) : Bool :=
    if hj : j.val < n then decide ((⟨j.val,hj⟩ : Fin n) ∈ U q) else false
  let chooseAt (q : Fin 3) (b : Fin B) (i : Fin (2^h)) := g q (blockPos b i)
  have activeVote (q : Fin 3) (j : Fin (B*2^h)) (hv : g q j = true) :
      ∃ hj : j.val < n, (⟨j.val,hj⟩ : Fin n) ∈ U q := by
    unfold g at hv
    split at hv
    · exact ⟨_,decide_eq_true_eq.mp hv⟩
    · contradiction
  have eqVotes (q : Fin 3) : rawVotes (g q) = r := by
    rw [countCastVotes cap (g q) (fun j h => (activeVote q j h).fst)]
    have eq : Finset.univ.filter (fun i : Fin n => g q (i.castLE cap) = true) = U q := by
      apply Finset.ext
      intro i
      simp [g]
    rw [eq,(hu q).1]
  have end' (q : Fin 3) : votePrefix (chooseAt q) B = r := by
    rw [prefixTotal]
    have same : (fun j : Fin (B*2^h) =>
        chooseAt q (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) = g q := by
      funext j
      change g q (finProdFinEquiv (finProdFinEquiv.symm j)) = g q j
      exact congrArg (g q) (finProdFinEquiv.apply_symm_apply j)
    exact congrArg rawVotes same |>.trans (eqVotes q)
  let raw' (j : Fin (B*2^h)) : Fin 3 := if hj : j.val < n then a ⟨j.val,hj⟩ else 0
  let f (b : ℕ) (x : Key h d) : Fin 3 :=
    x.elim (fun i => if hb : b < B then raw' (blockPos ⟨b,hb⟩ i) else 0)
      (fun p => bitCol (bitsOf (votePrefix (chooseAt p.1) b) p.2))
  have starts (b : Fin B) (i : Fin (2^h)) : f b.val (Sum.inl i) = raw' (blockPos b i) := by
    simp [f,b.isLt]
  have numerical (b : ℕ) (small : b ≤ B) (q : Fin 3) :
      reading f b q = votePrefix (chooseAt q) b := by
    unfold reading
    simp only [f,Sum.elim_inr,readBitCol]
    apply bitsOfValue
    exact ((prefixMonotone (chooseAt q)) small).trans_lt ((end' q).symm ▸ fit)
  refine ⟨f,?_,?_⟩
  · funext i
    let b := finProdFinEquiv.symm (i.castLE cap)
    show f b.1.val (Sum.inl b.2) = a i
    rw [starts]
    have e : blockPos b.1 b.2 = i.castLE cap := finProdFinEquiv.apply_symm_apply _
    rw [e]
    simp [raw',i.isLt]
  · intro b
    apply (counterSpec n r b f le).mpr
    intro q
    refine ⟨fun _ => typedColor,fun _ => typedColor,⟨chooseAt q b,?_,?_⟩,?_ ,?_⟩
    · intro i hv
      obtain ⟨hi,ok⟩ := activeVote q (blockPos b i) hv
      refine ⟨hi,?_⟩
      rw [starts]
      have p := (hitMem _ q _).mp ((hu q).2 ok)
      exact (dite_eq_left hi).trans p
    · rw [numerical _ b.isLt q,numerical _ b.isLt.le q,prefixStep]
    · intro eq i
      simp [f,eq,votePrefix]
    · intro eq i
      change bitCol (bitsOf (votePrefix (chooseAt q) (b.val+1)) i) = _
      rw [eq,end']

theorem thresholdUpper (n t : ℕ) (tn : t ≤ n) (wide : 2*n ≤ 3*t) :
    ∃ v ≤ 200000*(n+1), ∃ (G : SimpleGraph (Fin v)) (p : Fin n → Fin v),
    Fits t G p ∧ (∀ a, degree G a + (if ∃ i, p i = a then 1 else 0) ≤ 4) ∧
      ∀ a b, G.Adj a b → max a.val b.val ≤ min a.val b.val + 200000*(1+Nat.log2 (n-t+1)) := by
  classical
  let r := n-t
  have room : 3*r ≤ n := by omega
  have eqT : n-r = t := by omega
  let d := 1+Nat.log2 (r+1)
  let h := Nat.log2 d
  let bsz := 2^h
  let B := n/bsz+1
  let width := 5000*d
  let v := B*(width*2)*4
  have dp : 0 < d := by unfold d; omega
  have bs : bsz ≤ d := by
    change (2:ℕ)^Nat.log2 d ≤ d
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self _ (ne_of_gt dp)
  have db : d < 2*bsz := by
    have a := Nat.lt_pow_succ_log_self (b:=2) (by decide) d
    rw [pow_succ,← Nat.log2_eq_log_two,Nat.mul_comm] at a
    exact a
  have small : h+1 ≤ d := by
    have a := Nat.log_lt_self 2 (ne_of_gt dp)
    rw [← Nat.log2_eq_log_two] at a
    omega
  have fit : r < 2^d := by
    have a := Nat.lt_pow_succ_log_self (b:=2) (by decide) (r+1)
    rw [← Nat.log2_eq_log_two,Nat.succ_eq_add_one] at a
    have eq : d = (r+1).log2+1 := Nat.add_comm _ _
    rw [eq]
    exact (Nat.lt_succ_self r).trans a
  have dd : d ≤ n+1 := by
    have a := Nat.log_lt_self 2 (show r+1 ≠ 0 by omega)
    rw [← Nat.log2_eq_log_two] at a
    omega
  have bp : 0 < B := Nat.zero_lt_succ _
  have bpos : 0 < bsz := by unfold bsz; positivity
  have cap : n ≤ B*bsz := by
    have md := Nat.mod_lt n bpos
    have eq := Nat.mod_add_div n bsz
    rw [Nat.mul_comm bsz] at eq
    unfold B
    rw [Nat.add_mul,one_mul]
    omega
  have titleSize : B*bsz ≤ n+bsz := by
    unfold B
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have vb : v ≤ 200000*(n+1) := by
    calc
      v = 40000*(B*d) := by unfold v width; ring
      _ ≤ 40000*(B*(2*bsz)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ db.le)
      _ = 80000*(B*bsz) := by ring
      _ ≤ 80000*(n+bsz) := Nat.mul_le_mul_left _ titleSize
      _ ≤ _ := by omega
  let T (b : Fin B) : Template (Bool × Key h d) := counter n r b
  have slotBound (b : Fin B) : bsz+(assembled T b).length ≤ width := by
    have e : (assembled T b).length = 9+(T b).edges.length := by
      simp [assembled,palEdges]
      omega
    rw [e,← Nat.add_assoc]
    exact counterLen n r b bs dp
  have exposed : bsz ≤ width := bs.trans (by unfold width; omega)
  let tag : Cell B width → Global T := slotTag T Sum.inl (Sum.inl (0 : Fin bsz))
  let hot : Fin B → Fin width → Bool := slotActive (exposed:=bsz) T
  let G := ranked tag hot
  let w (i : Fin n) : Fin B × Fin bsz := finProdFinEquiv.symm (i.castLE cap)
  let pins (i : Fin n) : Cell B width := ((w i).1,(w i).2.castLE exposed,0)
  let p (i : Fin n) : Fin v := indexed (cellCode (pins i),.terminal)
  have pinEq (i : Fin n) : tag (pins i) = pubVar T (w i).1.val (Sum.inl (w i).2) :=
    exposedTag T Sum.inl _ exposed (w i).1 (w i).2
  refine ⟨v,vb,G,p,⟨?_,?_⟩,rankedDegree tag hot pins,?_⟩
  · intro i j eq
    have eq' := cellCode.injective (congrArg Prod.fst (indexed.injective eq))
    have same : w i = w j := Prod.ext (congrArg (fun x : Cell B width => x.1) eq')
      (Fin.ext (congrArg (fun x : Cell B width => x.2.1.val) eq'))
    exact Fin.ext (congrArg (fun x : Fin (B*bsz) => x.val) (finProdFinEquiv.symm.injective same))
  · intro S
    constructor
    · intro sz
      obtain ⟨f,enough',off⟩ := enoughAvoid room S (eqT.symm ▸ sz)
      obtain ⟨env,portEnv,good⟩ := counterComplete cap small fit f enough'
      obtain ⟨label,col,labels⟩ := fillPack T env good
      have valid := (slotSpec T Sum.inl (Sum.inl (0 : Fin bsz)) slotBound label).mpr col
      obtain ⟨color,pc,atterm⟩ := realizeAllowed tag hot label valid
      refine ⟨color,0,pc,?_⟩
      intro i hi
      have e : color (p i) = f i := by
        have a := atterm (pins i)
        rw [pinEq,labels] at a
        exact a.trans (congrFun portEnv i)
      rw [e]
      exact off i hi
    · rintro ⟨color,c,proper',off⟩
      obtain ⟨labels,rel,term⟩ := decodeAllowed tag hot color proper'
      have all := (slotSpec T Sum.inl (Sum.inl (0 : Fin bsz)) slotBound labels).mp rel
      obtain ⟨π,tests⟩ := normalizedPack T bp labels all
      let env (b : ℕ) (a : Key h d) := π (labels (pubVar T b a))
      have enough' := counterSound bp cap small fit env tests
      have off' (i : Fin n) (si : i ∈ S) : portAt cap env i ≠ π c := by
        have eq := term (pins i)
        rw [pinEq] at eq
        show π (labels (pubVar T (w i).1.val (Sum.inl (w i).2))) ≠ π c
        intro same
        exact off i si (eq.trans (π.injective same))
      simpa only [eqT] using avoidSize enough' off'
  · intro i j e
    have le := rankedBand tag hot (slotLocal T Sum.inl (Sum.inl (0 : Fin bsz))) i j e
    have s : 4*(4*width+1) ≤ 200000*d := by unfold width; omega
    exact le.trans (Nat.add_le_add_left s _)

end PEqualNP.Outside.L_lib_3307_aux

open PEqualNP.Outside.L_lib_3307_aux in

theorem PEqualNP.Outside.L_lib_3307 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ C : Nat, 0 < C ∧ ∀ n t : Nat, t ≤ n →
  let fits := fun (v : Nat) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v) =>
    Function.Injective p ∧ ∀ S : Finset (Fin n), S.card ≤ t ↔
      ∃ (col : Fin v → Fin 3) (a : Fin 3), (∀ i j, G.Adj i j → col i ≠ col j) ∧
        ∀ i ∈ S, col (p i) ≠ a
  (∀ (v : Nat) (G : SimpleGraph (Fin v)) (p : Fin n → Fin v), fits v G p →
    ∀ k : Nat,
      let q := (Finset.univ.filter (fun i : Fin n => (p i).val < k)).card
      let b := (Finset.univ.filter (fun i : Fin v => i.val < k ∧
        ∃ j : Fin v, k ≤ j.val ∧ G.Adj i j)).card
      2 * min (min q (n-q)) (min t (n-t)) + 1 ≤ 3^b) ∧
  (2*n ≤ 3*t → ∃ v ≤ C*(n+1), ∃ (G : SimpleGraph (Fin v)) (p : Fin n → Fin v),
    fits v G p ∧
    (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card +
      (if ∃ i, p i = u then 1 else 0) ≤ 4) ∧
    ∀ i j, G.Adj i j → max i.val j.val ≤ min i.val j.val + C*(1+Nat.log2 (n-t+1))) := by
  classical
  dsimp only
  refine ⟨200000,by decide,?_⟩
  intro n t tn
  constructor
  · intro v G p ok k
    have fit : Fits t G p := ok
    have lower := thresholdLower tn G p fit k
    convert lower using 1 <;> simp only [portsBefore,boundary] <;> congr!
  · intro wide
    obtain ⟨v,sz,G,p,fit,degreeBound,spanBound⟩ := thresholdUpper n t tn wide
    refine ⟨v,sz,G,p,fit,?_ ,spanBound⟩
    intro u
    convert degreeBound u using 1
    simp only [degree]
    congr!

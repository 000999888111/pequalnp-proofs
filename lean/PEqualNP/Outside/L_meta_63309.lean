import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63309

open PEqualNP.CircuitLowerBounds

abbrev Assignment := Nat → Bool
abbrev Signal := Assignment → Bool

def sample (u v : Fin 5) (i : Nat) : Bool := decide (i = u.val ∨ i = 5 + v.val)

def target (u v : Fin 5) : Bool := Nat.testBit 15762464 (5 * u.val + v.val)

def Depends (s : Finset Nat) (f : Signal) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

inductive RO : Finset Nat → Signal → Prop
  | var (i : Nat) : RO {i} (fun x => x i)
  | const (b : Bool) : RO ∅ (fun _ => b)
  | and {s t f g} : Disjoint s t → RO s f → RO t g → RO (s ∪ t) (fun x => f x && g x)
  | or {s t f g} : Disjoint s t → RO s f → RO t g → RO (s ∪ t) (fun x => f x || g x)

lemma RO.depends {s f} (h : RO s f) : Depends s f := by
  induction h with
  | var i => exact fun x y h => h i (by simp)
  | const b => exact fun _ _ _ => rfl
  | and hd hf hg ihf ihg =>
    intro x y hxy
    exact congrArg₂ (· && ·) (ihf x y (fun i hi => hxy i (Finset.mem_union_left _ hi)))
      (ihg x y (fun i hi => hxy i (Finset.mem_union_right _ hi)))
  | or hd hf hg ihf ihg =>
    intro x y hxy
    exact congrArg₂ (· || ·) (ihf x y (fun i hi => hxy i (Finset.mem_union_left _ hi)))
      (ihg x y (fun i hi => hxy i (Finset.mem_union_right _ hi)))

def replaceBit (k : Nat) (b : Bool) (x : Assignment) : Assignment :=
  fun i => if i = k then b else x i

lemma replace_irrelevant {s : Finset Nat} {f : Signal} {k : Nat} (hf : Depends s f)
    (hk : k ∉ s) (g : Signal) : (fun x => f (replaceBit k (g x) x)) = f := by
  funext x
  apply hf
  intro i hi
  have hne : i ≠ k := fun he => hk (he ▸ hi)
  simp [replaceBit, hne]

lemma merge_left {s t u : Finset Nat} {k : Nat} (hkt : k ∉ t)
    (hst : Disjoint s t) (hu : Disjoint ((s ∪ t).erase k) u) :
    Disjoint (s.erase k) u ∧ Disjoint (s.erase k ∪ u) t ∧
    (s.erase k ∪ u) ∪ t = (s ∪ t).erase k ∪ u := by
  have hs : Disjoint (s.erase k) u := Finset.disjoint_left.mpr fun i hi hui =>
    Finset.disjoint_left.mp hu (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
      Finset.mem_union_left _ (Finset.mem_of_mem_erase hi)⟩) hui
  refine ⟨hs, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro i hi hit
    rcases Finset.mem_union.mp hi with his | hiu
    · exact Finset.disjoint_left.mp hst (Finset.mem_of_mem_erase his) hit
    · have hne : i ≠ k := fun he => hkt (he ▸ hit)
      exact Finset.disjoint_left.mp hu
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hit⟩) hiu
  · rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hkt]
    ac_rfl

lemma RO.replace {s u : Finset Nat} {f g : Signal} {k : Nat} (h : RO s f)
    (hu : RO u g) (hk : k ∈ s) (hd : Disjoint (s.erase k) u) :
    RO (s.erase k ∪ u) (fun x => f (replaceBit k (g x) x)) := by
  induction h with
  | var i =>
    have he : k = i := Finset.mem_singleton.mp hk
    subst k
    simpa [replaceBit] using hu
  | const b => simp at hk
  | @and s t f₁ f₂ hst h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hk with hs | ht
    · have hnt : k ∉ t := fun hkt => Finset.disjoint_left.mp hst hs hkt
      obtain ⟨hdu, hdt, he⟩ := merge_left hnt hst hd
      have hf := replace_irrelevant h₂.depends hnt g
      rw [← he]
      change RO _ (fun x => f₁ (replaceBit k (g x) x) && (fun y => f₂ (replaceBit k (g y) y)) x)
      rw [hf]
      exact RO.and hdt (ih₁ hs hdu) h₂
    · have hns : k ∉ s := fun hks => Finset.disjoint_left.mp hst hks ht
      have hd' : Disjoint ((t ∪ s).erase k) u := by simpa [Finset.union_comm t s] using hd
      obtain ⟨hdu, hds, he⟩ := merge_left hns hst.symm hd'
      have he' : s ∪ (t.erase k ∪ u) = (s ∪ t).erase k ∪ u := by
        rw [Finset.union_comm s (t.erase k ∪ u), he, Finset.union_comm t s]
      have hf := replace_irrelevant h₁.depends hns g
      rw [← he']
      change RO _ (fun x => (fun y => f₁ (replaceBit k (g y) y)) x && f₂ (replaceBit k (g x) x))
      rw [hf]
      exact RO.and hds.symm h₁ (ih₂ ht hdu)
  | @or s t f₁ f₂ hst h₁ h₂ ih₁ ih₂ =>
    rcases Finset.mem_union.mp hk with hs | ht
    · have hnt : k ∉ t := fun hkt => Finset.disjoint_left.mp hst hs hkt
      obtain ⟨hdu, hdt, he⟩ := merge_left hnt hst hd
      have hf := replace_irrelevant h₂.depends hnt g
      rw [← he]
      change RO _ (fun x => f₁ (replaceBit k (g x) x) || (fun y => f₂ (replaceBit k (g y) y)) x)
      rw [hf]
      exact RO.or hdt (ih₁ hs hdu) h₂
    · have hns : k ∉ s := fun hks => Finset.disjoint_left.mp hst hks ht
      have hd' : Disjoint ((t ∪ s).erase k) u := by simpa [Finset.union_comm t s] using hd
      obtain ⟨hdu, hds, he⟩ := merge_left hns hst.symm hd'
      have he' : s ∪ (t.erase k ∪ u) = (s ∪ t).erase k ∪ u := by
        rw [Finset.union_comm s (t.erase k ∪ u), he, Finset.union_comm t s]
      have hf := replace_irrelevant h₁.depends hns g
      rw [← he']
      change RO _ (fun x => (fun y => f₁ (replaceBit k (g y) y)) x || f₂ (replaceBit k (g x) x))
      rw [hf]
      exact RO.or hds.symm h₁ (ih₂ ht hdu)

def Legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def gateValue (g : Gate) (x : Assignment) : Bool := g.op.eval (g.inputs.map x)

lemma gate_depends (g : Gate) : Depends g.inputs.toFinset (gateValue g) := by
  intro x y hxy
  unfold gateValue
  congr 1
  apply List.map_congr_left
  intro i hi
  exact hxy i (List.mem_toFinset.mpr hi)

lemma gate_mono {g : Gate} (hg : Legal g) : Monotone (gateValue g) := by
  intro x y hxy
  apply Bool.le_iff_imp.mpr
  rcases hg.1 with ho | ho
  · simp only [gateValue, ho, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    exact fun h a ha => Bool.le_iff_imp.mp (hxy a) (h a ha)
  · simp only [gateValue, ho, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    exact fun ⟨a, ha, h⟩ => ⟨a, ha, Bool.le_iff_imp.mp (hxy a) h⟩

lemma pair_ro {g : Gate} (hg : Legal g) (hc : g.inputs.toFinset.card = 2) :
    RO g.inputs.toFinset (gateValue g) := by
  rcases g with ⟨op, is⟩
  rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hc
  · simp at hc
  · have hne : a ≠ b := by
      intro he
      subst b
      simp at hc
    have hd : Disjoint ({a} : Finset Nat) {b} := by simpa using hne
    have he : ([a,b] : List Nat).toFinset = {a} ∪ {b} := by ext i; simp
    change RO ([a,b] : List Nat).toFinset (gateValue ⟨op, [a,b]⟩)
    rw [he]
    rcases hg.1 with ho | ho
    · change op = .and at ho
      subst op
      rw [show gateValue ⟨.and, [a,b]⟩ = (fun x => x a && x b) by
        funext x; simp [gateValue, GateOp.eval]]
      exact RO.and hd (RO.var a) (RO.var b)
    · change op = .or at ho
      subst op
      rw [show gateValue ⟨.or, [a,b]⟩ = (fun x => x a || x b) by
        funext x; simp [gateValue, GateOp.eval]]
      exact RO.or hd (RO.var a) (RO.var b)
  · have hh := hg.2
    change (a :: b :: c :: rest).length ≤ 2 at hh
    simp at hh

def pull (k : Nat) (g : Gate) (f : Signal) : Signal :=
  fun x => f (replaceBit k (gateValue g x) x)

def nextSupport (s : Finset Nat) (k : Nat) (g : Gate) : Finset Nat :=
  if k ∈ s then s.erase k ∪ g.inputs.toFinset else s

lemma pull_mono {g : Gate} (hg : Legal g) {f : Signal} (hf : Monotone f) (k : Nat) :
    Monotone (pull k g f) := by
  intro x y hxy
  apply hf
  intro i
  by_cases h : i = k
  · simpa [replaceBit, h] using gate_mono hg hxy
  · simpa [replaceBit, h] using hxy i

lemma pull_depends {s : Finset Nat} {f : Signal} (hf : Depends s f) (k : Nat) (g : Gate) :
    Depends (nextSupport s k g) (pull k g f) := by
  by_cases hk : k ∈ s
  · simp only [nextSupport, hk, ite_true]
    intro x y hxy
    apply hf
    intro i hi
    by_cases h : i = k
    · simpa [replaceBit, h] using gate_depends g x y (fun j hj => hxy j (Finset.mem_union_right _ hj))
    · simpa [replaceBit, h] using hxy i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, hi⟩))
  · simp only [nextSupport, hk, ite_false]
    unfold pull
    rw [replace_irrelevant hf hk (gateValue g)]
    exact hf

lemma next_card {s : Finset Nat} {g : Gate} (hg : Legal g) (k : Nat) :
    (nextSupport s k g).card ≤ s.card + 1 ∧
    ((nextSupport s k g).card = s.card + 1 → k ∈ s ∧
      g.inputs.toFinset.card = 2 ∧ Disjoint (s.erase k) g.inputs.toFinset) := by
  by_cases hk : k ∈ s
  · have hin : g.inputs.toFinset.card ≤ 2 := (List.toFinset_card_le _).trans hg.2
    have he := Finset.card_erase_add_one hk
    have hu := Finset.card_union_add_card_inter (s.erase k) g.inputs.toFinset
    simp only [nextSupport, hk, ite_true]
    refine ⟨by omega, fun h => ⟨trivial, by omega, ?_⟩⟩
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    omega
  · simp [nextSupport, hk]

lemma pull_ro {s : Finset Nat} {g : Gate} {f : Signal} (hf : RO s f) (hg : Legal g)
    {k : Nat} (he : (nextSupport s k g).card = s.card + 1) :
    RO (nextSupport s k g) (pull k g f) := by
  obtain ⟨hk, hc, hd⟩ := (next_card (s := s) hg k).2 he
  simp only [nextSupport, hk, ite_true]
  exact hf.replace (pair_ro hg hc) hk hd

def readBits (w : List Bool) : Assignment := fun i => w.getD i false

def step (w : List Bool) (g : Gate) : List Bool := w ++ [gateValue g (readBits w)]

lemma read_step (w : List Bool) (g : Gate) :
    readBits (step w g) = replaceBit w.length (gateValue g (readBits w)) (readBits w) := by
  funext i
  by_cases hlt : i < w.length
  · rw [show readBits (step w g) i = readBits w i from List.getD_append _ _ _ _ hlt]
    simp [replaceBit, Nat.ne_of_lt hlt]
  · have hle : w.length ≤ i := by omega
    have hout : readBits w i = false := by
      simp [readBits, List.getD, List.getElem?_eq_none hle]
    change (w ++ [gateValue g (readBits w)]).getD i false = _
    rw [List.getD_append_right _ _ _ _ hle]
    by_cases h : i = w.length
    · simp [replaceBit, h]
    · have hh : i - w.length ≠ 0 := by omega
      have hx : 1 ≤ i - w.length := by omega
      simp [replaceBit, h, hout, List.getD, List.getElem?_eq_none (l := [_]) (by simpa using hx)]

lemma bank_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [ih, step]; omega

lemma unwind (gs : List Gate) (hgs : ∀ g ∈ gs, Legal g)
    (s : Finset Nat) (f : Signal) (hf : Monotone f) (hd : Depends s f) :
    ∃ t : Finset Nat, ∃ q : Signal,
      t.card ≤ s.card + gs.length ∧ Monotone q ∧ Depends t q ∧
      (∀ w : List Bool, w.length = 10 → q (readBits w) = f (readBits (gs.foldl step w))) ∧
      (t.card = s.card + gs.length → RO s f → RO t q) := by
  induction gs using List.reverseRecOn generalizing s f with
  | nil => exact ⟨s, f, by simp, hf, hd, fun _ _ => rfl, fun _ h => h⟩
  | append_singleton gs g ih =>
    have hg : Legal g := hgs g (by simp)
    let k := 10 + gs.length
    obtain ⟨t, q, hc, hm, ht, heval, hro⟩ := ih (fun i hi => hgs i (by simp [hi]))
      (nextSupport s k g) (pull k g f) (pull_mono hg hf k) (pull_depends hd k g)
    have hnext := (next_card (s := s) hg k).1
    refine ⟨t, q, ?_, hm, ht, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro w hw
      have hlen : (gs.foldl step w).length = k := by rw [bank_length, hw]
      rw [heval w hw, List.foldl_append, List.foldl_cons, List.foldl_nil, read_step, hlen]
      rfl
    · simp only [List.length_append, List.length_singleton]
      intro hcard hrf
      exact hro (by omega) (pull_ro hrf hg (by omega))

theorem support_eight (F : (Nat → Bool) → Bool) (S : Finset Nat)
    (hmono : Monotone F)
    (hdep : ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y)
    (hrep : ∀ u v, F (sample u v) = target u v) : 8 ≤ S.card := by
  have need (k : Nat) (u v a b : Fin 5) (hp : target u v = true)
      (hn : target a b = false)
      (keep : ∀ i : Nat, i ≠ k → (i = u.val ∨ i = 5 + v.val) →
        i = a.val ∨ i = 5 + b.val) : k ∈ S := by
    by_contra hk
    let x := fun i : Nat => if i = k then false else sample u v i
    have hx : F x = true := by
      rw [← hp, ← hrep u v]
      apply hdep
      intro i hi
      have hik : i ≠ k := by
        intro e
        subst i
        exact hk hi
      simp [x, hik]
    have hxy : x ≤ sample a b := by
      intro i
      by_cases hik : i = k
      · simp [x, hik]
      · by_cases h : i = u.val ∨ i = 5 + v.val
        · simp [x, hik, sample, keep i hik h]
        · have hzero : sample u v i = false := by simp only [sample, h]; rfl
          simp [x, hik, hzero]
    have hle := hmono hxy
    rw [hx, hrep a b, hn] at hle
    exact (by decide : ¬ ((true : Bool) ≤ false)) hle
  have leftMem (u v : Fin 5) (hp : target u v = true) (hn : target 0 v = false) :
      u.val ∈ S := by
    apply need u.val u v 0 v hp hn
    intro i hi h
    exact Or.inr (h.resolve_left hi)
  have rightMem (u v : Fin 5) (hp : target u v = true) (hn : target u 4 = false) :
      5 + v.val ∈ S := by
    apply need (5 + v.val) u v u 4 hp hn
    intro i hi h
    exact Or.inl (h.resolve_right hi)
  have hsub : ({1, 2, 3, 4, 5, 6, 7, 8} : Finset Nat) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact leftMem 1 0 (by decide) (by decide)
    · exact leftMem 2 0 (by decide) (by decide)
    · exact leftMem 3 0 (by decide) (by decide)
    · exact leftMem 4 0 (by decide) (by decide)
    · exact rightMem 4 0 (by decide) (by decide)
    · exact rightMem 4 1 (by decide) (by decide)
    · exact rightMem 4 2 (by decide) (by decide)
    · exact rightMem 4 3 (by decide) (by decide)
  calc
    8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset Nat).card := by decide
    _ ≤ S.card := Finset.card_le_card hsub

theorem sample_list (u v : Fin 5) :
    List.ofFn (fun i : Fin 10 => sample u v i.val) = PEqualNP.Represents.oneEach u v := by
  apply List.ext_getElem
  · simp [PEqualNP.Represents.oneEach]
  · intro i hx hy
    unfold PEqualNP.Represents.oneEach at hy ⊢
    rw [List.getElem_ofFn]
    by_cases h : i < 5
    · rw [List.getElem_append_left (by simpa using h), List.getElem_ofFn]
      have hright : i ≠ 5 + v.val := by omega
      simp [sample, Fin.ext_iff, hright]
    · have h' : 5 ≤ i := by omega
      rw [List.getElem_append_right (by simpa using h'), List.getElem_ofFn]
      have hleft : i ≠ u.val := by have := u.isLt; omega
      have heq : (i = 5 + v.val) ↔ (i - 5 = v.val) := by omega
      simp [sample, Fin.ext_iff, hleft, heq]

private def obsNone : Nat → Bool := fun _ => false

private def obsOne (i : Nat) : Nat → Bool := fun k => decide (k = i)

private def obsPair (i j : Nat) : Nat → Bool := fun k => obsOne i k || obsOne j k

private abbrev obsDep := Depends

private theorem obs_dep {s : Finset Nat} {f : Signal} (h : RO s f) : obsDep s f :=
  h.depends

private def obsMono (f : (Nat → Bool) → Bool) : Prop :=
  ∀ x y : Nat → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true

private theorem obs_mono {s : Finset Nat} {f : (Nat → Bool) → Bool} (h : RO s f) :
    obsMono f := by
  induction h with
  | var i => exact fun _ _ hxy hx => hxy i hx
  | const b => exact fun _ _ _ hx => hx
  | and _ _ _ ihf ihg =>
      intro x y hxy hx
      obtain ⟨hx₁, hx₂⟩ := Bool.and_eq_true_iff.mp hx
      exact Bool.and_eq_true_iff.mpr ⟨ihf x y hxy hx₁, ihg x y hxy hx₂⟩
  | or _ _ _ ihf ihg =>
      intro x y hxy hx
      apply Bool.or_eq_true_iff.mpr
      rcases Bool.or_eq_true_iff.mp hx with hx₁ | hx₂
      · exact Or.inl (ihf x y hxy hx₁)
      · exact Or.inr (ihg x y hxy hx₂)

private theorem obs_true_of_empty {f : (Nat → Bool) → Bool} (hm : obsMono f)
    (hz : f obsNone = true) (x : Nat → Bool) : f x = true :=
  hm obsNone x (fun _ hi => False.elim (Bool.false_ne_true hi)) hz

private theorem obs_drop_left {s f} {i j : Nat} (hd : obsDep s f) (hi : i ∉ s) :
    f (obsPair i j) = f (obsOne j) := by
  apply hd
  intro k hk
  have hne : k ≠ i := fun he => hi (he ▸ hk)
  simp [obsPair, obsOne, hne]

private theorem obs_drop_right {s f} {i j : Nat} (hd : obsDep s f) (hj : j ∉ s) :
    f (obsPair i j) = f (obsOne i) := by
  apply hd
  intro k hk
  have hne : k ≠ j := fun he => hj (he ▸ hk)
  simp [obsPair, obsOne, hne]

private theorem obs_hit {s f} {i j : Nat} (hd : obsDep s f) (hz : f obsNone = false)
    (hp : f (obsPair i j) = true) : i ∈ s ∨ j ∈ s := by
  by_cases hi : i ∈ s
  · exact Or.inl hi
  by_cases hj : j ∈ s
  · exact Or.inr hj
  exfalso
  have he : f (obsPair i j) = f obsNone := by
    apply hd
    intro k hk
    have hki : k ≠ i := fun e => hi (e ▸ hk)
    have hkj : k ≠ j := fun e => hj (e ▸ hk)
    simp [obsPair, obsOne, obsNone, hki, hkj]
  exact Bool.false_ne_true (hz.symm.trans (he.symm.trans hp))

private theorem obs_owned {s f} {i j : Nat} (hd : obsDep s f)
    (hi : f (obsOne i) = false) (hj : f (obsOne j) = false)
    (hp : f (obsPair i j) = true) : i ∈ s ∧ j ∈ s := by
  constructor
  · by_contra hn
    exact Bool.false_ne_true (hj.symm.trans ((obs_drop_left hd hn).symm.trans hp))
  · by_contra hn
    exact Bool.false_ne_true (hi.symm.trans ((obs_drop_right hd hn).symm.trans hp))

private structure ObsPattern (f : (Nat → Bool) → Bool) (a b c d : Nat) : Prop where
  a0 : f (obsOne a) = false
  b0 : f (obsOne b) = false
  c0 : f (obsOne c) = false
  d0 : f (obsOne d) = false
  ac : f (obsPair a c) = true
  bc : f (obsPair b c) = true
  bd : f (obsPair b d) = true
  ad : f (obsPair a d) = false

-- In a disjunction every true edge lies entirely in a single child.
-- The middle edge forces both neighboring edges into that same child.
private theorem obs_or_left {s t f g} {a b c d : Nat} (hdis : Disjoint s t)
    (hf : obsDep s f) (hg : obsDep t g) (p : ObsPattern (fun x => f x || g x) a b c d)
    (hm : f (obsPair b c) = true) : ObsPattern f a b c d := by
  have ha := Bool.or_eq_false_iff.mp p.a0
  have hb := Bool.or_eq_false_iff.mp p.b0
  have hc := Bool.or_eq_false_iff.mp p.c0
  have hd := Bool.or_eq_false_iff.mp p.d0
  have hbc := obs_owned hf hb.1 hc.1 hm
  refine ⟨ha.1, hb.1, hc.1, hd.1, ?_, hm, ?_, (Bool.or_eq_false_iff.mp p.ad).1⟩
  · exact (Bool.or_eq_true_iff.mp p.ac).resolve_right (fun hp =>
      Finset.disjoint_left.mp hdis hbc.2 (obs_owned hg ha.2 hc.2 hp).2)
  · exact (Bool.or_eq_true_iff.mp p.bd).resolve_right (fun hp =>
      Finset.disjoint_left.mp hdis hbc.1 (obs_owned hg hb.2 hd.2 hp).1)

-- When both children reject the empty assignment, each true edge must
-- meet both supports. With b in s, this forces a in s and c,d in t.
private theorem obs_and_cross {s t f g} {a b c d : Nat} (hdis : Disjoint s t)
    (hf : obsDep s f) (hg : obsDep t g) (hf0 : f obsNone = false) (hg0 : g obsNone = false)
    (hac : f (obsPair a c) = true ∧ g (obsPair a c) = true)
    (hbc : f (obsPair b c) = true ∧ g (obsPair b c) = true)
    (hbd : f (obsPair b d) = true ∧ g (obsPair b d) = true)
    (hbs : b ∈ s) : f (obsPair a d) = true ∧ g (obsPair a d) = true := by
  have hbt : b ∉ t := Finset.disjoint_left.mp hdis hbs
  have hct : c ∈ t := (obs_hit hg hg0 hbc.2).resolve_left hbt
  have hcs : c ∉ s := Finset.disjoint_left.mp hdis.symm hct
  have has : a ∈ s := (obs_hit hf hf0 hac.1).resolve_right hcs
  have hat : a ∉ t := Finset.disjoint_left.mp hdis has
  have hdt : d ∈ t := (obs_hit hg hg0 hbd.2).resolve_left hbt
  have hds : d ∉ s := Finset.disjoint_left.mp hdis.symm hdt
  constructor
  · calc
      f (obsPair a d) = f (obsOne a) := obs_drop_right hf hds
      _ = f (obsPair a c) := (obs_drop_right hf hcs).symm
      _ = true := hac.1
  · calc
      g (obsPair a d) = g (obsOne d) := obs_drop_left hg hat
      _ = g (obsPair b d) := (obs_drop_left hg hbt).symm
      _ = true := hbd.2

private theorem obs_no_pattern {s : Finset Nat} {f : (Nat → Bool) → Bool}
    (h : RO s f) (a b c d : Nat) : ¬ ObsPattern f a b c d := by
  induction h with
  | var i =>
      intro p
      rcases Bool.or_eq_true_iff.mp (show obsPair a c i = true from p.ac) with ha | hc
      · exact Bool.false_ne_true (p.a0.symm.trans ha)
      · exact Bool.false_ne_true (p.c0.symm.trans hc)
  | const b =>
      intro p
      exact Bool.false_ne_true (p.a0.symm.trans p.ac)
  | @and s t f g hdis hf hg ihf ihg =>
      intro p
      cases hf0 : f obsNone with
      | true =>
          have e : (fun x => f x && g x) = g :=
            funext fun x => by simp [obs_true_of_empty (obs_mono hf) hf0 x]
          exact ihg (e ▸ p)
      | false =>
          cases hg0 : g obsNone with
          | true =>
              have e : (fun x => f x && g x) = f :=
                funext fun x => by simp [obs_true_of_empty (obs_mono hg) hg0 x]
              exact ihf (e ▸ p)
          | false =>
              have df := obs_dep hf
              have dg := obs_dep hg
              have hac := Bool.and_eq_true_iff.mp p.ac
              have hbc := Bool.and_eq_true_iff.mp p.bc
              have hbd := Bool.and_eq_true_iff.mp p.bd
              have had : f (obsPair a d) = true ∧ g (obsPair a d) = true := by
                rcases obs_hit df hf0 hbc.1 with hbs | hcs
                · exact obs_and_cross hdis df dg hf0 hg0 hac hbc hbd hbs
                · have hct : c ∉ t := Finset.disjoint_left.mp hdis hcs
                  have hbt : b ∈ t := (obs_hit dg hg0 hbc.2).resolve_right hct
                  exact (obs_and_cross hdis.symm dg df hg0 hf0 hac.symm hbc.symm hbd.symm hbt).symm
              exact Bool.false_ne_true (p.ad.symm.trans (Bool.and_eq_true_iff.mpr had))
  | @or s t f g hdis hf hg ihf ihg =>
      intro p
      rcases Bool.or_eq_true_iff.mp p.bc with hm | hm
      · exact ihf (obs_or_left hdis (obs_dep hf) (obs_dep hg) p hm)
      · have e : (fun x => f x || g x) = (fun x => g x || f x) :=
          funext fun x => Bool.or_comm (f x) (g x)
        exact ihg (obs_or_left hdis.symm (obs_dep hg) (obs_dep hf) (e ▸ p) hm)

private theorem obs_sample_eq (u v : Fin 5) : sample u v = obsPair u.val (5 + v.val) := by
  funext i
  by_cases hu : i = u.val <;> by_cases hv : i = 5 + v.val <;>
    simp [sample, obsPair, obsOne, hu, hv]

theorem readOnce_obstruction {F : (Nat → Bool) → Bool} {S : Finset Nat} (h : RO S F)
    (hrep : ∀ u v, F (sample u v) = target u v) : False := by
  have point (u v : Fin 5) (b : Bool) (ht : target u v = b) :
      F (obsPair u.val (5 + v.val)) = b :=
    (congrArg F (obs_sample_eq u v)).symm.trans ((hrep u v).trans ht)
  have zero_of_below {x y : Nat → Bool} (hxy : ∀ i, x i = true → y i = true)
      (hy : F y = false) : F x = false := by
    cases hx : F x with
    | false => rfl
    | true => exact False.elim (Bool.false_ne_true (hy.symm.trans (obs_mono h x y hxy hx)))
  have single_zero {i j : Nat} (hz : F (obsPair i j) = false) :
      F (obsOne i) = false ∧ F (obsOne j) = false :=
    ⟨zero_of_below (x := obsOne i) (y := obsPair i j)
       (fun _ hm => Bool.or_eq_true_iff.mpr (Or.inl hm)) hz,
     zero_of_below (x := obsOne j) (y := obsPair i j)
       (fun _ hm => Bool.or_eq_true_iff.mpr (Or.inr hm)) hz⟩
  exact obs_no_pattern h 1 4 5 6
    ⟨(single_zero (point 1 4 false (by decide))).1,
     (single_zero (point 4 4 false (by decide))).1,
     (single_zero (point 0 0 false (by decide))).2,
     (single_zero (point 0 1 false (by decide))).2,
     point 1 0 true (by decide), point 4 0 true (by decide),
     point 4 1 true (by decide), point 1 1 false (by decide)⟩

lemma sample_read (u v : Fin 5) :
    readBits (List.ofFn (fun i : Fin 10 => sample u v i.val)) = sample u v := by
  funext i
  by_cases hi : i < 10
  · have hh : i < (List.ofFn (fun k : Fin 10 => sample u v k.val)).length := by simpa using hi
    simp only [readBits, List.getD, List.getElem?_eq_getElem hh, Option.getD_some, List.getElem_ofFn]
  · have hh : (List.ofFn (fun k : Fin 10 => sample u v k.val)).length ≤ i := by simpa using Nat.le_of_not_gt hi
    have h₁ : i ≠ u.val := by have := u.isLt; omega
    have h₂ : i ≠ 5 + v.val := by have := v.isLt; omega
    rw [show readBits (List.ofFn (fun k : Fin 10 => sample u v k.val)) i = false from
      List.getD_eq_default _ _ hh]
    simp [sample, h₁, h₂]

lemma impossible (C : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hs : C.size ≤ 7) (hr : PEqualNP.Represents.Represents target C) : False := by
  have hl : ∀ g ∈ C.gates, Legal g := by
    intro g hg
    simpa [Legal, Set.mem_insert_iff, Set.mem_singleton_iff] using hm g hg
  obtain ⟨t, q, hc, hmon, hd, hev, hro⟩ :=
    unwind C.gates hl {C.output} (fun x => x C.output)
      (fun _ _ h => h C.output) (fun _ _ h => h C.output (by simp))
  have hgraph (u v : Fin 5) : q (sample u v) = target u v := calc
    q (sample u v) = q (readBits (List.ofFn (fun i : Fin 10 => sample u v i.val))) :=
      congrArg q (sample_read u v).symm
    _ = (readBits (C.gates.foldl step (List.ofFn (fun i : Fin 10 => sample u v i.val)))) C.output :=
      hev _ (by simp)
    _ = C.eval (PEqualNP.Represents.oneEach u v) := by rw [sample_list]; rfl
    _ = target u v := hr u v
  have he := support_eight q t hmon hd hgraph
  change C.gates.length ≤ 7 at hs
  have hfuel : t.card = ({C.output} : Finset Nat).card + C.gates.length := by
    simp only [Finset.card_singleton] at hc ⊢
    omega
  exact readOnce_obstruction (hro hfuel (RO.var _)) hgraph

end PEqualNP.Outside.L_meta_63309

theorem PEqualNP.Outside.L_meta_63309 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
      C.size ≤ 7 ∧
      PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15762464 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hm, _, hs, hr⟩
  exact PEqualNP.Outside.L_meta_63309.impossible C hm hs hr

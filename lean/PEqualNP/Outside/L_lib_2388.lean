import PEqualNP.Defs
import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PEqualNP.Outside.L_lib_2388

abbrev Board (n : ℕ) := Finset (Fin n × Fin n)

variable {n : ℕ}

noncomputable def matchingSet (E : Board n) : Finset (Equiv.Perm (Fin n)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.univ.filter fun σ => ∀ i, (i, σ i) ∈ E

noncomputable def count (E : Board n) : ℕ := (matchingSet E).card

noncomputable def wins (E : Board n) : Board n := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.univ.filter fun e => e ∉ E ∧ count E < count (insert e E)

noncomputable def gains (E : Board n) : ℕ := (wins E).card

def cap (n t : ℕ) : ℕ :=
  if t < n then max ((t+1).choose 2) (t*(t-2)) else n*(n-1)-t

def Diag (E : Board n) : Prop := ∀ i, (i,i) ∈ E

theorem memMatching (E : Board n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ matchingSet E ↔ ∀ i, (i, σ i) ∈ E := by
  classical
  simp [matchingSet]

theorem memWins (E : Board n) (e : Fin n × Fin n) :
    e ∈ wins E ↔ e ∉ E ∧ count E < count (insert e E) := by
  classical
  simp only [wins, Finset.mem_filter, Finset.mem_univ, true_and]
  congr! 8

theorem matchingMono {E F : Board n} (inc : E ⊆ F) : matchingSet E ⊆ matchingSet F := by
  intro σ hs
  exact (memMatching F σ).2 fun i => inc ((memMatching E σ).1 hs i)

theorem win_iff {E : Board n} {e : Fin n × Fin n} :
    e ∈ wins E ↔ e ∉ E ∧ ∃ σ : Equiv.Perm (Fin n),
      (∀ i, (i, σ i) ∈ insert e E) ∧ (e.1, σ e.1) = e := by
  classical
  rw [memWins]
  constructor
  · rintro ⟨hm, hlt⟩
    refine ⟨hm, ?_⟩
    have hnot : ¬ matchingSet (insert e E) ⊆ matchingSet E := by
      intro hsub
      exact (not_lt_of_ge (Finset.card_le_card hsub)) hlt
    by_contra hn
    apply hnot
    intro σ hs
    refine (memMatching E σ).2 fun i => ?_
    have all := (memMatching (insert e E) σ).1 hs
    rcases Finset.mem_insert.mp (all i) with ei | old
    · exfalso
      have ii : i = e.1 := congrArg Prod.fst ei
      exact hn ⟨σ, all, ii ▸ ei⟩
    · exact old
  · rintro ⟨hm, σ, hs, he⟩
    refine ⟨hm, Finset.card_lt_card ?_⟩
    refine Finset.ssubset_iff_subset_ne.2 ⟨matchingMono (Finset.subset_insert _ _), ?_⟩
    intro eq
    have inNew := (memMatching (insert e E) σ).2 hs
    rw [← eq] at inNew
    exact hm (he ▸ (memMatching E σ).1 inNew e.1)

theorem countPosOfDiag {E : Board n} (h : Diag E) : 0 < count E := by
  refine Finset.card_pos.2 ⟨Equiv.refl _, ?_⟩
  exact (memMatching E (Equiv.refl _)).2 h

theorem matchingOfCount {E : Board n} (h : 0 < count E) :
    ∃ μ : Equiv.Perm (Fin n), ∀ i, (i,μ i) ∈ E := by
  obtain ⟨μ, hm⟩ := Finset.card_pos.mp h
  exact ⟨μ, (memMatching E μ).1 hm⟩

def diagonal (n : ℕ) : Board n :=
  Finset.univ.map ⟨fun i => (i,i), fun _ _ e => congrArg Prod.fst e⟩

theorem memDiagonal (i j : Fin n) : (i,j) ∈ diagonal n ↔ i = j := by
  constructor
  · intro h
    obtain ⟨k, _, e⟩ := Finset.mem_map.1 h
    exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)
  · rintro rfl
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem diagonalCard (n : ℕ) : (diagonal n).card = n := by
  simp [diagonal]

noncomputable def offdiag (n : ℕ) : Board n := by
  classical
  exact Finset.univ \ diagonal n

theorem memOffdiag (i j : Fin n) : (i,j) ∈ offdiag n ↔ i ≠ j := by
  classical
  simp [offdiag, memDiagonal]

theorem offdiagCard (n : ℕ) : (offdiag n).card = n * (n-1) := by
  classical
  rw [offdiag, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [diagonalCard, Nat.mul_sub_left_distrib]

def cellEquiv (μ : Equiv.Perm (Fin n)) : (Fin n × Fin n) ≃ (Fin n × Fin n) :=
  (Equiv.refl _).prodCongr μ.symm

def relabel (μ : Equiv.Perm (Fin n)) (E : Board n) : Board n := E.map (cellEquiv μ).toEmbedding

theorem memRelabel (μ : Equiv.Perm (Fin n)) (E : Board n) (i j : Fin n) :
    (i,j) ∈ relabel μ E ↔ (i, μ j) ∈ E := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_map.1 h
    rcases p with ⟨a,b⟩
    have hi : a = i := congrArg Prod.fst he
    have hj : μ.symm b = j := congrArg Prod.snd he
    have hb : b = μ j := by simpa only [Equiv.apply_symm_apply] using congrArg μ hj
    rwa [← hi, ← hb]
  · intro h
    exact Finset.mem_map.2 ⟨(i, μ j), h, by simp [cellEquiv]⟩

theorem relabelDiag {μ : Equiv.Perm (Fin n)} {E : Board n}
    (hm : ∀ i, (i, μ i) ∈ E) : Diag (relabel μ E) :=
  fun i => (memRelabel μ E i i).2 (hm i)

def permRelabel (μ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := σ.trans μ.symm
  invFun σ := σ.trans μ
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

theorem countRelabel (μ : Equiv.Perm (Fin n)) (E : Board n) :
    count (relabel μ E) = count E := by
  unfold count
  symm
  apply Finset.card_equiv (permRelabel μ)
  intro σ
  simp only [memMatching, memRelabel, permRelabel, Equiv.coe_fn_mk,
    Equiv.trans_apply, Equiv.apply_symm_apply]

theorem relabelInsert (μ : Equiv.Perm (Fin n)) (E : Board n) (e : Fin n × Fin n) :
    relabel μ (insert e E) = insert (cellEquiv μ e) (relabel μ E) := by
  simp [relabel]

theorem gainsRelabel (μ : Equiv.Perm (Fin n)) (E : Board n) :
    gains (relabel μ E) = gains E := by
  unfold gains
  symm
  apply Finset.card_equiv (cellEquiv μ)
  rintro ⟨i,j⟩
  simp only [memWins, ← relabelInsert, countRelabel]
  change ((i,j) ∉ E ∧ _) ↔ ((i, μ.symm j) ∉ relabel μ E ∧ _)
  simp only [memRelabel, Equiv.apply_symm_apply]



variable {n : ℕ}

theorem runWins {E : Board n} (diag : Diag E)
    {u v : Fin n} {d : ℕ} (seq : Fin (d+1) → Fin n)
    (inj : Function.Injective seq) (first : seq ⟨0, by omega⟩ = v)
    (last : seq ⟨d, by omega⟩ = u)
    (step : ∀ k : ℕ, (hk : k < d) →
      (seq ⟨k, by omega⟩, seq ⟨k+1, by omega⟩) ∈ E)
    (missing : (u,v) ∉ E) : (u,v) ∈ wins E := by
  classical
  let xs := List.ofFn seq
  have nd : xs.Nodup := List.nodup_ofFn_ofInjective inj
  have len : xs.length = d+1 := List.length_ofFn
  have edgeNew : xs.formPerm u = v := by
    have h := List.formPerm_apply_getElem xs nd d (by omega)
    simpa only [xs, List.length_ofFn, List.getElem_ofFn, Nat.mod_self, first, last] using h
  refine win_iff.2 ⟨missing, xs.formPerm, ?_, Prod.ext rfl edgeNew⟩
  intro i
  by_cases hmem : i ∈ xs
  · obtain ⟨k,hk,hki⟩ := List.mem_iff_getElem.mp hmem
    by_cases hlast : k = d
    · subst k
      have hi : i = u := by
        rw [← hki]
        simpa only [xs, List.getElem_ofFn] using last
      rw [hi]
      exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl edgeNew))
    · have hlt : k < d := by omega
      rw [← hki, List.formPerm_apply_lt_getElem xs nd k (by omega)]
      apply Finset.mem_insert_of_mem
      simpa only [xs, List.getElem_ofFn] using step k hlt
  · rw [List.formPerm_apply_of_notMem hmem]
    exact Finset.mem_insert_of_mem (diag i)

def line (n t : ℕ) (h : t < n) : Board n :=
  (Finset.univ : Finset (Fin t)).map
    ⟨fun i => (⟨i.val, by omega⟩, ⟨i.val+1, by omega⟩),
      fun a b eq => Fin.ext (congrArg (fun x : Fin n × Fin n => x.1.val) eq)⟩

theorem memLine {t : ℕ} {h : t < n} (a b : Fin n) :
    (a,b) ∈ line n t h ↔ b.val = a.val+1 ∧ a.val < t := by
  constructor
  · intro mem
    obtain ⟨i, _, eq⟩ := Finset.mem_map.mp mem
    have ha : i.val = a.val := congrArg (fun x : Fin n × Fin n => x.1.val) eq
    have hb : i.val+1 = b.val := congrArg (fun x : Fin n × Fin n => x.2.val) eq
    have hi := i.isLt
    exact ⟨by omega, by omega⟩
  · rintro ⟨eq, lt⟩
    exact Finset.mem_map.mpr ⟨⟨a.val,lt⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext eq.symm)⟩

theorem lineCard {t : ℕ} (h : t < n) : (line n t h).card = t := by
  simp [line]

theorem lineOffdiag {t : ℕ} (h : t < n) : line n t h ⊆ offdiag n := by
  rintro ⟨a,b⟩ mem
  have ab := ((memLine a b).mp mem).1
  apply (memOffdiag a b).mpr
  intro eq
  rw [eq] at ab
  omega

theorem boardOfArcs {A : Board n} (hoff : A ⊆ offdiag n) :
    Diag (diagonal n ∪ A) ∧ (diagonal n ∪ A).card = n+A.card := by
  classical
  refine ⟨fun i => Finset.mem_union_left _ ((memDiagonal i i).2 rfl), ?_⟩
  have disj : Disjoint (diagonal n) A := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ md ma
    exact (memOffdiag a b).1 (hoff ma) ((memDiagonal a b).1 md)
  rw [Finset.card_union_of_disjoint disj, diagonalCard]

theorem backwardsWins {t : ℕ} (h : t < n) {j i : Fin n} (ji : j < i) (hi : i.val ≤ t) :
    (i,j) ∈ wins (diagonal n ∪ line n t h) := by
  classical
  have hji : j.val < i.val := ji
  let d := i.val-j.val
  let seq (k : Fin (d+1)) : Fin n := ⟨j.val+k.val, by
    have hn := k.isLt
    dsimp [d] at hn
    omega⟩
  have diag := (boardOfArcs (lineOffdiag h)).1
  apply runWins diag seq
  · intro a b eq
    apply Fin.ext
    have heq := congrArg Fin.val eq
    change j.val+a.val = j.val+b.val at heq
    omega
  · apply Fin.ext
    simp [seq]
  · apply Fin.ext
    dsimp [seq,d]
    omega
  · intro k hk
    apply Finset.mem_union_right
    apply (memLine _ _).2
    have : k < i.val - j.val := hk
    change (j.val+(k+1) = (j.val+k)+1) ∧ j.val+k < t
    omega
  · intro haveOld
    rcases Finset.mem_union.mp haveOld with hd | hline
    · exact (ne_of_lt ji) ((memDiagonal i j).1 hd).symm
    · have eq := ((memLine i j).1 hline).1
      omega

theorem lineFloor {t : ℕ} (ht : t < n) :
    (t+1).choose 2 ≤ gains (diagonal n ∪ line n t ht) := by
  classical
  have hn : t+1 ≤ n := by omega
  let boxes := (Finset.univ : Finset (Fin (t+1))).powersetCard 2
  let send (s : Finset (Fin (t+1))) : Fin n × Fin n :=
    if h : s.Nonempty then ((s.max' h).castLE hn, (s.min' h).castLE hn)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have ordered {s : Finset (Fin (t+1))} (hs : s ∈ boxes) :
      ∃ a b : Fin (t+1), a < b ∧ s = {a,b} ∧ send s = (b.castLE hn,a.castLE hn) := by
    have sc : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
    obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp sc
    rcases lt_or_gt_of_ne ne with ij | ji
    · refine ⟨i,j,ij,rfl,?_⟩
      simp [send, max_eq_right ij.le, min_eq_left ij.le]
    · refine ⟨j,i,ji,Finset.pair_comm _ _,?_⟩
      simp [send, max_eq_left ji.le, min_eq_right ji.le]
  have bnd : boxes.card ≤ (wins (diagonal n ∪ line n t ht)).card := by
    apply Finset.card_le_card_of_injOn send
    · intro s hs
      obtain ⟨a,b,ab,_,eq⟩ := ordered hs
      rw [eq]
      exact backwardsWins ht ab (by change b.val ≤ t; have := b.isLt; omega)
    · intro s hs u hu he
      obtain ⟨a,b,_,rfl,hs⟩ := ordered hs
      obtain ⟨c,d,_,rfl,hu⟩ := ordered hu
      rw [hs,hu] at he
      have ba : b = d := Fin.ext (congrArg (fun x : Fin n × Fin n => x.1.val) he)
      have ac : a = c := Fin.ext (congrArg (fun x : Fin n × Fin n => x.2.val) he)
      rw [ac,ba]
  simpa [boxes, gains, Finset.card_powersetCard] using bnd

def nextVertex (m z : ℕ) : ℕ := if z+1 < m then z+1 else 0

def around {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) : Board n :=
  (Finset.univ : Finset (Fin m)).map
    ⟨fun i => (i.castLE hn, ⟨nextVertex m i.val, by unfold nextVertex; split <;> omega⟩),
      fun a b e => Fin.ext (congrArg (fun x : Fin n × Fin n => x.1.val) e)⟩

theorem memAround {m : ℕ} {hm : 0 < m} {hn : m ≤ n} (a b : Fin n) :
    (a,b) ∈ around hm hn ↔ a.val < m ∧ b.val = nextVertex m a.val := by
  constructor
  · intro h
    obtain ⟨i, _, eq⟩ := Finset.mem_map.mp h
    have ei : i.val = a.val := congrArg (fun x : Fin n × Fin n => x.1.val) eq
    have ej : nextVertex m i.val = b.val := congrArg (fun x : Fin n × Fin n => x.2.val) eq
    exact ⟨by rw [← ei]; exact i.isLt, by simpa [ei] using ej.symm⟩
  · rintro ⟨ai, eq⟩
    exact Finset.mem_map.mpr ⟨⟨a.val,ai⟩, Finset.mem_univ _, Prod.ext rfl (Fin.ext eq.symm)⟩

theorem aroundCard {m : ℕ} (hm : 0 < m) (hn : m ≤ n) : (around hm hn).card = m := by
  simp [around]

theorem aroundOffdiag {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    around (by omega : 0 < m) hn ⊆ offdiag n := by
  rintro ⟨a,b⟩ h
  have ⟨aLt, bNext⟩ := (memAround a b).mp h
  apply (memOffdiag a b).mpr
  intro eq
  subst b
  unfold nextVertex at bNext
  split at bNext <;> omega

def wrapOnce (m x : ℕ) : ℕ := if x < m then x else x-m

theorem aroundWins {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) {E : Board n}
    (diag : Diag E) (incl : around (by omega : 0 < m) hn ⊆ E)
    {u v : Fin n} (hu : u.val < m) (hv : v.val < m) (miss : (u,v) ∉ E) :
    (u,v) ∈ wins E := by
  classical
  let d := if v.val ≤ u.val then u.val-v.val else m+u.val-v.val
  have dlt : d < m := by dsimp [d]; split <;> omega
  let seq (k : Fin (d+1)) : Fin n :=
    ⟨wrapOnce m (v.val+k.val), by
      have kr := k.isLt
      unfold wrapOnce
      split <;> omega⟩
  apply runWins diag seq
  · intro a b eq
    apply Fin.ext
    have ma := a.isLt
    have mb := b.isLt
    have eqval := congrArg Fin.val eq
    change wrapOnce m (v.val+a.val) = wrapOnce m (v.val+b.val) at eqval
    unfold wrapOnce at eqval
    split_ifs at eqval <;> omega
  · apply Fin.ext
    simp [seq, wrapOnce, hv]
  · apply Fin.ext
    change wrapOnce m (v.val+d) = u.val
    dsimp [d]
    unfold wrapOnce
    split_ifs <;> omega
  · intro k hk
    apply incl
    apply (memAround _ _).2
    change wrapOnce m (v.val+k) < m ∧
      wrapOnce m (v.val+(k+1)) = nextVertex m (wrapOnce m (v.val+k))
    constructor
    · unfold wrapOnce
      split <;> omega
    · unfold nextVertex wrapOnce
      split_ifs <;> omega
  · exact miss

def castCell {m n : ℕ} (hn : m ≤ n) : (Fin m × Fin m) ↪ (Fin n × Fin n) :=
  ⟨fun e => (e.1.castLE hn, e.2.castLE hn), fun _a _b eq =>
    Prod.ext
      (Fin.ext (congrArg (fun e : Fin n × Fin n => e.1.val) eq))
      (Fin.ext (congrArg (fun e : Fin n × Fin n => e.2.val) eq))⟩

noncomputable def smallOff {m n : ℕ} (hn : m ≤ n) : Board n :=
  (offdiag m).map (castCell hn)

theorem memSmallOff {m : ℕ} {hn : m ≤ n} (a b : Fin n) :
    (a,b) ∈ smallOff hn ↔ a.val < m ∧ b.val < m ∧ a ≠ b := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, hmem, e⟩ := Finset.mem_map.1 h
    have ea : i.val = a.val := congrArg (fun e : Fin n × Fin n => e.1.val) e
    have eb : j.val = b.val := congrArg (fun e : Fin n × Fin n => e.2.val) e
    refine ⟨by rw [← ea]; exact i.isLt, by rw [← eb]; exact j.isLt, ?_⟩
    intro eq
    exact (memOffdiag i j).1 hmem (Fin.ext (ea.trans (congrArg Fin.val eq) |>.trans eb.symm))
  · rintro ⟨ha,hb,ne⟩
    refine Finset.mem_map.2 ⟨(⟨a.val,ha⟩,⟨b.val,hb⟩), (memOffdiag _ _).2 ?_, rfl⟩
    intro eq
    apply ne
    exact Fin.ext (congrArg (fun i : Fin m => i.val) eq)

theorem smallOffCard {m : ℕ} (hn : m ≤ n) : (smallOff hn).card = m*(m-1) := by
  simp [smallOff, offdiagCard]

theorem sparseCycleFloor {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    m*(m-2) ≤ gains (diagonal n ∪ around (by omega : 0<m) hn) := by
  classical
  let A := around (by omega : 0 < m) hn
  have hs : A ⊆ smallOff hn := by
    rintro ⟨i,j⟩ hj
    rcases (memAround i j).1 hj with ⟨ia, jb⟩
    refine (memSmallOff i j).2 ⟨ia, ?_, (memOffdiag i j).1 (aroundOffdiag hm hn hj)⟩
    rw [jb]
    unfold nextVertex
    split <;> omega
  have hw : smallOff hn \ A ⊆ wins (diagonal n ∪ A) := by
    rintro ⟨i,j⟩ hj
    have hj' := Finset.mem_sdiff.1 hj
    have ⟨ia,jb,ne⟩ := (memSmallOff i j).1 hj'.1
    apply aroundWins hm hn (boardOfArcs (aroundOffdiag hm hn)).1
      (fun e h => Finset.mem_union_right _ h) ia jb
    intro h
    rcases Finset.mem_union.1 h with hd | hA
    · exact ne ((memDiagonal i j).1 hd)
    · exact hj'.2 hA
  have card := Finset.card_le_card hw
  rw [Finset.card_sdiff_of_subset hs, smallOffCard, aroundCard] at card
  change m*(m-2) ≤ (wins (diagonal n ∪ A)).card
  have eq : m*(m-1)-m = m*(m-2) := by
    calc
      m*(m-1)-m = m*(m-1)-m*1 := by simp only [Nat.mul_one]
      _ = m*((m-1)-1) := (Nat.mul_sub_left_distrib m (m-1) 1).symm
      _ = m*(m-2) := by congr 1
  exact eq ▸ card

theorem denseWitness {t : ℕ} (hn : n ≤ t) (ht : t ≤ n*(n-1)) :
    ∃ E : Board n, E.card = n+t ∧ 0 < count E ∧ n*(n-1)-t ≤ gains E := by
  classical
  by_cases zero : n = 0
  · subst n
    have zt : t=0 := by simpa using ht
    subst t
    refine ⟨∅, by simp, countPosOfDiag (by intro i; exact Fin.elim0 i), by omega⟩
  have two : 2 ≤ n := by
    by_contra h
    have one : n = 1 := by omega
    subst n
    simp at ht
    omega
  let C : Board n := around (by omega : 0<n) (le_refl n)
  have csub : C ⊆ offdiag n := aroundOffdiag two (le_refl n)
  have cc : C.card = n := aroundCard _ _
  have free : t-n ≤ ((offdiag n) \ C).card := by
    rw [Finset.card_sdiff_of_subset csub, offdiagCard, cc]
    omega
  obtain ⟨X,xs,xc⟩ := Finset.exists_subset_card_eq free
  have disj : Disjoint C X := by
    rw [Finset.disjoint_left]
    intro e ec ex
    exact (Finset.mem_sdiff.1 (xs ex)).2 ec
  let A := C ∪ X
  have asub : A ⊆ offdiag n := by
    intro e he
    rcases Finset.mem_union.1 he with hc | hx
    · exact csub hc
    · exact (Finset.mem_sdiff.1 (xs hx)).1
  have ac : A.card = t := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint disj, cc, xc]
    omega
  let E := diagonal n ∪ A
  have ⟨di, ec⟩ := boardOfArcs asub
  refine ⟨E, ec.trans (congrArg (n+·) ac), countPosOfDiag di, ?_⟩
  have all : offdiag n \ A ⊆ wins E := by
    rintro ⟨i,j⟩ he
    obtain ⟨hoff, noA⟩ := Finset.mem_sdiff.1 he
    apply aroundWins two (le_refl n) di
      (fun e hc => Finset.mem_union_right _ (Finset.mem_union_left _ hc)) i.isLt j.isLt
    intro hm
    rcases Finset.mem_union.1 hm with hd | ha
    · exact (memOffdiag i j).1 hoff ((memDiagonal i j).1 hd)
    · exact noA ha
  have bound := Finset.card_le_card all
  rw [Finset.card_sdiff_of_subset asub, offdiagCard, ac] at bound
  exact bound

theorem lowerWitness {t : ℕ} (ht : t ≤ n*(n-1)) :
    ∃ E : Board n, E.card = n+t ∧ 0 < count E ∧ cap n t ≤ gains E := by
  classical
  by_cases small : t < n
  · by_cases lineBetter : t*(t-2) ≤ (t+1).choose 2
    · have h := boardOfArcs (lineOffdiag small)
      have ec := h.2
      rw [lineCard] at ec
      exact ⟨_, ec, countPosOfDiag h.1,
        by simpa [cap, small, max_eq_left lineBetter] using lineFloor small⟩
    · have two : 2 ≤ t := by
        by_contra h
        have z : t-2 = 0 := by omega
        exact lineBetter (by simp [z])
      have le : t ≤ n := by omega
      have h := boardOfArcs (aroundOffdiag two le)
      have ec := h.2
      rw [aroundCard] at ec
      exact ⟨_, ec, countPosOfDiag h.1,
        by simpa [cap, small, max_eq_right (le_of_lt (lt_of_not_ge lineBetter))]
          using sparseCycleFloor two le⟩
  · simpa [cap, small] using denseWitness (le_of_not_gt small) ht



open Relation
open scoped BigOperators Sym2

variable {n : ℕ}

private theorem chooseTwoIdentity : ∀ a : ℕ, 2 * (a+1).choose 2 = a*(a+1)
  | 0 => by decide
  | a+1 => by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, chooseTwoIdentity a]
    ring

private theorem chooseTwoSuperadd (a b : ℕ) :
    (a+1).choose 2 + (b+1).choose 2 ≤ (a+b+1).choose 2 := by
  have h : a*(a+1) + b*(b+1) ≤ (a+b)*(a+b+1) := by
    calc
      a*(a+1) + b*(b+1) ≤ a*(a+1) + b*(b+1) + 2*(a*b) := Nat.le_add_right _ _
      _ = (a+b)*(a+b+1) := by ring
  rw [← chooseTwoIdentity a, ← chooseTwoIdentity b, ← chooseTwoIdentity (a+b)] at h
  omega

private theorem sumChooseTwo {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ s, (a i+1).choose 2) ≤ ((∑ i ∈ s, a i)+1).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (chooseTwoSuperadd _ _)

private theorem sumUpperBounds {ι : Type*} (s : Finset ι) (a b : ι → ℕ) (t : ℕ)
    (hs : ∑ i ∈ s, a i = t)
    (hb : ∀ i ∈ s, b i ≤ (a i+1).choose 2 ∨ b i ≤ a i*(a i-2)) :
    (∑ i ∈ s, b i) ≤ max ((t+1).choose 2) (t*(t-2)) := by
  have hat (i) (hi : i ∈ s) : a i ≤ t :=
    hs ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  by_cases ht : t ≤ 5
  · apply le_trans _ (le_max_left _ _)
    rw [← hs]
    apply le_trans (Finset.sum_le_sum ?_) (sumChooseTwo s a)
    intro i hi
    rcases hb i hi with h | h
    · exact h
    · refine h.trans ?_
      generalize heq : a i = k at *
      have hk : k ≤ 5 := heq ▸ (hat i hi).trans ht
      interval_cases k <;> decide
  · apply le_trans _ (le_max_right _ _)
    calc
      (∑ i ∈ s, b i) ≤ ∑ i ∈ s, a i * (t-2) := by
        apply Finset.sum_le_sum
        intro i hi
        rcases hb i hi with h | h
        · refine h.trans ?_
          have hsize := hat i hi
          have hmul := Nat.mul_le_mul_left (a i) (show a i + 1 ≤ 2*(t-2) by omega)
          have hmul' : a i*(a i+1) ≤ 2*(a i*(t-2)) := by
            convert hmul using 1
            ring
          rw [← chooseTwoIdentity (a i)] at hmul'
          omega
        · exact h.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hat i hi) _))
      _ = t*(t-2) := by rw [← Finset.sum_mul, hs]

private def Arc {V : Type*} (A : Finset (V × V)) (i j : V) : Prop := (i,j) ∈ A

private noncomputable def boardArcs (E : Board n) : Board n := by
  classical
  exact E \ diagonal n

private theorem memBoardArcs (E : Board n) (i j : Fin n) :
    Arc (boardArcs E) i j ↔ (i,j) ∈ E ∧ i ≠ j := by
  classical
  simp [Arc, boardArcs, memDiagonal]

private theorem boardArcsCard (E : Board n) (t : ℕ)
    (hcard : E.card = n+t) (hdiag : Diag E) : (boardArcs E).card = t := by
  classical
  have hsub : diagonal n ⊆ E := by
    rintro ⟨i,j⟩ h
    have hij := (memDiagonal i j).1 h
    subst j
    exact hdiag i
  rw [boardArcs, Finset.card_sdiff_of_subset hsub, diagonalCard, hcard]
  omega

private theorem winReach {E : Board n} {i j : Fin n} (hw : (i,j) ∈ wins E) :
    ReflTransGen (Arc (boardArcs E)) j i := by
  classical
  obtain ⟨_, σ, hp, hpair⟩ := win_iff.1 hw
  have hs : σ i = j := congrArg Prod.snd hpair
  let S : Finset (Fin n) := Finset.univ.filter fun v => ReflTransGen (Arc (boardArcs E)) j v
  have hS (v : Fin n) : v ∈ S ↔ ReflTransGen (Arc (boardArcs E)) j v := by simp [S]
  by_contra h
  have hsub : S.image σ ⊆ S := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have hpv := (hS _).1 hv
    have hvi : v ≠ i := fun e => h (e ▸ hpv)
    have he : (v, σ v) ∈ E := (Finset.mem_insert.1 (hp v)).resolve_left
      (fun e => hvi (congrArg Prod.fst e))
    by_cases hvs : v = σ v
    · exact (hS _).2 (hvs ▸ hpv)
    · exact (hS _).2 (hpv.tail ((memBoardArcs E v (σ v)).2 ⟨he, hvs⟩))
  have heq : S.image σ = S := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_of_injective S σ.injective).ge
  have hj : j ∈ S.image σ := heq.symm ▸ (hS j).2 ReflTransGen.refl
  obtain ⟨v, hv, hvj⟩ := Finset.mem_image.1 hj
  have hv' : v = i := σ.injective (hvj.trans hs.symm)
  exact h ((hS _).1 (hv' ▸ hv))

private theorem denseUpper (E : Board n) (t : ℕ) (hcard : E.card = n+t) :
    gains E ≤ n*(n-1)-t := by
  classical
  have hsub : wins E ⊆ Finset.univ \ E :=
    fun p hp => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (memWins _ _).1 hp |>.1⟩
  apply (Finset.card_le_card hsub).trans
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, hcard, Nat.mul_sub_left_distrib]
  omega

private def weakGraph {V : Type*} (A : Finset (V × V)) : SimpleGraph V :=
  SimpleGraph.fromRel (Arc A)

private def unordered {V : Type*} (e : V × V) : Sym2 V := s(e.1, e.2)

private theorem arcAdj {V : Type*} {A : Finset (V × V)}
    (hoff : ∀ i j, Arc A i j → i ≠ j) {i j : V} (h : Arc A i j) :
    (weakGraph A).Adj i j :=
  ⟨hoff i j h, Or.inl h⟩

private theorem closureReach {V : Type*} {r : V → V → Prop} {G : SimpleGraph V}
    (step : ∀ a b, r a b → G.Adj a b) {i j : V} (h : ReflTransGen r i j) :
    G.Reachable i j := by
  induction h with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ h ih => exact ih.trans (step _ _ h).reachable

private theorem arcReach {V : Type*} {A : Finset (V × V)}
    (hoff : ∀ i j, Arc A i j → i ≠ j) {i j : V} (h : ReflTransGen (Arc A) i j) :
    (weakGraph A).Reachable i j :=
  closureReach (fun _ _ hstep => arcAdj hoff hstep) h

private theorem cutAtEnd {V : Type*} {r : V → V → Prop} {x y : V}
    (h : ReflTransGen r x y) :
    ReflTransGen (fun a b => r a b ∧ a ≠ y) x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b h _ ih =>
    by_cases eq : a = y
    · subst a
      exact .refl
    · exact ih.head ⟨h, eq⟩

private theorem orientedTreeAntisymm {V : Type*} {A : Finset (V × V)}
    (hoff : ∀ i j, Arc A i j → i ≠ j) (htree : (weakGraph A).IsTree)
    (hinj : Set.InjOn unordered (↑A : Set (V × V))) {i j : V}
    (hij : ReflTransGen (Arc A) i j) (hji : ReflTransGen (Arc A) j i) :
    i = j := by
  rcases hij.cases_head with heq | ⟨k, hik, hkj⟩
  · exact heq
  exfalso
  have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 htree.isAcyclic (arcAdj hoff hik)
  apply SimpleGraph.isBridge_iff.1 hbridge
  suffices h : ((weakGraph A).deleteEdges {s(i,k)}).Reachable k i from h.symm
  refine closureReach ?_ (cutAtEnd (hkj.trans hji))
  intro a b hab
  refine SimpleGraph.deleteEdges_adj.2 ⟨arcAdj hoff hab.1, ?_⟩
  intro hs
  have e : (a,b) = (i,k) :=
    hinj (show (a,b) ∈ A from hab.1) (show (i,k) ∈ A from hik) (Set.mem_singleton_iff.1 hs)
  exact hab.2 (congrArg Prod.fst e)

private theorem weakEdgeFinset {V : Type*} [DecidableEq V] (A : Finset (V × V))
    [Fintype (weakGraph A).edgeSet] (hoff : ∀ i j, Arc A i j → i ≠ j) :
    A.image unordered = (weakGraph A).edgeFinset := by
  ext e
  induction e with
  | h i j =>
    constructor
    · intro h
      obtain ⟨⟨a,b⟩, hab, e⟩ := Finset.mem_image.1 h
      have e' : s(a,b) = s(i,j) := e
      rw [← e', SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact arcAdj hoff hab
    · intro h
      have adj : (weakGraph A).Adj i j := (SimpleGraph.mem_edgeSet _).1 (SimpleGraph.mem_edgeFinset.1 h)
      rcases adj.2 with h | h
      · exact Finset.mem_image.2 ⟨(i,j), h, rfl⟩
      · exact Finset.mem_image.2 ⟨(j,i), h, Sym2.eq_swap⟩

private theorem componentUpper {V : Type*} [Fintype V] (A B : Finset (V × V))
    (hA : ∀ i j, Arc A i j → i ≠ j)
    (hB : ∀ i j, (i,j) ∈ B → i ≠ j ∧ ¬Arc A i j ∧ ReflTransGen (Arc A) j i)
    (hc : (weakGraph A).Connected) :
    B.card ≤ (A.card+1).choose 2 ∨ B.card ≤ A.card*(A.card-2) := by
  classical
  let : Fintype (weakGraph A).edgeSet := Fintype.ofFinite _
  have he := weakEdgeFinset A hA
  have hle : (weakGraph A).edgeFinset.card ≤ A.card := he ▸ Finset.card_image_le
  have hv := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hv
  by_cases hsmall : A.card < Fintype.card V
  · left
    have hcount : (weakGraph A).edgeFinset.card = A.card := by omega
    have hverts : Fintype.card V = A.card + 1 := by omega
    have ht : (weakGraph A).IsTree := SimpleGraph.isTree_iff_connected_and_card.2 ⟨hc, by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        hcount, hverts]⟩
    have hinj : Set.InjOn unordered (↑A : Set (V × V)) :=
      Finset.card_image_iff.1 (congrArg Finset.card he |>.trans hcount)
    have bInj : Set.InjOn unordered (↑B : Set (V × V)) := by
      rintro ⟨i,j⟩ hij ⟨a,b⟩ hab e
      change s(i,j) = s(a,b) at e
      rcases (Sym2.mk_eq_mk_iff (p := (i,j)) (q := (a,b))).1 e with eq | eq
      · exact eq
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at eq
        rcases eq with ⟨rfl, rfl⟩
        exact False.elim ((hB _ _ hij).1
          (orientedTreeAntisymm hA ht hinj (hB _ _ hab).2.2 (hB _ _ hij).2.2))
    have bSub : B.image unordered ⊆ (⊤ : SimpleGraph V).edgeFinset := by
      intro e he'
      obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.1 he'
      rw [SimpleGraph.mem_edgeFinset]
      exact (SimpleGraph.mem_edgeSet _).2 (hB i j hij).1
    have hb := Finset.card_le_card bSub
    rw [Finset.card_image_iff.2 bInj, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hverts] at hb
    exact hb
  · right
    have hd : Disjoint A B := Finset.disjoint_left.2 (by
      rintro ⟨i,j⟩ ha hb
      exact (hB i j hb).2.1 ha)
    have hsub : A ∪ B ⊆ (Finset.univ : Finset V).offDiag := by
      rintro ⟨i,j⟩ h
      have hij : i ≠ j := (Finset.mem_union.1 h).elim (hA i j) (fun hb => (hB i j hb).1)
      simp [hij]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.offDiag_card, Finset.card_univ] at hcard
    have hoffCount (m : ℕ) : m*m-m = m*(m-1) := by simp [Nat.mul_sub_left_distrib]
    rw [hoffCount] at hcard
    have hmono := Nat.mul_le_mul (le_of_not_gt hsmall) (Nat.sub_le_sub_right (le_of_not_gt hsmall) 1)
    have hdiff : A.card*(A.card-1) - A.card = A.card*(A.card-2) := by
      simp only [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.sub_sub, Nat.mul_two]
    omega

private noncomputable def onComponent {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) (F : Finset (V × V)) : Finset (c × c) := by
  classical
  letI : Fintype c := Fintype.ofFinite _
  exact Finset.univ.filter fun e : c × c => (e.1.val, e.2.val) ∈ F

private theorem memOnComponent {V : Type*} [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) (F : Finset (V × V)) (i j : c) :
    (i,j) ∈ onComponent c F ↔ (i.val,j.val) ∈ F := by
  simp [onComponent]

private theorem componentCard {V : Type*} [Finite V] {G : SimpleGraph V}
    [DecidableEq G.ConnectedComponent] (c : G.ConnectedComponent) (F : Finset (V × V))
    (hstay : ∀ i j, (i,j) ∈ F → G.connectedComponentMk i = G.connectedComponentMk j) :
    (onComponent c F).card = (F.filter fun e => G.connectedComponentMk e.1 = c).card := by
  let f : (c × c) ↪ (V × V) :=
    ⟨fun e => (e.1.val, e.2.val), fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  have hm : (onComponent c F).map f = F.filter (fun e => G.connectedComponentMk e.1 = c) := by
    ext e
    rcases e with ⟨i,j⟩
    constructor
    · intro hp
      obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_map.1 hp
      change (a.val,b.val) = (i,j) at he
      have hi : a.val = i := congrArg Prod.fst he
      have ha : G.connectedComponentMk a.val = c := a.property
      exact Finset.mem_filter.2 ⟨he ▸ (memOnComponent c F a b).1 hab, hi ▸ ha⟩
    · intro h
      obtain ⟨hij, hi⟩ := Finset.mem_filter.1 h
      have hj := (hstay i j hij).symm.trans hi
      exact Finset.mem_map.2 ⟨(⟨i,hi⟩,⟨j,hj⟩), (memOnComponent c F _ _).2 hij, rfl⟩
  rw [← hm, Finset.card_map]

private theorem componentGraph {V : Type*} [Finite V] {A : Finset (V × V)}
    (c : (weakGraph A).ConnectedComponent) :
    weakGraph (onComponent c A) = c.toSimpleGraph := by
  ext i j
  change (i ≠ j ∧ (Arc (onComponent c A) i j ∨ Arc (onComponent c A) j i)) ↔
    (i.val ≠ j.val ∧ (Arc A i.val j.val ∨ Arc A j.val i.val))
  simp only [Arc, memOnComponent, ne_eq, Subtype.ext_iff]

private theorem liftArcReach {V : Type*} [Finite V] {A : Finset (V × V)}
    (c : (weakGraph A).ConnectedComponent) (hA : ∀ i j, Arc A i j → i ≠ j)
    {i j : V} (hi : i ∈ c.supp) (hj : j ∈ c.supp) (h : ReflTransGen (Arc A) i j) :
    ReflTransGen (Arc (onComponent c A)) (⟨i,hi⟩ : c) ⟨j,hj⟩ := by
  induction h with
  | refl => exact .refl
  | @tail u v _ hstep ih =>
    have hu : u ∈ c.supp := (c.mem_supp_congr_adj (arcAdj hA hstep)).2 hj
    exact (ih hu).tail ((memOnComponent c A _ _).2 hstep)

private theorem graphUpper {V : Type*} [Fintype V] (A B : Finset (V × V))
    (hA : ∀ i j, Arc A i j → i ≠ j)
    (hB : ∀ i j, (i,j) ∈ B → i ≠ j ∧ ¬Arc A i j ∧ ReflTransGen (Arc A) j i) :
    B.card ≤ max ((A.card+1).choose 2) (A.card*(A.card-2)) := by
  classical
  let G := weakGraph A
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let a (c : G.ConnectedComponent) := (onComponent c A).card
  let b (c : G.ConnectedComponent) := (onComponent c B).card
  have hsum (F : Finset (V × V))
      (hstay : ∀ i j, (i,j) ∈ F → G.connectedComponentMk i = G.connectedComponentMk j) :
      (∑ c : G.ConnectedComponent, (onComponent c F).card) = F.card := by
    simp only [componentCard _ _ hstay]
    exact (Finset.card_eq_sum_card_fiberwise (fun (_ : V × V) _ => Finset.mem_univ _)).symm
  have hasum : ∑ c : G.ConnectedComponent, a c = A.card :=
    hsum A fun i j h => SimpleGraph.ConnectedComponent.sound (arcAdj hA h).reachable
  have hbsum : ∑ c : G.ConnectedComponent, b c = B.card :=
    hsum B fun i j h => SimpleGraph.ConnectedComponent.sound (arcReach hA (hB i j h).2.2).symm
  rw [← hbsum]
  refine sumUpperBounds Finset.univ a b A.card hasum ?_
  intro c _
  let : Fintype c := Fintype.ofFinite _
  refine componentUpper (onComponent c A) (onComponent c B) ?_ ?_ ?_
  · intro i j h
    exact fun e => hA i.val j.val ((memOnComponent c A i j).1 h) (congrArg Subtype.val e)
  · intro i j h
    obtain ⟨hne, hmiss, hreach⟩ := hB i.val j.val ((memOnComponent c B i j).1 h)
    exact ⟨fun e => hne (congrArg Subtype.val e),
      fun hp => hmiss ((memOnComponent c A i j).1 hp),
      liftArcReach c hA j.property i.property hreach⟩
  · rw [componentGraph]
    exact c.connected_toSimpleGraph

theorem upperDiag (E : Board n) (t : ℕ) (hcard : E.card = n+t) (hdiag : Diag E) :
    gains E ≤ cap n t := by
  by_cases h : t < n
  · rw [cap, ite_eq_left h, ← boardArcsCard E t hcard hdiag]
    refine graphUpper (boardArcs E) (wins E) ?_ ?_
    · intro i j harc
      exact ((memBoardArcs E i j).1 harc).2
    · intro i j hw
      have hm := (memWins E (i,j)).1 hw |>.1
      refine ⟨?_, fun harc => hm ((memBoardArcs E i j).1 harc).1, winReach hw⟩
      intro e
      subst j
      exact hm (hdiag i)
  · simpa only [cap, ite_eq_right h] using denseUpper E t hcard


theorem upperFromMatching {n t : ℕ} {E : Board n} (hcard : E.card = n+t)
    (hmatch : 0 < count E) : gains E ≤ cap n t := by
  obtain ⟨μ, hμ⟩ := matchingOfCount hmatch
  rw [← gainsRelabel μ E]
  exact upperDiag (relabel μ E) t (by simpa [relabel] using hcard) (relabelDiag hμ)

theorem matchingExtremum {n t : ℕ} (ht : t ≤ n*(n-1)) :
    (∀ E : Board n, E.card = n+t → 0 < count E → gains E ≤ cap n t) ∧
      ∃ E : Board n, E.card = n+t ∧ 0 < count E ∧ gains E = cap n t := by
  refine ⟨fun _ eq pos => upperFromMatching eq pos, ?_⟩
  obtain ⟨E, eq, pos, floor⟩ := lowerWitness ht
  exact ⟨E, eq, pos, le_antisymm (upperFromMatching eq pos) floor⟩

end PEqualNP.Outside.L_lib_2388

theorem PEqualNP.Outside.L_lib_2388 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n t : ℕ, t ≤ n*(n-1) →
  let V := Fin n
  let count := fun E : Finset (V × V) =>
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ i, (i, σ i) ∈ E)).card
  let gains := fun E : Finset (V × V) =>
    ((Finset.univ : Finset (V × V)).filter (fun e => e ∉ E ∧ count E < count (insert e E))).card
  let cap := if t < n then max ((t+1).choose 2) (t*(t-2)) else n*(n-1)-t
  (∀ E : Finset (V × V), E.card = n+t → 0 < count E → gains E ≤ cap) ∧
    ∃ E : Finset (V × V), E.card = n+t ∧ 0 < count E ∧ gains E = cap) := by
  dsimp only
  intro n t ht
  have h := PEqualNP.Outside.L_lib_2388.matchingExtremum ht
  unfold PEqualNP.Outside.L_lib_2388.gains PEqualNP.Outside.L_lib_2388.wins
    PEqualNP.Outside.L_lib_2388.count PEqualNP.Outside.L_lib_2388.matchingSet
    PEqualNP.Outside.L_lib_2388.cap at h
  convert h using 1 <;> congr! 10

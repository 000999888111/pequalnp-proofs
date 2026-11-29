import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2866_aux

open BigOperators

abbrev C := Fin 3

def proper {V : Type} (G : SimpleGraph V) (c : V → C) : Prop :=
  ∀ i j, G.Adj i j → c i ≠ c j

def accepts {V : Type} (Q : Finset (V → C)) (G : SimpleGraph V) : Prop :=
  ∃ c, proper G c ∧ ∃ m ∈ Q, ∀ v, c v ≠ m v

def complete {V : Type} (F : SimpleGraph V) (Q : Finset (V → C)) : Prop :=
  ∀ G : SimpleGraph V, F ≤ G → ((∃ c, proper G c) ↔ accepts Q G)

def between {V : Type} (c : V → C) : SimpleGraph V where
  Adj i j := c i ≠ c j
  symm := by constructor; intro i j h; exact h.symm
  loopless := by constructor; intro i h; exact h rfl

theorem perm_of_between {V : Type} {c d : V → C}
    (surj : Function.Surjective c) (hd : proper (between c) d) :
    ∃ p : Equiv.Perm C, ∀ v, p (c v) = d v := by
  classical
  choose w hw using surj
  let e (i : C) := d (w i)
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    apply hd (w i) (w j) _ eq
    change c (w i) ≠ c (w j)
    simpa only [hw] using ne
  have onto := Finite.injective_iff_surjective.mp inj
  refine ⟨Equiv.ofBijective e ⟨inj, onto⟩, fun v => ?_⟩
  obtain ⟨i, hi⟩ := onto (d v)
  have eq : c v = i := by
    by_contra ne
    apply hd v (w i) _ hi.symm
    change c v ≠ c (w i)
    simpa only [hw] using ne
  exact (congrArg e eq).trans hi

theorem missing {V : Type} (c : V → C) :
    ¬ Function.Surjective c ↔ ∃ k : C, ∀ v, c v ≠ k := by
  classical
  simp only [Function.Surjective, not_forall, not_exists]

def used {n : Nat} (c : Fin n → C) : Finset C :=
  Finset.univ.image c

theorem split_color {n : Nat} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} {c : Fin n → C}
    (good : proper G c) (ns : ¬ Function.Surjective c) :
    ∃ d : Fin n → C, proper G d ∧ (used c).card < (used d).card := by
  classical
  obtain ⟨k, hk⟩ := (missing c).mp ns
  have not_used : k ∉ used c := by
    intro h
    obtain ⟨v, _, e⟩ := Finset.mem_image.mp h
    exact hk v e
  have small : (used c).card ≤ 2 := by
    calc
      _ ≤ (Finset.univ.erase k).card := Finset.card_le_card (fun i hi =>
        Finset.mem_erase.mpr ⟨fun e => not_used (e ▸ hi), Finset.mem_univ i⟩)
      _ = 2 := by simp [Finset.card_erase_of_mem]
  obtain ⟨a, b, hab, cab⟩ : ∃ a b : Fin n, a ≠ b ∧ c a = c b := by
    by_contra no
    have inj : Function.Injective c := by
      intro a b eq
      by_contra ne
      exact no ⟨a, b, ne, eq⟩
    have card : (used c).card = n := by
      rw [used, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    omega
  let d (v : Fin n) : C := if v = a then k else c v
  refine ⟨d, ?_, ?_⟩
  · intro i j e
    have ij : i ≠ j := G.ne_of_adj e
    by_cases ia : i = a
    · have ja : j ≠ a := fun e => ij (ia.trans e.symm)
      simpa [d, ia, ja] using (hk j).symm
    · by_cases ja : j = a
      · simpa [d, ia, ja] using hk i
      · simpa [d, ia, ja] using good i j e
  · have sub : insert k (used c) ⊆ used d := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [d]⟩
      · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hi
        by_cases va : v = a
        · subst v
          exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by
            simpa [d, hab.symm, ← cab] using hv⟩
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simpa [d, va] using hv⟩
    have h := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem not_used] at h
    omega

theorem surj_coloring {n : Nat} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)} {c : Fin n → C}
    (good : proper G c) : ∃ d, Function.Surjective d ∧ proper G d := by
  classical
  let B := (Finset.univ.filter (fun c : Fin n → C => proper G c)).image
    (fun c => (used c).card)
  have mem (d : Fin n → C) (ok : proper G d) : (used d).card ∈ B :=
    Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩, rfl⟩
  have ne : B.Nonempty := ⟨_, mem c good⟩
  have mx := Finset.max'_mem B ne
  obtain ⟨d, hd, de⟩ := Finset.mem_image.mp mx
  have ok := (Finset.mem_filter.mp hd).2
  refine ⟨d, ?_, ok⟩
  by_contra hs
  obtain ⟨e, he, large⟩ := split_color hn ok hs
  exact (not_lt_of_ge (Finset.le_max' B _ (mem e he))) (de ▸ large)

theorem characterization {n : Nat} (hn : 3 ≤ n) (F : SimpleGraph (Fin n))
    (Q : Finset (Fin n → C)) :
    complete F Q ↔ ∀ c : Fin n → C, Function.Surjective c → proper F c →
      ∃ (p : Equiv.Perm C) (m : Fin n → C), m ∈ Q ∧ ∀ v, p (c v) ≠ m v := by
  constructor
  · intro h c cs cf
    have ext : F ≤ between c := by
      intro i j e
      exact cf i j e
    have col : proper (between c) c := by
      intro i j e
      exact e
    obtain ⟨d, hd, m, hm, avoid⟩ := (h (between c) ext).mp ⟨c, col⟩
    obtain ⟨p, hp⟩ := perm_of_between cs hd
    exact ⟨p, m, hm, fun v => by simpa only [hp] using avoid v⟩
  · intro h G sub
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨d, ds, dg⟩ := surj_coloring hn hc
      have df : proper F d := fun i j e => dg i j (sub e)
      obtain ⟨p, m, hm, avoid⟩ := h d ds df
      exact ⟨fun v => p (d v), fun i j e h => dg i j e (p.injective h), m, hm, avoid⟩
    · rintro ⟨c, hc, _⟩
      exact ⟨c, hc⟩

def misses {n : Nat} (m : Fin n → C) : Finset (Fin n → C) :=
  Finset.univ.filter (fun f => ∀ v, f v ≠ m v)

theorem mem_misses {n : Nat} {m f : Fin n → C} :
    f ∈ misses m ↔ ∀ v, f v ≠ m v := by
  simp [misses]

theorem card_misses {n : Nat} (m : Fin n → C) : (misses m).card = 2 ^ n := by
  classical
  let A (v : Fin n) : Finset C := Finset.univ.erase (m v)
  let e : (misses m : Type) ≃ (∀ v, (A v : Type)) :=
    { toFun := fun f v =>
        ⟨f.val v, Finset.mem_erase.mpr ⟨(mem_misses.mp f.property) v, Finset.mem_univ _⟩⟩
      invFun := fun f =>
        ⟨fun v => (f v).val, mem_misses.mpr (fun v => (Finset.mem_erase.mp (f v).property).1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have each (v : Fin n) : (A v).card = 2 := by simp [A, Finset.card_erase_of_mem]
  calc
    _ = ∏ v, (A v).card := by
      simpa only [Fintype.card_coe, Fintype.card_pi] using Fintype.card_congr e
    _ = _ := by simp [each]

theorem last_color : ∀ a b c d : C,
    a ≠ b → a ≠ c → b ≠ c → (d ≠ a ∧ d ≠ b ↔ d = c) := by
  decide +kernel

theorem inter_const {n : Nat} (a b c : C) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    misses (fun _ : Fin n => a) ∩ misses (fun _ => b) = {fun _ => c} := by
  classical
  ext f
  simp only [Finset.mem_inter, mem_misses, Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hb⟩
    exact funext fun v => (last_color a b c (f v) ab ac bc).mp ⟨ha v, hb v⟩
  · rintro rfl
    exact ⟨fun _ => ac.symm, fun _ => bc.symm⟩

noncomputable def surjWords (n : Nat) : Finset (Fin n → C) := by
  classical
  exact Finset.univ.filter Function.Surjective

theorem mem_surjWords {n : Nat} {f : Fin n → C} :
    f ∈ surjWords n ↔ Function.Surjective f := by
  classical
  simp [surjWords]

theorem card_partition {n : Nat} (hn : 3 ≤ n) :
    3 ^ n + 3 = 3 * 2 ^ n + (surjWords n).card := by
  classical
  let A (i : C) := misses (fun _ : Fin n => i)
  let B := (A 0 ∪ A 1) ∪ A 2
  have each (i : C) : (A i).card = 2 ^ n := card_misses _
  have e01 : A 0 ∩ A 1 = {fun _ => 2} := inter_const 0 1 2 (by decide) (by decide) (by decide)
  have e02 : A 0 ∩ A 2 = {fun _ => 1} := inter_const 0 2 1 (by decide) (by decide) (by decide)
  have e12 : A 1 ∩ A 2 = {fun _ => 0} := inter_const 1 2 0 (by decide) (by decide) (by decide)
  have c01 : (A 0 ∩ A 1).card = 1 := by rw [e01, Finset.card_singleton]
  have c012 : ((A 0 ∪ A 1) ∩ A 2).card = 2 := by
    have eq : (A 0 ∪ A 1) ∩ A 2 = (A 0 ∩ A 2) ∪ (A 1 ∩ A 2) := by
      ext f
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    have ne : (fun _ : Fin n => (1 : C)) ≠ (fun _ => 0) := by
      intro eq
      have e := congrFun eq ⟨0, by omega⟩
      exact (by decide : (1 : C) ≠ 0) e
    rw [eq, e02, e12, Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr ne)]
    simp
  have sum01 := Finset.card_union_add_card_inter (s := A 0) (t := A 1)
  have sum012 := Finset.card_union_add_card_inter (s := A 0 ∪ A 1) (t := A 2)
  rw [c01, each, each] at sum01
  rw [c012, each 2] at sum012
  have bcard : B.card + 3 = 3 * 2 ^ n := by
    change ((A 0 ∪ A 1) ∪ A 2).card + 3 = _
    omega
  have memB (f : Fin n → C) : f ∈ B ↔ ¬ Function.Surjective f := by
    rw [missing]
    simp only [B, A, Finset.mem_union, mem_misses]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> first | exact Or.inl (Or.inl hi) | exact Or.inl (Or.inr hi) | exact Or.inr hi
  have union : surjWords n ∪ B = Finset.univ := by
    ext f
    by_cases hs : Function.Surjective f <;> simp [mem_surjWords, memB, hs]
  have disj : Disjoint (surjWords n) B := Finset.disjoint_left.mpr fun f hf hb =>
    (memB f).mp hb (mem_surjWords.mp hf)
  have sum := Finset.card_union_of_disjoint disj
  rw [union, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at sum
  omega

theorem count_bound {n : Nat} (hn : 3 ≤ n) (Q : Finset (Fin n → C))
    (h : complete (⊥ : SimpleGraph (Fin n)) Q) :
    3 ^ n + 3 ≤ 3 * 2 ^ n + 6 * 2 ^ n * Q.card := by
  classical
  have hits := (characterization hn ⊥ Q).mp h
  let pairs := (Finset.univ : Finset (Equiv.Perm C)).product Q
  let box (k : Equiv.Perm C × (Fin n → C)) := misses (fun v => k.1.symm (k.2 v))
  have sub : surjWords n ⊆ pairs.biUnion box := by
    intro c hc
    obtain ⟨p, m, hm, avoid⟩ := hits c (mem_surjWords.mp hc) (by
      intro i j e
      exact ((SimpleGraph.bot_adj i j).mp e).elim)
    refine Finset.mem_biUnion.mpr ⟨(p, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
    exact mem_misses.mpr (fun v eq => avoid v (by
      simpa using congrArg p eq))
  have perms : Fintype.card (Equiv.Perm C) = 6 := by
    simp [Fintype.card_perm, Nat.factorial]
  have bound : (surjWords n).card ≤ 6 * 2 ^ n * Q.card := by
    calc
      _ ≤ (pairs.biUnion box).card := Finset.card_le_card sub
      _ ≤ ∑ k ∈ pairs, (box k).card := Finset.card_biUnion_le
      _ = _ := by
        simp [box, card_misses, pairs, Finset.card_product, perms,
          Nat.mul_comm, Nat.mul_assoc]
  rw [card_partition hn]
  exact Nat.add_le_add_left bound _

end PEqualNP.Outside.L_lib_2866_aux

open PEqualNP.Outside.L_lib_2866_aux in
theorem PEqualNP.Outside.L_lib_2866 : ∀ n : Nat, 3 ≤ n →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (c : V → Fin 3) =>
    ∀ i j, G.Adj i j → c i ≠ c j
  let accepts := fun (Q : Finset (V → Fin 3)) (G : SimpleGraph V) =>
    ∃ c, proper G c ∧ ∃ m ∈ Q, ∀ v, c v ≠ m v
  let complete := fun (F : SimpleGraph V) (Q : Finset (V → Fin 3)) =>
    ∀ G : SimpleGraph V, F ≤ G → ((∃ c, proper G c) ↔ accepts Q G)
  (∀ F Q, complete F Q ↔
    ∀ c : V → Fin 3, Function.Surjective c → proper F c →
      ∃ (p : Equiv.Perm (Fin 3)) (m : V → Fin 3), m ∈ Q ∧ ∀ v, p (c v) ≠ m v) ∧
  ∀ Q, complete (⊥ : SimpleGraph V) Q →
    3^n + 3 ≤ 3*2^n + 6*2^n*Q.card := by
  intro n hn V proper accepts complete
  exact ⟨characterization hn, count_bound hn⟩

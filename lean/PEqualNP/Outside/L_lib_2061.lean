import PEqualNP.Defs
import Mathlib.Tactic

namespace PEqualNP.Outside.L_lib_2061

abbrev Word (k : Nat) := Finset (Fin k)
abbrev Graph (k : Nat) := Fin k → Word k
abbrev Pin (k : Nat) := Word k × Word k

variable {k : Nat}

def edge (G : Graph k) (e : Word k) : Prop :=
  ∃ i ∈ e, ∃ j ∈ e, j ∈ G i

noncomputable def pins (k : Nat) : Finset (Pin k) := by
  classical
  exact (Finset.univ : Finset (Pin k)).filter fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1

noncomputable def base (G : Graph k) : Finset (Pin k) := by
  classical
  exact (pins k).filter fun z => z.2 = ∅ ∨
    (z.1.card = 2 ∧ ((edge G z.1 ∧ z.2.card = 1) ∨ (¬ edge G z.1 ∧ z.2 = z.1)))

def Occurs (R : Finset (Word k)) (S X : Word k) : Prop :=
  ∃ w ∈ R, w ∩ S = X

noncomputable def report (P : Finset (Pin k)) (R : Finset (Word k)) : Finset (Pin k) := by
  classical
  exact P.filter fun z => Occurs R z.1 z.2

def closed (G : Graph k) (i : Fin k) : Word k := insert i (G i)

def cls (G : Graph k) (i : Fin k) : Word k :=
  Finset.univ.filter fun j => closed G i = closed G j

def classes (G : Graph k) : Finset (Word k) :=
  Finset.univ.image (cls G)

def ext (G : Graph k) (A : Word k) : Word k :=
  A.biUnion G \ A

def row (G : Graph k) (A : Word k) : Finset (Word k) :=
  {ext G A, ext G A ∪ A}

theorem memBase (G : Graph k) (S X : Word k) :
    (S, X) ∈ base G ↔ (S.card = 1 ∨ S.card = 2) ∧ X ⊆ S ∧
      (X = ∅ ∨ (S.card = 2 ∧ ((edge G S ∧ X.card = 1) ∨ (¬ edge G S ∧ X = S)))) := by
  classical
  simp only [base, pins, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem memReport (P : Finset (Pin k)) (R : Finset (Word k)) (S X : Word k) :
    (S, X) ∈ report P R ↔ (S, X) ∈ P ∧ Occurs R S X := by
  classical
  simp [report]

theorem transfer {G : Graph k} {R T : Finset (Word k)}
    (eq : report (base G) R = report (base G) T) {S X : Word k} (h : (S, X) ∈ base G) :
    Occurs R S X ↔ Occurs T S X := by
  have hm : (S, X) ∈ report (base G) R ↔ (S, X) ∈ report (base G) T := by rw [eq]
  simpa only [memReport, h, true_and] using hm

theorem pairEdge {G : Graph k} (loopless : ∀ i, i ∉ G i)
    (symm : ∀ i j, j ∈ G i ↔ i ∈ G j) (i j : Fin k) :
    edge G ({i, j} : Word k) ↔ j ∈ G i := by
  simp only [edge, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, h⟩
    · exact False.elim (loopless _ h)
    · exact h
    · exact (symm _ _).1 h
    · exact False.elim (loopless _ h)
  · exact fun h => ⟨i, Or.inl rfl, j, Or.inr rfl, h⟩

theorem zeroSingleton (w : Word k) (i : Fin k) :
    w ∩ ({i} : Word k) = ∅ ↔ i ∉ w := by
  by_cases hi : i ∈ w
  · simp [hi]
  · simp [Finset.inter_singleton_of_notMem hi, hi]

theorem zeroPair (w : Word k) (i j : Fin k) :
    w ∩ ({i, j} : Word k) = ∅ ↔ i ∉ w ∧ j ∉ w := by
  rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => ⟨fun hi => h hi (Or.inl rfl), fun hj => h hj (Or.inr rfl)⟩
  · rintro ⟨hi, hj⟩ a ha (rfl | rfl)
    · exact hi ha
    · exact hj ha

theorem singlePair (w : Word k) {i j : Fin k} (ne : i ≠ j) :
    w ∩ ({i, j} : Word k) = {i} ↔ i ∈ w ∧ j ∉ w := by
  constructor
  · intro h
    constructor
    · have hi : i ∈ w ∩ ({i, j} : Word k) := by rw [h]; simp
      exact (Finset.mem_inter.1 hi).1
    · intro hj
      have hm : j ∈ w ∩ ({i, j} : Word k) := by simp [hj]
      rw [h, Finset.mem_singleton] at hm
      exact ne hm.symm
  · rintro ⟨hi, hj⟩
    ext a
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, rfl | rfl⟩
      · rfl
      · exact False.elim (hj ha)
    · rintro rfl
      exact ⟨hi, Or.inl rfl⟩

theorem bothPair (w : Word k) (i j : Fin k) :
    w ∩ ({i, j} : Word k) = {i, j} ↔ i ∈ w ∧ j ∈ w := by
  rw [Finset.inter_eq_right]
  constructor
  · exact fun h => ⟨h (by simp), h (by simp)⟩
  · rintro ⟨hi,hj⟩ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj

theorem obsPair (a b S X : Word k) :
    Occurs ({a,b} : Finset (Word k)) S X ↔ a ∩ S = X ∨ b ∩ S = X := by
  simp [Occurs]

theorem zeroOneTest {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d}) (i : Fin k) :
    (i ∉ a ∨ i ∉ b) ↔ (i ∉ c ∨ i ∉ d) := by
  have m : (({i} : Word k), (∅ : Word k)) ∈ base G := by rw [memBase]; simp
  simpa only [obsPair, zeroSingleton] using transfer h m

theorem zeroTwoTest {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d}) {i j : Fin k} (ne : i ≠ j) :
    ((i ∉ a ∧ j ∉ a) ∨ (i ∉ b ∧ j ∉ b)) ↔
      ((i ∉ c ∧ j ∉ c) ∨ (i ∉ d ∧ j ∉ d)) := by
  have m : (({i,j} : Word k), (∅ : Word k)) ∈ base G := by
    rw [memBase]
    simp [ne]
  simpa only [obsPair, zeroPair] using transfer h m

theorem singleTest {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d}) {i j : Fin k}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j) (adj : j ∈ G i) :
    ((i ∈ a ∧ j ∉ a) ∨ (i ∈ b ∧ j ∉ b)) ↔
      ((i ∈ c ∧ j ∉ c) ∨ (i ∈ d ∧ j ∉ d)) := by
  have ne : i ≠ j := fun e => loopless i (e ▸ adj)
  have m : (({i,j} : Word k), ({i} : Word k)) ∈ base G := by
    rw [memBase]
    simp [ne, (pairEdge loopless symm i j).2 adj]
  simpa only [obsPair, singlePair _ ne] using transfer h m

theorem bothTest {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d}) {i j : Fin k}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (ne : i ≠ j) (nonadj : j ∉ G i) :
    ((i ∈ a ∧ j ∈ a) ∨ (i ∈ b ∧ j ∈ b)) ↔
      ((i ∈ c ∧ j ∈ c) ∨ (i ∈ d ∧ j ∈ d)) := by
  have e : ¬ edge G ({i,j} : Word k) := fun he => nonadj ((pairEdge loopless symm i j).1 he)
  have m : (({i,j} : Word k), ({i,j} : Word k)) ∈ base G := by
    rw [memBase]
    simp [ne, e]
  simpa only [obsPair, bothPair] using transfer h m


theorem sameFromCrossing {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d}) {i j : Fin k}
    (hia : i ∈ a) (hib : i ∉ b) (hja : j ∉ a) (hjb : j ∈ b)
    (hic : i ∈ c) (hid : i ∉ d) (hjc : j ∉ c) (hjd : j ∈ d) :
    a = c ∧ b = d := by
  constructor
  · ext x
    by_cases hx : x = j
    · subst x
      simp only [hja, hjc]
    · have same := zeroTwoTest h hx
      simp only [hja, hjb, hjc, hjd, not_true_eq_false, and_false, or_false] at same
      tauto
  · ext x
    by_cases hx : x = i
    · subst x
      simp only [hib, hid]
    · have same := zeroTwoTest h hx
      simp only [hia, hib, hic, hid, not_true_eq_false, and_false, false_or] at same
      tauto

theorem pairNested {G : Graph k} {a b c d : Word k}
    (h : report (base G) {a,b} = report (base G) {c,d})
    (different : ({a,b} : Finset (Word k)) ≠ {c,d}) :
    a ⊆ b ∨ b ⊆ a := by
  classical
  by_contra hn
  have findDifference {p q : Word k} (hsub : ¬ p ⊆ q) : ∃ i, i ∈ p ∧ i ∉ q := by
    by_contra hfind
    apply hsub
    intro i hip
    by_contra hiq
    exact hfind ⟨i, hip, hiq⟩
  obtain ⟨i, hia, hib⟩ := findDifference (fun h' => hn (Or.inl h'))
  obtain ⟨j, hjb, hja⟩ := findDifference (fun h' => hn (Or.inr h'))
  have ne : i ≠ j := fun e => hja (e ▸ hia)
  have oi := (zeroOneTest h i).1 (Or.inr hib)
  have oj := (zeroOneTest h j).1 (Or.inl hja)
  have no := (zeroTwoTest h ne).not.1 (by tauto)
  have orient : (i ∈ c ∧ i ∉ d ∧ j ∉ c ∧ j ∈ d) ∨
      (i ∈ d ∧ i ∉ c ∧ j ∉ d ∧ j ∈ c) := by tauto
  rcases orient with ⟨hic, hid, hjc, hjd⟩ | ⟨hid, hic, hjd, hjc⟩
  · obtain ⟨rfl, rfl⟩ := sameFromCrossing h hia hib hja hjb hic hid hjc hjd
    exact different rfl
  · have h' : report (base G) {a,b} = report (base G) {d,c} := by
      simpa only [Finset.pair_comm] using h
    obtain ⟨rfl, rfl⟩ := sameFromCrossing h' hia hib hja hjb hid hic hjd hjc
    exact different (Finset.pair_comm _ _)

theorem nestedDescription {G : Graph k} {R T : Finset (Word k)}
    (rc : R.card = 2) (tc : T.card = 2) (ne : R ≠ T)
    (h : report (base G) R = report (base G) T) :
    ∃ M U V : Word k, M ⊆ U ∧ M ⊆ V ∧ M ≠ U ∧ M ≠ V ∧ U ≠ V ∧
      R = {M,U} ∧ T = {M,V} := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp rc
  obtain ⟨c,d,cd,rfl⟩ := Finset.card_eq_two.mp tc
  have orient {x y : Word k} (neq : x ≠ y) (hxy : x ⊆ y ∨ y ⊆ x) :
      ∃ m u : Word k, m ⊆ u ∧ m ≠ u ∧ ({x,y} : Finset (Word k)) = {m,u} := by
    rcases hxy with hsub | hsub
    · exact ⟨x,y,hsub,neq,rfl⟩
    · exact ⟨y,x,hsub,neq.symm,Finset.pair_comm _ _⟩
  obtain ⟨M,U,mu,mne,rmu⟩ := orient ab (pairNested h ne)
  obtain ⟨N,V,nv,nne,rnv⟩ := orient cd (pairNested h.symm ne.symm)
  rw [rmu, rnv] at h ne
  have eq : M = N := by
    ext i
    have hz := zeroOneTest h i
    have hu : i ∈ M → i ∈ U := fun hm => mu hm
    have hv : i ∈ N → i ∈ V := fun hm => nv hm
    tauto
  subst N
  exact ⟨M,U,V,mu,nv,mne,nne,fun e => ne (by rw [e]),rmu,rnv⟩

theorem outsideIntersection {G : Graph k} {M U V : Word k}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (mu : M ⊆ U) (mv : M ⊆ V) (uv : U ≠ V)
    (h : report (base G) {M,U} = report (base G) {M,V}) :
    ∀ i, i ∈ U → i ∈ V → i ∈ M := by
  classical
  have diff : ∃ j, (j ∈ U ∧ j ∉ V) ∨ (j ∈ V ∧ j ∉ U) := by
    by_contra hn
    apply uv
    ext j
    have no := fun hj => hn ⟨j, hj⟩
    tauto
  obtain ⟨j, diff⟩ := diff
  intro i iu iv
  by_contra im
  have ne : i ≠ j := by
    intro e
    subst j
    tauto
  have jm : j ∉ M := by
    intro hj
    have ju := mu hj
    have jv := mv hj
    tauto
  by_cases adj : j ∈ G i
  · have ht := singleTest h loopless symm adj
    tauto
  · have ht := bothTest h loopless symm ne adj
    tauto

theorem closedOnDifference {G : Graph k} {M U V : Word k}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (uv : ∀ i, i ∈ U → i ∈ V → i ∈ M)
    (h : report (base G) {M,U} = report (base G) {M,V}) {i : Fin k} (hi : i ∈ U \ M) :
    closed G i = U := by
  classical
  obtain ⟨iu, im⟩ := Finset.mem_sdiff.mp hi
  have iv : i ∉ V := fun hv => im (uv i iu hv)
  ext j
  by_cases eq : j = i
  · subst j
    simp [closed, iu]
  · simp only [closed, Finset.mem_insert, eq, false_or]
    constructor
    · intro adj
      by_contra ju
      have ht := singleTest h loopless symm adj
      tauto
    · intro ju
      by_contra adj
      have htest := bothTest h loopless symm (fun h => eq h.symm) adj
      tauto

theorem differenceNonempty {M U : Word k} (mu : M ⊆ U) (ne : M ≠ U) :
    (U \ M).Nonempty := by
  classical
  by_contra hn
  apply ne
  ext i
  have hu : i ∈ M → i ∈ U := fun h => mu h
  have no : ¬ (i ∈ U ∧ i ∉ M) := fun h => hn ⟨i, Finset.mem_sdiff.mpr h⟩
  tauto

theorem classAndExternal {G : Graph k} {M U V : Word k}
    (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (mu : M ⊆ U) (mv : M ⊆ V) (mne : M ≠ U) (nv : M ≠ V)
    (same : ∀ i, i ∈ U → i ∈ V → i ∈ M)
    (hU : ∀ i ∈ U \ M, closed G i = U)
    (hV : ∀ i ∈ V \ M, closed G i = V) :
    U \ M ∈ classes G ∧ ext G (U \ M) = M := by
  classical
  obtain ⟨a, ha⟩ := differenceNonempty mu mne
  obtain ⟨b, hb⟩ := differenceNonempty mv nv
  have hbparts := Finset.mem_sdiff.mp hb
  have notUB : b ∉ U := fun hu => hbparts.2 (same b hu hbparts.1)
  constructor
  · have eq : cls G a = U \ M := by
      ext i
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and, hU a ha]
      constructor
      · intro he
        have iu : i ∈ U := by rw [he]; simp [closed]
        refine Finset.mem_sdiff.mpr ⟨iu, ?_⟩
        intro im
        have iv : i ∈ V := mv im
        rw [← hV b hb] at iv
        have ine : i ≠ b := by
          intro eq
          exact hbparts.2 (eq ▸ im)
        have edgeFromB : i ∈ G b := by simpa [closed, ine] using iv
        have edgeFromI := (symm _ _).1 edgeFromB
        apply notUB
        rw [he]
        exact Finset.mem_insert_of_mem edgeFromI
      · intro hi
        exact (hU i hi).symm
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, eq⟩
  · ext i
    simp only [ext, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨j, hj, ij⟩, hi⟩
      have iu : i ∈ U := by rw [← hU j (Finset.mem_sdiff.mpr hj)]; exact Finset.mem_insert_of_mem ij
      by_contra im
      exact hi ⟨iu, im⟩
    · intro im
      have iu : i ∈ U := mu im
      refine ⟨⟨a, Finset.mem_sdiff.mp ha, ?_⟩, fun h => h.2 im⟩
      have ine : i ≠ a := by
        intro eq
        exact (Finset.mem_sdiff.mp ha).2 (eq ▸ im)
      rw [← hU a ha] at iu
      simpa [closed, ine] using iu

theorem forward {G : Graph k} {R T : Finset (Word k)}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (rc : R.card = 2) (tc : T.card = 2) (ne : R ≠ T)
    (h : report (base G) R = report (base G) T) :
    ∃ A ∈ classes G, ∃ B ∈ classes G,
      A ≠ B ∧ ext G A = ext G B ∧ R = row G A ∧ T = row G B := by
  classical
  obtain ⟨M,U,V,mu,mv,mne,nne,uv,rfl,rfl⟩ := nestedDescription rc tc ne h
  have same := outsideIntersection loopless symm mu mv uv h
  have hU (i : Fin k) (hi : i ∈ U \ M) :=
    closedOnDifference loopless symm same h hi
  have hV (i : Fin k) (hi : i ∈ V \ M) :=
    closedOnDifference loopless symm (fun i iv iu => same i iu iv) h.symm hi
  obtain ⟨cu, eu⟩ := classAndExternal symm mu mv mne nne same hU hV
  obtain ⟨cv, ev⟩ := classAndExternal symm mv mu nne mne (fun i iv iu => same i iu iv) hV hU
  have unite {X : Word k} (mx : M ⊆ X) : M ∪ (X \ M) = X := by
    ext i
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have incl : i ∈ M → i ∈ X := fun hm => mx hm
    tauto
  refine ⟨U \ M, cu, V \ M, cv, ?_, eu.trans ev.symm, ?_, ?_⟩
  · intro e
    apply uv
    rw [← unite mu, ← unite mv, e]
  · simp only [row, eu, unite mu]
  · simp only [row, ev, unite mv]

theorem classGeometry {G : Graph k} {A : Word k} (hA : A ∈ classes G) :
    ∀ i ∈ A, closed G i = ext G A ∪ A := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hA
  have same {i j : Fin k} (hi : i ∈ A) (hj : j ∈ A) :
      closed G i = closed G j := by
    rw [← ha] at hi hj
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi.symm.trans hj
  intro i hi
  ext j
  simp only [Finset.mem_union, ext, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · intro hj
    by_cases jA : j ∈ A
    · exact Or.inr jA
    · left
      have ne : j ≠ i := fun h => jA (h.symm ▸ hi)
      have edge : j ∈ G i := by simpa [closed, ne] using hj
      exact ⟨⟨i, hi, edge⟩, jA⟩
  · rintro (⟨⟨q, hq, hqj⟩, _⟩ | hj)
    · rw [same hi hq]
      exact Finset.mem_insert_of_mem hqj
    · rw [same hi hj]
      exact Finset.mem_insert_self _ _

theorem lowerSingle {G : Graph k} {A : Word k}
    (geo : ∀ i ∈ A, closed G i = ext G A ∪ A)
    {i j : Fin k} (ne : i ≠ j) (ij : j ∈ G i)
    (upper : (ext G A ∪ A) ∩ ({i,j} : Word k) = {i}) :
    (ext G A) ∩ ({i,j} : Word k) = {i} := by
  rw [singlePair _ ne] at upper ⊢
  refine ⟨?_, fun h => upper.2 (Finset.mem_union_left _ h)⟩
  classical
  by_contra hn
  have hi : i ∈ A := (Finset.mem_union.mp upper.1).resolve_left hn
  apply upper.2
  rw [← geo i hi]
  exact Finset.mem_insert_of_mem ij

theorem lowerBoth {G : Graph k} {A : Word k}
    (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (geo : ∀ i ∈ A, closed G i = ext G A ∪ A)
    {i j : Fin k} (ne : i ≠ j) (ij : j ∉ G i)
    (upper : (ext G A ∪ A) ∩ ({i,j} : Word k) = {i,j}) :
    (ext G A) ∩ ({i,j} : Word k) = {i,j} := by
  rw [bothPair] at upper ⊢
  classical
  constructor
  · by_contra hn
    have hi : i ∈ A := (Finset.mem_union.mp upper.1).resolve_left hn
    have hj := upper.2
    rw [← geo i hi] at hj
    exact ij (by simpa [closed, ne.symm] using hj)
  · by_contra hn
    have hj : j ∈ A := (Finset.mem_union.mp upper.2).resolve_left hn
    have hi := upper.1
    rw [← geo j hj] at hi
    exact ij ((symm _ _).2 (by simpa [closed, ne] using hi))

theorem rowReport {G : Graph k} {A : Word k}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (ha : A ∈ classes G) :
    report (base G) (row G A) = report (base G) {ext G A} := by
  classical
  have geo := classGeometry ha
  apply Finset.ext
  rintro ⟨S, X⟩
  simp only [memReport]
  apply and_congr_right
  intro hm
  have spec := (memBase G S X).1 hm
  have lone : Occurs ({ext G A} : Finset (Word k)) S X ↔ (ext G A) ∩ S = X := by
    simp [Occurs]
  rw [row, obsPair, lone]
  refine ⟨?_, Or.inl⟩
  rintro (same | upper)
  · exact same
  rcases spec.2.2 with rfl | ⟨twice, discr⟩
  · rw [← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_left] at upper ⊢
    intro i hi hs
    exact upper (Finset.mem_union_left _ hi) hs
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp twice
  rcases discr with ⟨hasEdge, once⟩ | ⟨noEdge, rfl⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp once
    have hx : x ∈ ({i,j} : Word k) := spec.2.1 (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact lowerSingle geo ne ((pairEdge loopless symm i j).1 hasEdge) upper
    · have hxj : x = j := Finset.mem_singleton.mp h
      subst x
      rw [Finset.pair_comm i j] at upper ⊢
      have adj := (pairEdge loopless symm i j).1 hasEdge
      exact lowerSingle geo ne.symm ((symm _ _).1 adj) upper
  · have nonadj : j ∉ G i := fun e => noEdge ((pairEdge loopless symm i j).2 e)
    exact lowerBoth symm geo ne nonadj upper

theorem backward {G : Graph k} {R T : Finset (Word k)}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (h : ∃ A ∈ classes G, ∃ B ∈ classes G,
      A ≠ B ∧ ext G A = ext G B ∧ R = row G A ∧ T = row G B) :
    report (base G) R = report (base G) T := by
  obtain ⟨A,ha,B,hb,_,e,rfl,rfl⟩ := h
  rw [rowReport loopless symm ha, rowReport loopless symm hb, e]

theorem characterize {G : Graph k} {R T : Finset (Word k)}
    (loopless : ∀ i, i ∉ G i) (symm : ∀ i j, j ∈ G i ↔ i ∈ G j)
    (rc : R.card = 2) (tc : T.card = 2) (ne : R ≠ T) :
    (report (base G) R = report (base G) T ↔
      ∃ A ∈ classes G, ∃ B ∈ classes G,
        A ≠ B ∧ ext G A = ext G B ∧ R = row G A ∧ T = row G B) :=
  ⟨forward loopless symm rc tc ne, backward loopless symm⟩

end PEqualNP.Outside.L_lib_2061

theorem PEqualNP.Outside.L_lib_2061 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k : Nat,
  let W := Finset (Fin k)
  ∀ G : Fin k → W, (∀ i, i ∉ G i) → (∀ i j, j ∈ G i ↔ i ∈ G j) →
  let pins := (Finset.univ : Finset (W × W)).filter (fun z =>
    (z.1.card = 1 ∨ z.1.card = 2) ∧ z.2 ⊆ z.1)
  let edge := fun (e : W) => ∃ i ∈ e, ∃ j ∈ e, j ∈ G i
  let base := pins.filter (fun z => z.2 = ∅ ∨ (z.1.card = 2 ∧
    ((edge z.1 ∧ z.2.card = 1) ∨ (¬ edge z.1 ∧ z.2 = z.1))))
  let report := fun (P : Finset (W × W)) (R : Finset W) =>
    P.filter (fun z => ∃ w ∈ R, w ∩ z.1 = z.2)
  let cls := fun (i : Fin k) =>
    Finset.univ.filter (fun j => insert i (G i) = insert j (G j))
  let classes := Finset.univ.image cls
  let ext := fun (A : W) => A.biUnion G \ A
  let row := fun (A : W) => ({ext A, ext A ∪ A} : Finset W)
  ∀ R T : Finset W, R.card = 2 → T.card = 2 → R ≠ T →
    (report base R = report base T ↔
      ∃ A ∈ classes, ∃ B ∈ classes, A ≠ B ∧ ext A = ext B ∧ R = row A ∧ T = row B)) := by
  dsimp only
  intro k G loopless symm R T rc tc ne
  have h := PEqualNP.Outside.L_lib_2061.characterize loopless symm rc tc ne
  unfold PEqualNP.Outside.L_lib_2061.report PEqualNP.Outside.L_lib_2061.base
    PEqualNP.Outside.L_lib_2061.pins PEqualNP.Outside.L_lib_2061.edge
    PEqualNP.Outside.L_lib_2061.Occurs PEqualNP.Outside.L_lib_2061.classes
    PEqualNP.Outside.L_lib_2061.cls PEqualNP.Outside.L_lib_2061.closed
    PEqualNP.Outside.L_lib_2061.row PEqualNP.Outside.L_lib_2061.ext at h
  convert h using 1 <;> congr! 10
  all_goals
    first
    | simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union]
      done
    | apply Finset.ext
      intro w
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Finset.ext_iff,
        Finset.mem_sdiff, Finset.mem_union]
    | apply congrArg (fun eq : DecidableEq (Fin k) => @Finset.instSDiff (Fin k) eq)
      exact Subsingleton.elim _ _

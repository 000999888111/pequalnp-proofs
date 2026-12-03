import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3134_aux

abbrev Node (n k : Nat) := Fin n ⊕ (Fin 3 ⊕ (Fin k × Fin 5))

def orig {n k : Nat} (v : Fin n) : Node n k := .inl v
def pal {n k : Nat} (v : Fin 3) : Node n k := .inr (.inl v)
def block {n k : Nat} (i : Fin k) (v : Fin 5) : Node n k := .inr (.inr (i,v))

def localPairs {n k : Nat} (a b : Fin k → Fin n) (i : Fin k) :
    List (Node n k × Node n k) :=
  [(orig (a i), block i 0), (orig (b i), block i 0),
   (block i 1, pal 1), (block i 2, pal 0),
   (block i 3, block i 0), (block i 3, block i 1), (block i 3, pal 1),
   (block i 4, block i 0), (block i 4, block i 2), (block i 4, pal 0)]

def edge {n k : Nat} (a b : Fin k → Fin n) (u v : Node n k) : Prop :=
  (∃ c d : Fin 3, c ≠ d ∧ u = pal c ∧ v = pal d) ∨
  (∃ z : Fin n, u = orig z ∧ v = pal 2) ∨
  (∃ i, (u,v) ∈ localPairs a b i) ∨
  (∃ i j : Fin k, i ≠ j ∧ u = block i 1 ∧ v = block j 2)

def value (s : Bool) : Fin 3 := if s then 1 else 0

def colors (x y : Bool) : Fin 5 → Fin 3 :=
  ![if x = y then value (!x) else 2,
    if x = y then 0 else 2,
    if x = y then 1 else 2,
    if x = y then 2 else 0,
    if x = y then 2 else 1]

def paint {n k : Nat} (a b : Fin k → Fin n) (s : Fin n → Bool) : Node n k → Fin 3
  | .inl v => value (s v)
  | .inr (.inl c) => c
  | .inr (.inr (i,t)) => colors (s (a i)) (s (b i)) t

theorem paints {n k : Nat} (a b : Fin k → Fin n) (s : Fin n → Bool)
    (one : ∀ i j, s (a i) ≠ s (b i) → s (a j) ≠ s (b j) → i = j) :
    ∀ u v, edge a b u v → paint a b s u ≠ paint a b s v := by
  intro u v h
  rcases h with ⟨c,d,h,rfl,rfl⟩ | ⟨z,rfl,rfl⟩ | ⟨i,hi⟩ | ⟨i,j,ij,rfl,rfl⟩
  · exact h
  · change value (s z) ≠ 2
    cases s z <;> decide
  · simp only [localPairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
      simp only [orig, block, pal, paint] <;> cases s (a i) <;> cases s (b i) <;> decide
  · change colors _ _ 1 ≠ colors _ _ 2
    have h := one i j
    revert h
    cases s (a i) <;> cases s (b i) <;> cases s (a j) <;> cases s (b j) <;> intro h <;>
      first | decide | exact (ij (h (by decide) (by decide))).elim

theorem forced (p q r x y z l w u v : Fin 3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hx : x ≠ r) (hy : y ≠ r) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hl : l ≠ q) (hw : w ≠ p)
    (hu : u ≠ z ∧ u ≠ l ∧ u ≠ q) (hv : v ≠ z ∧ v ≠ w ∧ v ≠ p) :
    l = r ∧ w = r := by
  have exhaust (a b c d : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      d = a ∨ d = b ∨ d = c := by
    revert a b c d
    decide
  have hz : z = r := (exhaust x y r z hxy hx hy).resolve_left (Ne.symm hxz)
    |>.resolve_left (Ne.symm hyz)
  subst z
  constructor
  · rcases exhaust p q r l hpq hpr hqr with e|e|e
    · subst l
      rcases exhaust p q r u hpq hpr hqr with h|h|h <;> tauto
    · contradiction
    · exact e
  · rcases exhaust p q r w hpq hpr hqr with e|e|e
    · contradiction
    · subst w
      rcases exhaust p q r v hpq hpr hqr with h|h|h <;> tauto
    · exact e

theorem uniqueDiff {n k : Nat} (a b : Fin k → Fin n) (c : Node n k → Fin 3)
    (hc : ∀ u v, edge a b u v → c u ≠ c v) :
    ∀ i j, c (orig (a i)) ≠ c (orig (b i)) → c (orig (a j)) ≠ c (orig (b j)) → i = j := by
  have hp (x y : Fin 3) (h : x ≠ y) : c (pal x) ≠ c (pal y) :=
    hc _ _ (Or.inl ⟨x,y,h,rfl,rfl⟩)
  have ho (x : Fin n) : c (orig x) ≠ c (pal 2) := hc _ _ (Or.inr (Or.inl ⟨x,rfl,rfl⟩))
  have mark (i : Fin k) (hi : c (orig (a i)) ≠ c (orig (b i))) :
      c (block i 1) = c (pal 2) ∧ c (block i 2) = c (pal 2) := by
    have hh (u v : Node n k) (h : (u,v) ∈ localPairs a b i) : c u ≠ c v :=
      hc _ _ (Or.inr (Or.inr (Or.inl ⟨i,h⟩)))
    apply forced (c (pal 0)) (c (pal 1)) (c (pal 2)) _ _ (c (block i 0)) _ _
      (c (block i 3)) (c (block i 4)) (hp _ _ (by decide)) (hp _ _ (by decide))
      (hp _ _ (by decide)) (ho (a i)) (ho (b i)) hi
    all_goals repeat' apply And.intro
    all_goals apply hh; simp [localPairs]
  intro i j hi hj
  by_contra hij
  have ne := hc _ _ (Or.inr (Or.inr (Or.inr ⟨i,j,hij,rfl,rfl⟩)))
  exact ne ((mark i hi).1.trans (mark j hj).2.symm)

noncomputable def addr {n k : Nat} : Node n k → Fin (n + 64*(k+1))
  | .inl v => v.castAdd _
  | .inr t => ⟨n + (Fintype.equivFin _ t).val, by
      have h := (Fintype.equivFin _ t).isLt
      simp at h
      omega⟩

theorem addr_inj {n k : Nat} : Function.Injective (@addr n k) := by
  intro x y h
  have e := congrArg Fin.val h
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (Fin.ext e)
    | inr y =>
      change x.val = n + _ at e
      have := x.isLt
      omega
  | inr x =>
    cases y with
    | inl y =>
      change n + _ = y.val at e
      have := y.isLt
      omega
    | inr y =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin _).injective
      apply Fin.ext
      exact Nat.add_left_cancel e

theorem construction {n k : Nat} (a b : Fin k → Fin n)
    (side : ∀ i : Fin k, ∃ s : Fin n → Bool, s (a i) ≠ s (b i) ∧
      ∀ j, j ≠ i → s (a j) = s (b j)) :
    ∃ g : Fin (n + 64*(k+1)) → Fin (n + 64*(k+1)) → Bool, (∀ v, g v v = false) ∧
      (∀ u v, g u v = g v u) ∧ (∀ j, g (addr (orig (a j))) (addr (orig (b j))) = false) ∧
      ∀ x : Fin k → Bool,
        (∃ c : Fin (n + 64*(k+1)) → Fin 3, (∀ u v, g u v = true → c u ≠ c v) ∧
          ∀ j, x j = false → c (addr (orig (a j))) ≠ c (addr (orig (b j)))) ↔
          ((Finset.univ : Finset (Fin k)).filter (fun j => x j = false)).card ≤ 1 := by
  classical
  let g := fun (u v : Fin (n + 64*(k+1))) => decide (∃ x y : Node n k,
    addr x = u ∧ addr y = v ∧ (edge a b x y ∨ edge a b y x))
  have canPaint (s : Fin n → Bool)
      (one : ∀ i j, s (a i) ≠ s (b i) → s (a j) ≠ s (b j) → i = j) :
      ∃ c : Fin (n + 64*(k+1)) → Fin 3, (∀ u v, g u v = true → c u ≠ c v) ∧
        ∀ v : Fin n, c (addr (orig v : Node n k)) = value (s v) := by
    let c := Function.extend (@addr n k) (paint a b s) (fun _ => 0)
    have h (z : Node n k) : c (addr z) = paint a b s z := addr_inj.extend_apply _ _ z
    refine ⟨c, ?_, fun v => h (orig v)⟩
    intro u v huv
    obtain ⟨x,y,rfl,rfl,he⟩ := of_decide_eq_true huv
    rw [h,h]
    rcases he with he|he
    · exact paints a b s one _ _ he
    · exact (paints a b s one _ _ he).symm
  obtain ⟨c,hc,co⟩ := canPaint (fun _ => false) (by simp)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro v
    cases h : g v v
    · rfl
    · exact (hc v v h rfl).elim
  · intro u v
    apply Bool.eq_iff_iff.mpr
    simp only [g, decide_eq_true_eq]
    constructor <;> rintro ⟨x,y,hx,hy,he⟩ <;> exact ⟨y,x,hy,hx,he.symm⟩
  · intro j
    cases h : g (addr (orig (a j))) (addr (orig (b j)))
    · rfl
    · exact (hc _ _ h ((co _).trans (co _).symm)).elim
  · intro x
    constructor
    · rintro ⟨c,proper,ok⟩
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have h (u v : Node n k) (he : edge a b u v) : c (addr u) ≠ c (addr v) :=
        proper _ _ (decide_eq_true ⟨u,v,rfl,rfl,Or.inl he⟩)
      exact uniqueDiff a b (c ∘ addr) h i j (ok i (Finset.mem_filter.mp hi).2)
        (ok j (Finset.mem_filter.mp hj).2)
    · intro h
      by_cases ex : ∃ i, x i = false
      · obtain ⟨i,hi⟩ := ex
        obtain ⟨s,hs,others⟩ := side i
        have only (j) (hj : s (a j) ≠ s (b j)) : j = i := by
          by_contra hn
          exact hj (others _ hn)
        obtain ⟨col,good,ag⟩ := canPaint s
          (fun j l hj hl => (only j hj).trans (only l hl).symm)
        refine ⟨col,good,?_⟩
        intro j hj
        have eq : j = i := Finset.card_le_one.mp h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
          _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
        subst j
        rw [ag,ag]
        revert hs
        cases s (a i) <;> cases s (b i) <;> decide
      · exact ⟨c,hc,fun j hj => (ex ⟨j,hj⟩).elim⟩

end PEqualNP.Outside.L_lib_3134_aux

theorem PEqualNP.Outside.L_lib_3134 :
∀ n k : ℕ, ∀ a b : Fin k → Fin n, (∀ j, a j < b j) →
  (∀ i j, a i = a j → b i = b j → i = j) →
  let V := Fin (n + 64*(k+1))
  let emb := fun v : Fin n => (Fin.castAdd (64*(k+1)) v : V)
  (∀ i : Fin k, ∃ side : Fin n → Bool, side (a i) ≠ side (b i) ∧
    ∀ j, j ≠ i → side (a j) = side (b j)) ↔
  ∃ g : V → V → Bool, (∀ v, g v v = false) ∧
    (∀ u v, g u v = g v u) ∧ (∀ j, g (emb (a j)) (emb (b j)) = false) ∧
    ∀ x : Fin k → Bool,
      (∃ col : V → Fin 3, (∀ u v, g u v = true → col u ≠ col v) ∧
        ∀ j, x j = false → col (emb (a j)) ≠ col (emb (b j))) ↔
      ((Finset.univ : Finset (Fin k)).filter (fun j => x j = false)).card ≤ 1 := by
  classical
  intro n k a b _ _
  dsimp only
  constructor
  · exact PEqualNP.Outside.L_lib_3134_aux.construction a b
  · rintro ⟨g,_,_,_,hg⟩ i
    let x := fun j : Fin k => decide (j ≠ i)
    have sm : ((Finset.univ : Finset (Fin k)).filter (fun j => x j = false)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      simp [x] at hu hv
      exact hu.trans hv.symm
    obtain ⟨c,hc,hi⟩ := (hg x).mpr sm
    let color := fun z : Fin n => c (z.castAdd (64*(k+1)))
    have diff : color (a i) ≠ color (b i) := hi i (by simp [x])
    refine ⟨fun z => decide (color z = color (a i)), by simp [diff.symm], ?_⟩
    intro j hj
    have eq : color (a j) = color (b j) := by
      by_contra hd
      let y := fun l : Fin k => decide (l ≠ i ∧ l ≠ j)
      have h := (hg y).mp ⟨c,hc,by
        intro l hl
        by_cases e : l = i
        · subst l
          exact diff
        · have : l = j := by simpa [y,e] using hl
          subst l
          exact hd⟩
      exact hj (Finset.card_le_one.mp h j (by simp [y]) i (by simp [y]))
    simp only [eq]

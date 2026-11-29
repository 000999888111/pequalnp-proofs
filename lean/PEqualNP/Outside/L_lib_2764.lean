import Mathlib

namespace PEqualNP.Outside.L_lib_2764_aux

abbrev Color := Fin 3
abbrev Lit (W : Type) := Option W × Bool
abbrev Nodes (W I : Type) := Fin 3 ⊕ ((W × Bool) ⊕ (I × Bool))

def col (b : Bool) : Color := if b then 1 else 0

def flip (s b : Bool) := if s then !b else b

def readLit {W} (a : W → Bool) (l : Lit W) : Bool :=
  flip l.2 (l.1.elim false a)

def pin {W I} (l : Lit W) : Nodes W I :=
  match l.1 with
  | none => Sum.inl (col l.2)
  | some v => Sum.inr (Sum.inl (v,l.2))

def aux {W I} (i : I) (s : Bool) : Nodes W I := Sum.inr (Sum.inr (i,s))

abbrev Tri (x y z p q : Color) := x ≠ p ∧ y ≠ q ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z

theorem tri_sound : ∀ x y z p q : Color, Tri x y z p q → x = y → z = x := by decide

theorem tri_complete : ∀ x y z : Color, (x = y → z = x) → ∃ p q, Tri x y z p q := by decide

abbrev Rule (W : Type) := Lit W × Lit W × Lit W

def Models {W I} (R : I → Rule W) (a : W → Bool) := ∀ i,
  readLit a (R i).1 = readLit a (R i).2.1 → readLit a (R i).2.2 = readLit a (R i).1

def Frame {W I} (R : I → Rule W) (c : Nodes W I → Color) : Prop :=
  (∀ i j : Color, i ≠ j → c (.inl i) ≠ c (.inl j)) ∧
  (∀ v : W, ∀ s : Bool, c (pin (some v,s)) ≠ c (.inl 2)) ∧
  (∀ v : W, c (pin (some v,false)) ≠ c (pin (some v,true))) ∧
  ∀ i : I, Tri (c (pin (R i).1)) (c (pin (R i).2.1)) (c (pin (R i).2.2))
    (c (aux i false)) (c (aux i true))

def graph {W I} (R : I → Rule W) : SimpleGraph (Nodes W I) where
  Adj x y := x ≠ y ∧ ∀ c, Frame R c → c x ≠ c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun c hc => (h.2 c hc).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem frame_of_proper {W I} {R : I → Rule W} {c : Nodes W I → Color}
    (ex : ∃ d, Frame R d) (hc : ∀ x y, (graph R).Adj x y → c x ≠ c y) : Frame R c := by
  have transfer (x y : Nodes W I) (h : ∀ d, Frame R d → d x ≠ d y) : c x ≠ c y := by
    obtain ⟨d, hd⟩ := ex
    exact hc x y ⟨fun eq => h d hd (congrArg d eq), h⟩
  refine ⟨fun i j hij => transfer _ _ (fun _ h => h.1 i j hij),
    fun v s => transfer _ _ (fun _ h => h.2.1 v s),
    fun v => transfer _ _ (fun _ h => h.2.2.1 v), ?_⟩
  intro i
  exact ⟨transfer _ _ (fun _ h => (h.2.2.2 i).1),
    transfer _ _ (fun _ h => (h.2.2.2 i).2.1),
    transfer _ _ (fun _ h => (h.2.2.2 i).2.2.1),
    transfer _ _ (fun _ h => (h.2.2.2 i).2.2.2.1),
    transfer _ _ (fun _ h => (h.2.2.2 i).2.2.2.2)⟩

theorem extend {W I} {R : I → Rule W} {a : W → Bool} (h : Models R a) :
    ∃ c, Frame R c ∧ (∀ j, c (.inl j) = j) ∧ ∀ l, c (pin l) = col (readLit a l) := by
  classical
  have inj : Function.Injective col := by decide
  have ht (i : I) := tri_complete (col (readLit a (R i).1)) (col (readLit a (R i).2.1))
    (col (readLit a (R i).2.2)) (fun eq => congrArg col (h i (inj eq)))
  choose p q hpq using ht
  let c : Nodes W I → Color := Sum.elim id (Sum.elim (fun v => col (flip v.2 (a v.1)))
    (fun i => if i.2 then q i.1 else p i.1))
  have lit (l : Lit W) : c (pin l) = col (readLit a l) := by
    rcases l with ⟨_ | v, b⟩
    · cases b <;> rfl
    · rfl
  refine ⟨c, ⟨fun _ _ h => h, ?_, ?_, ?_⟩, fun _ => rfl, lit⟩
  · intro v s
    rw [lit]
    change col _ ≠ 2
    cases readLit a (some v,s) <;> decide
  · intro v
    rw [lit,lit]
    change col (a v) ≠ col (!(a v))
    cases a v <;> decide
  · intro i
    rw [lit, lit, lit]
    exact hpq i

theorem color_decode : ∀ f t b x y : Color, f ≠ t → f ≠ b → t ≠ b →
    x ≠ b → y ≠ b → x ≠ y →
    x = (if x = t then t else f) ∧ y = (if x = t then f else t) := by decide

theorem extractModel {W I} {R : I → Rule W} {c : Nodes W I → Color} (hc : Frame R c) :
    ∃ a, Models R a ∧ ∀ l, c (pin l) = c (.inl (col (readLit a l))) := by
  classical
  let a (v : W) := decide (c (pin (some v,false)) = c (.inl 1))
  have lit (l : Lit W) : c (pin l) = c (.inl (col (readLit a l))) := by
    rcases l with ⟨_ | v, s⟩
    · cases s <;> rfl
    · have h := color_decode _ _ _ _ _ (hc.1 0 1 (by decide)) (hc.1 0 2 (by decide))
          (hc.1 1 2 (by decide)) (hc.2.1 v false) (hc.2.1 v true) (hc.2.2.1 v)
      by_cases eq : c (pin (some v,false)) = c (.inl 1)
      · simp only [eq, ite_true] at h
        cases s
        · simp [readLit, flip, col, a, eq]
        · simpa [readLit, flip, col, a, eq] using h.2
      · simp only [eq, ite_false] at h
        cases s
        · simpa [readLit, flip, col, a, eq] using h.1
        · simpa [readLit, flip, col, a, eq] using h.2
  have inj : Function.Injective (fun b => c (.inl (col b))) := by
    intro x y h
    by_contra hn
    exact hc.1 _ _ (fun eq => hn ((show Function.Injective col by decide) eq)) h
  refine ⟨a, ?_, lit⟩
  intro i eq
  apply inj
  dsimp only
  rw [← lit, ← lit]
  exact tri_sound _ _ _ _ _ (hc.2.2.2 i) (by rw [lit,lit,eq])

def higher (x y p : Bool) : Bool := if x = y then p else y

theorem maj_rule : ∀ x y p z : Bool, z = higher x y p ↔
    ((!x) = y → z = !x) ∧ (y = p → z = y) ∧ (p = (!x) → z = p) := by decide

def word (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => word f j + 2^j * (f j).toNat

theorem word_bound (f : ℕ → Bool) (j : ℕ) : word f j < 2^j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih => cases eq : f j <;> simp [word, eq, pow_succ] <;> omega

theorem word_compare (f g : ℕ → Bool) (j : ℕ) :
    decide (word f (j+1) < word g (j+1)) =
    higher (f j) (g j) (decide (word f j < word g j)) := by
  have hf := word_bound f j
  have hg := word_bound g j
  cases e : f j <;> cases d : g j <;> simp [word, higher, e, d] <;> omega

theorem word_bits (r j : ℕ) : word r.testBit j = r % 2^j := by
  induction j with
  | zero => exact (Nat.mod_one _).symm
  | succ j ih => rw [word, ih, Nat.toNat_testBit, Nat.mod_pow_succ]

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Wire (n k : ℕ) := (Fin n × Fin k) ⊕ (Pair n × Fin (k+1))
abbrev Index (n k : ℕ) := (Pair n × Fin k) × Fin 3

def stage {n k} (p : Pair n) (j : Fin (k+1)) : Lit (Wire n k) :=
  if j.val = 0 then (none,false) else (some (.inr (p,j)),false)

def rules {n k} (i : Index n k) : Rule (Wire n k) :=
  let p := i.1.1
  let j := i.1.2
  let x : Lit (Wire n k) := (some (.inl (p.1,j)),true)
  let y : Lit (Wire n k) := (some (.inl (p.2,j)),false)
  let z := stage p j.castSucc
  let out := stage p j.succ
  if i.2 = 0 then (x,y,out) else if i.2 = 1 then (y,z,out) else (z,x,out)

theorem models_iff {n k} (a : Wire n k → Bool) :
    Models rules a ↔ ∀ (p : Pair n) (j : Fin k),
    readLit a (stage p j.succ) = higher (a (.inl (p.1,j))) (a (.inl (p.2,j)))
      (readLit a (stage p j.castSucc)) := by
  constructor
  · intro h p j
    apply (maj_rule _ _ _ _).2
    exact ⟨h ((p,j),0), h ((p,j),1), h ((p,j),2)⟩
  · intro h ⟨⟨p,j⟩,i⟩
    have hm := (maj_rule _ _ _ _).1 (h p j)
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2

def wordsModel {n k} (f : Fin n → ℕ → Bool) : Wire n k → Bool :=
  Sum.elim (fun v => f v.1 v.2) (fun v => decide (word (f v.1.1) v.2 < word (f v.1.2) v.2))

theorem words_stage {n k} (f : Fin n → ℕ → Bool) (p : Pair n) (j : Fin (k+1)) :
    readLit (wordsModel f) (stage p j) = decide (word (f p.1) j < word (f p.2) j) := by
  by_cases h : j.val = 0
  · simp [stage, h, word, readLit, flip]
  · simp [stage, h, readLit, flip, wordsModel]

theorem words_valid {n k} (f : Fin n → ℕ → Bool) :
    Models rules (wordsModel (k:=k) f) := by
  apply (models_iff _).2
  intro p j
  rw [words_stage, words_stage]
  exact word_compare _ _ _

def row {n k} (a : Wire n k → Bool) (v : Fin n) (j : ℕ) :=
  if h : j < k then a (.inl (v,⟨j,h⟩)) else false

theorem model_stage {n k} (a : Wire n k → Bool) (h : Models rules a) (p : Pair n)
    (j : Fin (k+1)) :
    readLit a (stage p j) = decide (word (row a p.1) j < word (row a p.2) j) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    rw [(models_iff _).1 h, ih]
    exact (by simpa [row] using (word_compare (row a p.1) (row a p.2) j.val).symm)

theorem sort_injective {T : Type} [Fintype T] (f : T → ℕ) (hf : Function.Injective f) :
    ∃ e : T ≃ Fin (Fintype.card T), ∀ x y, f x < f y → e x < e y := by
  let : LinearOrder T := LinearOrder.lift' f hf
  let e := (Fintype.orderIsoFinOfCardEq T rfl).symm
  exact ⟨e.toEquiv, fun _ _ h => e.strictMono h⟩

theorem ranks {n} (f : Fin n → ℕ) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, f x < f y → e x < e y := by
  let g (x : Fin n) := f x * n + x.val
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    simpa [g, Nat.mod_eq_of_lt] using congrArg (fun x => x % n) h
  obtain ⟨e, he⟩ := sort_injective g hg
  refine ⟨e.trans (finCongr (Fintype.card_fin n)), fun i j h => ?_⟩
  apply he
  have h' := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  have hi := i.isLt
  dsimp [g]
  rw [Nat.succ_mul] at h'
  omega

abbrev Arc (n : ℕ) := {p : Pair n // p.1 ≠ p.2}

def port {n k} (e : Arc n) : Nodes (Wire n k) (Index n k) :=
  pin (stage e.val (Fin.last k))

theorem port_pin {n k} (hk : 0 < k) (e : Arc n) :
    port (k:=k) e = Sum.inr (Sum.inl (Sum.inr (e.val,Fin.last k),false)) := by
  simp [port, stage, Fin.last, Nat.ne_of_gt hk, pin]

theorem port_injective {n k} (hk : 0 < k) : Function.Injective (port (n:=n) (k:=k)) := by
  intro i j eq
  simpa [port_pin hk, Subtype.ext_iff] using eq

theorem bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    Fintype.card (Nodes (Wire n k) (Index n k)) ≤ 2048*n*n*k := by
  simp [Nodes, Wire, Index, Pair, Fintype.card_prod, Fintype.card_sum]
  have h1 : 1 ≤ n := by omega
  have h2 : n ≤ n*n := by nlinarith
  have h3 := Nat.mul_le_mul_right k h2
  have h4 := Nat.mul_le_mul_left (n*n) hk
  have h5 : 0 < n*n*k := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hk
  nlinarith

theorem solve {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, m ≤ 2048*n*n*(Nat.log2 n+1) ∧
      ∃ (G : SimpleGraph (Fin m)) (root : Fin m) (ports : Arc n → Fin m),
        Function.Injective ports ∧ (∀ e, ports e ≠ root ∧ ¬ G.Adj root (ports e)) ∧
        ∀ active : Arc n → Bool,
          (∃ c : Fin m → Color, (∀ i j, G.Adj i j → c i ≠ c j) ∧
            ∀ e, active e = true → c (ports e) ≠ c root) ↔
          ∃ rank : Fin n ≃ Fin n, ∀ e, active e = true → rank e.val.1 < rank e.val.2 := by
  classical
  let k := n.log2+1
  have hk : 0 < k := Nat.succ_pos _
  let N := Nodes (Wire n k) (Index n k)
  let E : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  let R : Index n k → Rule (Wire n k) := rules
  let G := graph R
  let root : N := Sum.inl 0
  let portN : Arc n → N := port
  refine ⟨_, bound hn hk, G.comap E.symm, E root, fun e => E (portN e),
    E.injective.comp (port_injective hk), ?_, ?_⟩
  · intro e
    constructor
    · apply E.injective.ne
      simp [portN, port_pin hk, root]
    · obtain ⟨d, hd, ha, hl⟩ := extend (words_valid (k:=k) (fun (_ : Fin n) _ => false))
      intro adj
      have adj' : G.Adj root (portN e) := by simpa [SimpleGraph.comap] using adj
      apply adj'.2 d hd
      change d (.inl 0) = d (pin (stage e.val (Fin.last k)))
      rw [ha, hl, words_stage]
      simp [col]
  · intro active
    constructor
    · rintro ⟨c,hc,hactive⟩
      let d : N → Color := fun x => c (E x)
      obtain ⟨w, hw, -, -⟩ := extend (words_valid (k:=k) (fun (_ : Fin n) _ => false))
      have hd : Frame R d := frame_of_proper ⟨w,hw⟩ (fun x y h =>
        hc (E x) (E y) (by simpa [SimpleGraph.comap] using h))
      obtain ⟨a, hmodel, hl⟩ := extractModel hd
      obtain ⟨rank,hr⟩ := ranks (fun v => word (row a v) k)
      refine ⟨rank, fun e he => hr _ _ ?_⟩
      have hdif : d (pin (stage e.val (Fin.last k))) ≠ d (.inl 0) := hactive e he
      rw [hl, model_stage a hmodel] at hdif
      by_contra h
      exact hdif (by simp [Fin.last, h, col])
    · rintro ⟨rank, hr⟩
      let f (v : Fin n) := (rank v).val.testBit
      obtain ⟨d,hd,ha,hl⟩ := extend (words_valid (k:=k) f)
      refine ⟨fun i => d (E.symm i), fun i j h => h.2 d hd, fun e he => ?_⟩
      simp only [Equiv.symm_apply_apply]
      change d (pin (stage e.val (Fin.last k))) ≠ d (.inl 0)
      rw [hl, ha, words_stage]
      have small (v : Fin n) : (rank v).val < 2^k :=
        lt_trans (rank v).isLt Nat.lt_log2_self
      have good : (rank e.val.1).val < (rank e.val.2).val := hr e he
      simp [f, Fin.last, word_bits, Nat.mod_eq_of_lt (small _), good, col]

end PEqualNP.Outside.L_lib_2764_aux

theorem PEqualNP.Outside.L_lib_2764 : (∀ n : ℕ, 2 ≤ n →
  let V := Fin n
  let A := { e : V × V // e.1 ≠ e.2 }
  ∃ m : ℕ, m ≤ 2048*n*n*(Nat.log2 n+1) ∧
    ∃ (G : SimpleGraph (Fin m)) (root : Fin m) (port : A → Fin m),
      Function.Injective port ∧ (∀ e, port e ≠ root ∧ ¬ G.Adj root (port e)) ∧
      ∀ active : A → Bool,
        (∃ c : Fin m → Fin 3, (∀ i j, G.Adj i j → c i ≠ c j) ∧
          ∀ e, active e = true → c (port e) ≠ c root) ↔
        ∃ rank : V ≃ V, ∀ e : A, active e = true → rank e.val.1 < rank e.val.2) := by
  exact fun _ hn => PEqualNP.Outside.L_lib_2764_aux.solve hn

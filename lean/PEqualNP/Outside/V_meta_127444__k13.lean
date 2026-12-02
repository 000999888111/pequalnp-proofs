import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127444__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)


def w0 : Nat := 0xaaaa0000aaaa
def w1 : Nat := 0xcccc0000cccc
def w2 : Nat := 0xf0f00000f0f0
def w3 : Nat := 0xff000000ff00
def w4 : Nat := 0xfff00000fff0
def w5 : Nat := 0xa000a000a000a
def w6 : Nat := 0xc0c0c000c0c0c
def w7 : Nat := 0xccccc000ccccc
def w8 : Nat := 0x4400cc004400cc
def w9 : Nat := 0x77000000770000
def w10 : Nat := 0x88888800888888
def w11 : Nat := 0x88aaaa0088aaaa
def w12 : Nat := 0x88cccc0088cccc
def w13 : Nat := 0xa000a000a000a0
def w14 : Nat := 0xa0aaaa00a0aaaa
def w15 : Nat := 0xaa000000aa0000
def w16 : Nat := 0xaa00aa00aa00aa
def w17 : Nat := 0xaa22aa00aa22aa
def w18 : Nat := 0xaaaaaa00aaaaaa
def w19 : Nat := 0xaaccee00aaccee
def w20 : Nat := 0xc000c000c000c0
def w21 : Nat := 0xc000cc00c000cc
def w22 : Nat := 0xc0c0c000c0c0c0
def w23 : Nat := 0xc0cccc00c0cccc
def w24 : Nat := 0xcc00cc00cc00cc
def w25 : Nat := 0xcccccc00cccccc
def w26 : Nat := 0xf0000000f00000
def w27 : Nat := 0xf000c000f000c0
def w28 : Nat := 0xf000f000f000f0
def w29 : Nat := 0xf030f000f030f0
def w30 : Nat := 0xf0ccfc00f0ccfc
def w31 : Nat := 0xf0f0f000f0f0f0
def w32 : Nat := 0xf3000000f30000
def w33 : Nat := 0xfa00fa00fa00fa
def w34 : Nat := 0xfc00fc00fc00fc
def w35 : Nat := 0xff000000ff0000
def w36 : Nat := 0xff00cc00ff00cc
def w37 : Nat := 0xffcccc00ffcccc
def w38 : Nat := 0x30f0000030f0000
def w39 : Nat := 0x4040c0c04040c0c
def w40 : Nat := 0x404cccc0404cccc
def w41 : Nat := 0x707000007070000
def w42 : Nat := 0x808080808080808
def w43 : Nat := 0x808888808088888
def w44 : Nat := 0x808aaaa0808aaaa
def w45 : Nat := 0x808cccc0808cccc
def w46 : Nat := 0x888088808880888
def w47 : Nat := 0x8aa08aa08aa08aa
def w48 : Nat := 0x8aa88aa08aa88aa
def w49 : Nat := 0x8aaaaaa08aaaaaa
def w50 : Nat := 0x8cc08cc08cc08cc
def w51 : Nat := 0xa000a000a000a00
def w52 : Nat := 0xa0a00000a0a0000
def w53 : Nat := 0xa0a0a0a0a0a0a0a
def w54 : Nat := 0xa0aaaaa0a0aaaaa
def w55 : Nat := 0xaaa00000aaa0000
def w56 : Nat := 0xaaa00a00aaa00a0
def w57 : Nat := 0xaaa00aa0aaa00aa
def w58 : Nat := 0xaaa08880aaa0888
def w59 : Nat := 0xaaa08aa0aaa08aa
def w60 : Nat := 0xaaa0aaa0aaa0aaa
def w61 : Nat := 0xaff00000aff0000
def w62 : Nat := 0xc000c000c000c00
def w63 : Nat := 0xc00cc000c00cc00
def w64 : Nat := 0xc00ff000c00ff00
def w65 : Nat := 0xc0c00000c0c0000
def w66 : Nat := 0xc0c0c0c0c0c0c0c
def w67 : Nat := 0xc0ccccc0c0ccccc
def w68 : Nat := 0xc8c0c8c0c8c0c8c
def w69 : Nat := 0xcae0cae0cae0cae
def w70 : Nat := 0xccc00000ccc0000
def w71 : Nat := 0xccc00cc0ccc00cc
def w72 : Nat := 0xccc0ccc0ccc0ccc
def w73 : Nat := 0xccccccc0ccccccc
def w74 : Nat := 0xcfc0cfc0cfc0cfc
def w75 : Nat := 0xcff00000cff0000
def w76 : Nat := 0xcff0c0c0cff0c0c
def w77 : Nat := 0xf0000000f000000
def w78 : Nat := 0xf000c000f000c00
def w79 : Nat := 0xf000f000f000f00
def w80 : Nat := 0xf00ff000f00ff00
def w81 : Nat := 0xf0300000f030000
def w82 : Nat := 0xf0f00000f0f0000
def w83 : Nat := 0xf0f000a0f0f000a
def w84 : Nat := 0xf0f0c0c0f0f0c0c
def w85 : Nat := 0xfaf00000faf0000
def w86 : Nat := 0xfaf00aa0faf00aa
def w87 : Nat := 0xfaf0cae0faf0cae
def w88 : Nat := 0xfcf00cc0fcf00cc
def w89 : Nat := 0xff00cc00ff00cc0
def w90 : Nat := 0xff00ff00ff00ff0
def w91 : Nat := 0xfff00000fff0000
def w92 : Nat := 0xfff00f00fff00f0
def w93 : Nat := 0xfff0ccc0fff0ccc
def w94 : Nat := 0x2222222222222222
def w95 : Nat := 0x22a222a222a222a2
def w96 : Nat := 0x22aa000022aa0000
def w97 : Nat := 0x22aa22aa22aa22aa
def w98 : Nat := 0x2a2a22222a2a2222
def w99 : Nat := 0x2a2a2a2a2a2a2a2a
def w100 : Nat := 0x2aaa22aa2aaa22aa
def w101 : Nat := 0x3030303030303030
def w102 : Nat := 0x30f0000030f00000
def w103 : Nat := 0x30f030f030f030f0
def w104 : Nat := 0x3232323232323232
def w105 : Nat := 0x3300330033003300
def w106 : Nat := 0x3330333033303330
def w107 : Nat := 0x3333000033330000
def w108 : Nat := 0x333f0000333f0000
def w109 : Nat := 0x33bb000033bb0000
def w110 : Nat := 0x33bb00aa33bb00aa
def w111 : Nat := 0x33f3000033f30000
def w112 : Nat := 0x33f300f033f300f0
def w113 : Nat := 0x33f3cccc33f3cccc
def w114 : Nat := 0x33ff000033ff0000
def w115 : Nat := 0x3b3b00003b3b0000
def w116 : Nat := 0x3f0033003f003300
def w117 : Nat := 0x3f003f003f003f00
def w118 : Nat := 0x3f3f00003f3f0000
def w119 : Nat := 0x4040c0c04040c0c0
def w120 : Nat := 0x4400cc004400cc00
def w121 : Nat := 0x4444444444444444
def w122 : Nat := 0x4444cccc4444cccc
def w123 : Nat := 0x44cc44cc44cc44cc
def w124 : Nat := 0x44cccccc44cccccc
def w125 : Nat := 0x4c4c00004c4c0000
def w126 : Nat := 0x4c4c44444c4c4444
def w127 : Nat := 0x4c4c4c4c4c4c4c4c
def w128 : Nat := 0x4c4ccccc4c4ccccc
def w129 : Nat := 0x4ccc4ccc4ccc4ccc
def w130 : Nat := 0x5050505050505050
def w131 : Nat := 0x5050707050507070
def w132 : Nat := 0x5050f0f05050f0f0
def w133 : Nat := 0x50f050f050f050f0
def w134 : Nat := 0x5500550055005500
def w135 : Nat := 0x55005f0055005f00
def w136 : Nat := 0x5500770055007700
def w137 : Nat := 0x5500ff005500ff00
def w138 : Nat := 0x5550555055505550
def w139 : Nat := 0x5550777055507770
def w140 : Nat := 0x5550fff05550fff0
def w141 : Nat := 0x55ff000055ff0000
def w142 : Nat := 0x5a5a5a5a5a5a5a5a
def w143 : Nat := 0x5d005d005d005d00
def w144 : Nat := 0x5d5d00005d5d0000
def w145 : Nat := 0x5f0055005f005500
def w146 : Nat := 0x5f005f005f005f00
def w147 : Nat := 0x5f5f00005f5f0000
def w148 : Nat := 0x5f5f4c4c5f5f4c4c
def w149 : Nat := 0x5fff00005fff0000
def w150 : Nat := 0x7070000070700000
def w151 : Nat := 0x7070707070707070
def w152 : Nat := 0x7700000077000000
def w153 : Nat := 0x7700770077007700
def w154 : Nat := 0x7733000077330000
def w155 : Nat := 0x7770777077707770
def w156 : Nat := 0x7777000077770000
def w157 : Nat := 0x8080808080808080
def w158 : Nat := 0x8080888880808888
def w159 : Nat := 0x8080cccc8080cccc
def w160 : Nat := 0x8080f0f08080f0f0
def w161 : Nat := 0x8800880088008800
def w162 : Nat := 0x8800aaaa8800aaaa
def w163 : Nat := 0x8800cccc8800cccc
def w164 : Nat := 0x8800ff008800ff00
def w165 : Nat := 0x8880888088808880
def w166 : Nat := 0x8888000088880000
def w167 : Nat := 0x8888888888888888
def w168 : Nat := 0x8888aaaa8888aaaa
def w169 : Nat := 0x88a088a088a088a0
def w170 : Nat := 0x88a888a888a888a8
def w171 : Nat := 0x88aa88aa88aa88aa
def w172 : Nat := 0x88cc00cc88cc00cc
def w173 : Nat := 0x88f888f888f888f8
def w174 : Nat := 0x88ff000088ff0000
def w175 : Nat := 0x88ff888888ff8888
def w176 : Nat := 0x8a8a8a8a8a8a8a8a
def w177 : Nat := 0x8c0c8c0c8c0c8c0c
def w178 : Nat := 0x8c8c0c0c8c8c0c0c
def w179 : Nat := 0x8f8f00008f8f0000
def w180 : Nat := 0x8f8f88888f8f8888
def w181 : Nat := 0xa000a000a000a000
def w182 : Nat := 0xa0a0a0a0a0a0a0a0
def w183 : Nat := 0xa0a0a2a2a0a0a2a2
def w184 : Nat := 0xa0a0aaaaa0a0aaaa
def w185 : Nat := 0xa0a0ececa0a0ecec
def w186 : Nat := 0xa0a0ffa0a0a0ffa0
def w187 : Nat := 0xa0aaa0aaa0aaa0aa
def w188 : Nat := 0xa2a20000a2a20000
def w189 : Nat := 0xa2a22222a2a22222
def w190 : Nat := 0xa2a2a2a2a2a2a2a2
def w191 : Nat := 0xa8a0a8a0a8a0a8a0
def w192 : Nat := 0xa8a0aaaaa8a0aaaa
def w193 : Nat := 0xa8a8a8a8a8a8a8a8
def w194 : Nat := 0xaa000000aa000000
def w195 : Nat := 0xaa00aa00aa00aa00
def w196 : Nat := 0xaa00aaaaaa00aaaa
def w197 : Nat := 0xaa0aaa0aaa0aaa0a
def w198 : Nat := 0xaa220000aa220000
def w199 : Nat := 0xaa222222aa222222
def w200 : Nat := 0xaa22aa22aa22aa22
def w201 : Nat := 0xaaa00000aaa00000
def w202 : Nat := 0xaaa08880aaa08880
def w203 : Nat := 0xaaa0a0a0aaa0a0a0
def w204 : Nat := 0xaaa0a8a0aaa0a8a0
def w205 : Nat := 0xaaa0aaa0aaa0aaa0
def w206 : Nat := 0xaaa2a0a0aaa2a0a0
def w207 : Nat := 0xaaa2a2a2aaa2a2a2
def w208 : Nat := 0xaaaa0000aaaa0000
def w209 : Nat := 0xaaaa00a0aaaa00a0
def w210 : Nat := 0xaaaa00aaaaaa00aa
def w211 : Nat := 0xaaaa2222aaaa2222
def w212 : Nat := 0xaaaa8888aaaa8888
def w213 : Nat := 0xaaaaa0a0aaaaa0a0
def w214 : Nat := 0xaaaaaaaaaaaaaaaa
def w215 : Nat := 0xaaaf888caaaf888c
def w216 : Nat := 0xaaee00ccaaee00cc
def w217 : Nat := 0xaafa00f0aafa00f0
def w218 : Nat := 0xaafa88f8aafa88f8
def w219 : Nat := 0xaeae0c0caeae0c0c
def w220 : Nat := 0xaf0f0000af0f0000
def w221 : Nat := 0xafafa0a0afafa0a0
def w222 : Nat := 0xb0b03030b0b03030
def w223 : Nat := 0xb0b0b0b0b0b0b0b0
def w224 : Nat := 0xb3a0b3a0b3a0b3a0
def w225 : Nat := 0xb3b30000b3b30000
def w226 : Nat := 0xb3b3a0a0b3b3a0a0
def w227 : Nat := 0xbb003300bb003300
def w228 : Nat := 0xbb330000bb330000
def w229 : Nat := 0xc000cc00c000cc00
def w230 : Nat := 0xc000ccccc000cccc
def w231 : Nat := 0xc000f0f0c000f0f0
def w232 : Nat := 0xc000ff00c000ff00
def w233 : Nat := 0xc0c0c0c0c0c0c0c0
def w234 : Nat := 0xc0c0ccccc0c0cccc
def w235 : Nat := 0xc0ccc0ccc0ccc0cc
def w236 : Nat := 0xc0ccccccc0cccccc
def w237 : Nat := 0xc0f0c0f0c0f0c0f0
def w238 : Nat := 0xc4c4c4c4c4c4c4c4
def w239 : Nat := 0xc8c0c8c0c8c0c8c0
def w240 : Nat := 0xc8c8c0c0c8c8c0c0
def w241 : Nat := 0xc8c8c8c8c8c8c8c8
def w242 : Nat := 0xcc000000cc000000
def w243 : Nat := 0xcc00cc00cc00cc00
def w244 : Nat := 0xcc00cccccc00cccc
def w245 : Nat := 0xcc00ff00cc00ff00
def w246 : Nat := 0xcc08cc08cc08cc08
def w247 : Nat := 0xcc0c0000cc0c0000
def w248 : Nat := 0xcc0c0c0ccc0c0c0c
def w249 : Nat := 0xcc0ccc00cc0ccc00
def w250 : Nat := 0xcc0ccc0ccc0ccc0c
def w251 : Nat := 0xcc0ccccccc0ccccc
def w252 : Nat := 0xcc440000cc440000
def w253 : Nat := 0xcc444444cc444444
def w254 : Nat := 0xcc44cc44cc44cc44
def w255 : Nat := 0xcc4ccc4ccc4ccc4c
def w256 : Nat := 0xcc80cc80cc80cc80
def w257 : Nat := 0xcc88cc00cc88cc00
def w258 : Nat := 0xccaaccaaccaaccaa
def w259 : Nat := 0xccc00000ccc00000
def w260 : Nat := 0xccc0c0c0ccc0c0c0
def w261 : Nat := 0xccc0ccc0ccc0ccc0
def w262 : Nat := 0xccc0fff0ccc0fff0
def w263 : Nat := 0xccc4ccc4ccc4ccc4
def w264 : Nat := 0xcccc0000cccc0000
def w265 : Nat := 0xcccccccccccccccc
def w266 : Nat := 0xccf0ccf0ccf0ccf0
def w267 : Nat := 0xcf00cf00cf00cf00
def w268 : Nat := 0xcf0f0000cf0f0000
def w269 : Nat := 0xcf0fcc00cf0fcc00
def w270 : Nat := 0xcfcccfcccfcccfcc
def w271 : Nat := 0xd0d0d0d0d0d0d0d0
def w272 : Nat := 0xdcdcdcdcdcdcdcdc
def w273 : Nat := 0xdd00dd00dd00dd00
def w274 : Nat := 0xdd550000dd550000
def w275 : Nat := 0xddd0ddd0ddd0ddd0
def w276 : Nat := 0xe0e0e0e0e0e0e0e0
def w277 : Nat := 0xeaeac0c0eaeac0c0
def w278 : Nat := 0xec00ec00ec00ec00
def w279 : Nat := 0xeca0eca0eca0eca0
def w280 : Nat := 0xecececececececec
def w281 : Nat := 0xee00ee00ee00ee00
def w282 : Nat := 0xeeaacc00eeaacc00
def w283 : Nat := 0xeecceecceecceecc
def w284 : Nat := 0xeeeeeeeeeeeeeeee
def w285 : Nat := 0xf000f000f000f000
def w286 : Nat := 0xf000f0f0f000f0f0
def w287 : Nat := 0xf000f300f000f300
def w288 : Nat := 0xf000faaaf000faaa
def w289 : Nat := 0xf000fcccf000fccc
def w290 : Nat := 0xf000ff00f000ff00
def w291 : Nat := 0xf0303030f0303030
def w292 : Nat := 0xf030f030f030f030
def w293 : Nat := 0xf050f050f050f050
def w294 : Nat := 0xf0f00000f0f00000
def w295 : Nat := 0xf0f000f0f0f000f0
def w296 : Nat := 0xf0f0c0c0f0f0c0c0
def w297 : Nat := 0xf0f0f0f0f0f0f0f0
def w298 : Nat := 0xf0f0fafaf0f0fafa
def w299 : Nat := 0xf0f0fcfcf0f0fcfc
def w300 : Nat := 0xf0f0fff0f0f0fff0
def w301 : Nat := 0xf0faf0faf0faf0fa
def w302 : Nat := 0xf0fafafaf0fafafa
def w303 : Nat := 0xf0fcf0fcf0fcf0fc
def w304 : Nat := 0xf0fcfcfcf0fcfcfc
def w305 : Nat := 0xf0ff0000f0ff0000
def w306 : Nat := 0xf0fff0f0f0fff0f0
def w307 : Nat := 0xf222f222f222f222
def w308 : Nat := 0xf2f2f2f2f2f2f2f2
def w309 : Nat := 0xf2faf2faf2faf2fa
def w310 : Nat := 0xf3000000f3000000
def w311 : Nat := 0xf3003300f3003300
def w312 : Nat := 0xf300f300f300f300
def w313 : Nat := 0xf3330000f3330000
def w314 : Nat := 0xf333f000f333f000
def w315 : Nat := 0xf3f0f3f0f3f0f3f0
def w316 : Nat := 0xf3f30000f3f30000
def w317 : Nat := 0xf3f3c0c0f3f3c0c0
def w318 : Nat := 0xf3f3f0f0f3f3f0f0
def w319 : Nat := 0xf3ff0000f3ff0000
def w320 : Nat := 0xf3fff0f0f3fff0f0
def w321 : Nat := 0xf400fc00f400fc00
def w322 : Nat := 0xf4f4fcfcf4f4fcfc
def w323 : Nat := 0xf500f500f500f500
def w324 : Nat := 0xf5f0fff0f5f0fff0
def w325 : Nat := 0xf5f50000f5f50000
def w326 : Nat := 0xf7f0f7f0f7f0f7f0
def w327 : Nat := 0xf7f70000f7f70000
def w328 : Nat := 0xf7f7f0f0f7f7f0f0
def w329 : Nat := 0xf800f800f800f800
def w330 : Nat := 0xf888f888f888f888
def w331 : Nat := 0xf8f0fff0f8f0fff0
def w332 : Nat := 0xf8f80000f8f80000
def w333 : Nat := 0xf8f88888f8f88888
def w334 : Nat := 0xf8f8f8f8f8f8f8f8
def w335 : Nat := 0xf8faf8faf8faf8fa
def w336 : Nat := 0xfa00f000fa00f000
def w337 : Nat := 0xfa00fa00fa00fa00
def w338 : Nat := 0xfaaac888faaac888
def w339 : Nat := 0xfaaaf000faaaf000
def w340 : Nat := 0xfaaaf888faaaf888
def w341 : Nat := 0xfaaafaaafaaafaaa
def w342 : Nat := 0xfaf00000faf00000
def w343 : Nat := 0xfaf0faf0faf0faf0
def w344 : Nat := 0xfafaf0f0fafaf0f0
def w345 : Nat := 0xfafaf8f8fafaf8f8
def w346 : Nat := 0xfafafafafafafafa
def w347 : Nat := 0xfc00fc00fc00fc00
def w348 : Nat := 0xfc54fc54fc54fc54
def w349 : Nat := 0xfcccfcccfcccfccc
def w350 : Nat := 0xfcf00000fcf00000
def w351 : Nat := 0xfcf0cc00fcf0cc00
def w352 : Nat := 0xfcf0fcf0fcf0fcf0
def w353 : Nat := 0xfcf0fcfcfcf0fcfc
def w354 : Nat := 0xfcfcccccfcfccccc
def w355 : Nat := 0xfcfcfcfcfcfcfcfc
def w356 : Nat := 0xff000000ff000000
def w357 : Nat := 0xff003300ff003300
def w358 : Nat := 0xff005500ff005500
def w359 : Nat := 0xff00cc00ff00cc00
def w360 : Nat := 0xff00ff00ff00ff00
def w361 : Nat := 0xff0a0000ff0a0000
def w362 : Nat := 0xff0aff0aff0aff0a
def w363 : Nat := 0xff0c0000ff0c0000
def w364 : Nat := 0xff0c0c0cff0c0c0c
def w365 : Nat := 0xff0cff0cff0cff0c
def w366 : Nat := 0xff0f0000ff0f0000
def w367 : Nat := 0xff0fcc0cff0fcc0c
def w368 : Nat := 0xff0fff00ff0fff00
def w369 : Nat := 0xff0fff0cff0fff0c
def w370 : Nat := 0xff30ff30ff30ff30
def w371 : Nat := 0xff330000ff330000
def w372 : Nat := 0xff3f0000ff3f0000
def w373 : Nat := 0xff44ffccff44ffcc
def w374 : Nat := 0xff550000ff550000
def w375 : Nat := 0xff55cc44ff55cc44
def w376 : Nat := 0xff55f050ff55f050
def w377 : Nat := 0xff5f0000ff5f0000
def w378 : Nat := 0xff770000ff770000
def w379 : Nat := 0xff77ff00ff77ff00
def w380 : Nat := 0xff880000ff880000
def w381 : Nat := 0xff888888ff888888
def w382 : Nat := 0xff88ff88ff88ff88
def w383 : Nat := 0xffa00000ffa00000
def w384 : Nat := 0xffa0a0a0ffa0a0a0
def w385 : Nat := 0xffa0eca0ffa0eca0
def w386 : Nat := 0xffa0ffa0ffa0ffa0
def w387 : Nat := 0xffaaff00ffaaff00
def w388 : Nat := 0xffaaff88ffaaff88
def w389 : Nat := 0xffc0c0c0ffc0c0c0
def w390 : Nat := 0xffc0ffc0ffc0ffc0
def w391 : Nat := 0xffc0ffccffc0ffcc
def w392 : Nat := 0xffccffccffccffcc
def w393 : Nat := 0xfff00000fff00000
def w394 : Nat := 0xfff000f0fff000f0
def w395 : Nat := 0xfff03330fff03330
def w396 : Nat := 0xfff05550fff05550
def w397 : Nat := 0xfff0ccc0fff0ccc0
def w398 : Nat := 0xfff0f0f0fff0f0f0
def w399 : Nat := 0xfff0fcf0fff0fcf0
def w400 : Nat := 0xfff0ff00fff0ff00
def w401 : Nat := 0xfff0fff0fff0fff0
def w402 : Nat := 0xfff30000fff30000
def w403 : Nat := 0xfff3f0f0fff3f0f0
def w404 : Nat := 0xfff3ff00fff3ff00
def w405 : Nat := 0xfff50000fff50000
def w406 : Nat := 0xffff0000ffff0000
def w407 : Nat := 0xffff00ccffff00cc
def w408 : Nat := 0xffffccccffffcccc
def w409 : Nat := 0xfffff000fffff000
def w410 : Nat := 0xfffff0f0fffff0f0
def w411 : Nat := 0xffffff00ffffff00

def n0_T : Nat := 0x1818181818181818
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,0x10]
def n0_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 0x41 0xfff n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_d2_0 : List (List Nat) := [[w53,w130,w265],[w99,w265,w297],[w104,w214,w297],[w167,w284,w297],[w193,w265,w297],[w214,w223,w265],[w214,w265,w308],[w214,w280,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
def n0_x2 := toC16 n0_d2
theorem n0_len2 : 8 = n0_d2.length := by decide +kernel
def n0_d3_0 : List (List Nat) := [[w53,w214,w265,w297],[w94,w214,w265,w297],[w101,w214,w265,w297],[w167,w214,w265,w297],[w182,w214,w265,w297],[w214,w265,w284,w297],[w214,w265,w297,w346]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3_0 : LevelN true n0_T 3 n0_d3_0 :=
  levelStep_fast (nl := 8) (nx := n0_x2) (hintWords 16 16 [0x2c39738d60]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_d3 : List (List Nat) := n0_d3_0
theorem n0_l3 : LevelN true n0_T 3 n0_d3 := n0_l3_0
def n0_x3 := toC16 n0_d3
theorem n0_len3 : 7 = n0_d3.length := by decide +kernel
def n0_d4_0 : List (List Nat) := [[w214,w265,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l4_0 : LevelN true n0_T 4 n0_d4_0 :=
  levelStep_fast (nl := 7) (nx := n0_x3) (hintWords 16 16 [0x27db90648153]) n0_cfg n0_l3 n0_len3 rfl (by decide +kernel)
def n0_d4 : List (List Nat) := n0_d4_0
theorem n0_l4 : LevelN true n0_T 4 n0_d4 := n0_l4_0
def n0_x4 := toC16 n0_d4
theorem n0_len4 : 1 = n0_d4.length := by decide +kernel
theorem n0_L : LowN true n0_R n0_T 5 :=
  lowSearch n0_B n0_l4 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_d1_0 : List (List Nat) := [[w214,w223],[0xeaeaeaeaeaeaeaea,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1_0 : LevelN true n1_T 1 n1_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_d1 : List (List Nat) := n1_d1_0
theorem n1_l1 : LevelN true n1_T 1 n1_d1 := n1_l1_0
def n1_x1 := toC16 n1_d1
theorem n1_len1 : 2 = n1_d1.length := by decide +kernel
def n1_d2_0 : List (List Nat) := [[w101,w214,w297],[w121,w214,w297],[w214,w233,w297],[w214,w284,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 :=
  levelStep_fast (nl := 2) (nx := n1_x1) (hintWords 2 64 [2]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
def n1_x2 := toC16 n1_d2
theorem n1_len2 : 4 = n1_d2.length := by decide +kernel
def n1_d3_0 : List (List Nat) := [[w214,w265,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 :=
  levelStep_fast (nl := 4) (nx := n1_x2) (hintWords 4 32 [0x27]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
def n1_x3 := toC16 n1_d3
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w265,w276],[w272,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w94,w265,w297],[w130,w265,w297],[w182,w265,w297],[w265,w284,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [1]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
theorem n3_len2 : 4 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w214,w265,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 4) (nx := n3_x2) (hintWords 4 32 [0x63]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)

def n5_T : Nat := 0x6e6e6e6e6e6e6e6e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20,0x40]
def n5_QM : List Nat := [1,0x10,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_d1_0 : List (List Nat) := [[w190,w265]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l1_0 : LevelN true n5_T 1 n5_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n5_cfg (LevelN_nil true n5_T 0) rfl rfl (by decide +kernel)
def n5_d1 : List (List Nat) := n5_d1_0
theorem n5_l1 : LevelN true n5_T 1 n5_d1 := n5_l1_0
def n5_x1 := toC16 n5_d1
theorem n5_len1 : 1 = n5_d1.length := by decide +kernel
def n5_d2_0 : List (List Nat) := [[w53,w214,w265],[w182,w214,w265]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 :=
  levelStep_fast (nl := 1) (nx := n5_x1) (hintWords 2 64 [1]) n5_cfg n5_l1 n5_len1 rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
def n5_x2 := toC16 n5_d2
theorem n5_len2 : 2 = n5_d2.length := by decide +kernel
def n5_d3_0 : List (List Nat) := [[w214,w265,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 :=
  levelStep_fast (nl := 2) (nx := n5_x2) (hintWords 4 32 [0xb1]) n5_cfg n5_l2 n5_len2 rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
def n5_x3 := toC16 n5_d3
theorem n5_len3 : 1 = n5_d3.length := by decide +kernel
theorem n5_L : LowN true n5_R n5_T 4 :=
  lowSearch n5_B n5_l3 (by decide +kernel)

def n9_T : Nat := 0x7aa07aa07aa07aa
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
theorem n9_s0 : SliceProp true n9_R n9_T (0xf0f0f0f0f0f0f0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n9_B n5_B n5_L (by decide +kernel)
def n9_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[3,0,1],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst h; exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400]
def n9_QM : List Nat := [1,4,0x10,0x40,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d4_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0x8b808b808b808b8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n10_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d3_0 : List (List Nat) := [[w28,w214,w265,w297],[w121,w265,w297,w360],[w167,w265,w297,w360],[w214,w265,w285,w297]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
theorem n10_len3 : 4 = n10_d3.length := by decide +kernel
def n10_d4_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 :=
  levelStep_fast (nl := 4) (nx := n10_x3) (hintWords 4 32 [0x36]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0xac80ac80ac80ac8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,0x40,0x80,0x200,0x800]
def n11_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d3_0 : List (List Nat) := [[w24,w214,w297,w360],[w214,w297,w360,w392]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
theorem n11_len3 : 2 = n11_d3.length := by decide +kernel
def n11_d4_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 :=
  levelStep_fast (nl := 2) (nx := n11_x3) (hintWords 4 32 [0x1b]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
def n11_x4 := toC16 n11_d4
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)

def n13_T : Nat := 0x18f818f818f818f8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
theorem n13_s0 : SliceProp true n13_R n13_T (0xff00ff00ff00ff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n13_B n0_B n0_L (by decide +kernel)
def n13_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst h; exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[0]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x800,0x1000]
def n13_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d5_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
def n13_x5 := toC16 n13_d5
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0x1ad81ad81ad81ad8
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
theorem n14_s0 : SliceProp true n14_R n14_T (0x3333333333333333,4,[3,2,0],false) :=
  mkSlice (w := 0) n14_B n3_B n3_L (by decide +kernel)
theorem n14_s1 : SliceProp true n14_R n14_T (0xff00ff00ff00ff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n14_B n1_B n1_L (by decide +kernel)
def n14_Z : List SliceD := [(0x3333333333333333,4,[3,2,0],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n14_s0
  · exact n14_s1
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(1,[(3,1,2)]),(0,[(0,0,2)]),(1,[(1,0,1)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[3,4,6,7,9,11,12],[0,1,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,0x10,0x40,0x80,0x200,0x800,0x1000]
def n14_QM : List Nat := [1,2,4,0x20,0x100,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w33,w104,w214,w297],[w33,w214,w241,w297],[w53,w265,w271,w360],[w60,w130,w265,w360],[w94,w214,w267,w297],[w94,w214,w281,w297],[0x3222322232223222,w214,w297,w360],[w104,w214,w297,w337],[w104,w214,w297,w360],[w142,w214,w265,w360],[w142,w265,w297,w360],[w214,w241,w297,w337],[w214,w265,0xce00ce00ce00ce00,w297],[w214,w265,0xdf00df00df00df00,w297],[w214,w265,0xef00ef00ef00ef00,w297],[w214,w265,w297,0xf200f200f200f200],[w214,w265,w297,w337],[w214,w265,w297,0xfe00fe00fe00fe00],[w214,0xcdcccdcccdcccdcc,w297,w360],[w214,0xcecccecccecccecc,w297,w360],[w214,w267,w270,w297],[w214,w270,w285,w297],[w214,0xeccceccceccceccc,w297,w360],[w214,w281,w283,w297],[w214,w283,w285,w297],[w214,0xefccefccefccefcc,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
theorem n14_len3 : 26 = n14_d3.length := by decide +kernel
def n14_d4_0 : List (List Nat) := [[0xee00ee00ee00ee,w214,w265,w284,w297],[w33,w214,w265,w297,w346],[0x202020202020202,w214,w265,w297,w360],[0x300030003000300,w214,w265,w297,w360],[0x500050005000500,w214,w265,w297,w360],[w51,w214,w265,w297,w360],[w53,w94,w265,w297,w360],[w53,w130,w214,w265,w360],[w53,w130,w265,w297,w360],[w53,w182,w265,w297,w360],[w53,w214,w265,w297,w360],[w53,w214,w265,w346,w360],[w53,w265,w284,w297,w360],[w60,w214,w265,w297,w360],[0xe0e0e0e0e0e0e0e,w214,w265,w297,w360],[w79,w130,w214,w265,w360],[w79,w214,w235,w297,w360],[w79,w214,w265,w285,w297],[w79,w214,w265,w346,w360],[w79,w214,w270,w297,w360],[0x1010101010101010,w214,w265,w297,w360],[0x1100110011001100,w214,w265,w297,w360],[0x2020202020202020,w214,w265,w297,w360],[0x2200220022002200,w214,w265,w297,w360],[w94,w101,w214,w297,w360],[w94,w105,w214,w297,w360],[w94,w214,w284,w297,w360],[w94,w265,w297,w346,w360],[0x3000300030003000,w214,w265,w297,w360],[w101,w214,w265,w267,w297],[w101,w214,w265,w297,w370],[w101,w214,w297,w355,w360],[w104,w214,w265,w297,w360],[w104,w214,w297,w346,w360],[w104,w214,w297,w360],[w105,w214,w265,w285,w297],[w123,w195,w214,w297,w360],[0x5000500050005000,w214,w265,w297,w360],[w130,w182,w214,w265,w360],[w130,w214,w265,w285,w360],[w130,w214,w265,w297,w360],[w130,w265,w297,w346,w360],[w133,w214,w265,w297,w360],[0x5454545454545454,w214,w265,w297,w360],[w134,w195,w214,w265,w297],[w146,w214,w265,w297,w360],[w171,w214,w265,w297,w360],[w176,w214,w265,w297,w360],[w181,w214,w265,w297,w360],[w182,w214,w265,w297,w360],[w182,w214,w265,w346,w360],[w182,w265,w297,w346,w360],[w187,w214,w265,w297,w360],[0xa0f0a0f0a0f0a0f0,w214,w265,w297,w360],[w193,w214,w265,w297,w360],[w195,w214,w265,w285,w297],[w195,w214,w283,w297,w360],[w214,0xaf00af00af00af00,w265,w297,w360],[w214,0xafaaafaaafaaafaa,w265,w297,w360],[w214,0xbabababababababa,w265,w297,w360],[w214,0xbbaabbaabbaabbaa,w265,w297,w360],[w214,w237,w265,w297,w360],[w214,w241,w297,w346,w360],[w214,w265,0xcececececececece,w297,w360],[w214,w265,w267,w297],[w214,w265,w267,w297,w360],[w214,w265,w270,w297,w360],[w214,w265,w271,w297,w360],[w214,w265,w272,w297,w360],[w214,w265,w273,w297,w360],[w214,w265,0xddccddccddccddcc,w297,w360],[w214,w265,w276,w297,w360],[w214,w265,w280,w297,w360],[w214,w265,w281,w284,w297],[w214,w265,w281,w297],[w214,w265,w281,w297,w360],[w214,w265,w283,w297,w360],[w214,w265,w285,w346,w360],[w214,w265,w297,w308,w360],[w214,w265,w297,w315,w360],[w214,w265,w297,w323,w360],[w214,w265,w297,0xf5f0f5f0f5f0f5f0,w360],[w214,w265,w297,w337],[w214,w265,w297,w337,w346],[w214,w265,w297,w337,w360],[w214,w265,w297,w341,w360],[w214,w265,w297,w343,w360],[w214,w265,w297,w346,w360],[w214,w265,w297,w347,w360],[w214,w265,w297,w349,w360],[w214,w265,w297,0xfefefefefefefefe,w360],[w214,w270,w297,w360],[w214,w283,w297,w360],[w265,w284,w297,w346,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 :=
  levelStep_fast (nl := 26) (nx := n14_x3) (hintWords 32 12 [0x40019b030331ec4,0xd8020d8d210020f,0x2c01538b309281,0x48405019a000822,0x7c16f060f07000,0x18f4a106478b82e,0xeac815810010c43,0x8803570485294a5,0xbb836702d66002d,0x5f17a3d8f41]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
theorem n14_len4 : 94 = n14_d4.length := by decide +kernel
def n14_d5_0 : List (List Nat) := [[w53,w214,w265,w297,w360],[w79,w214,w265,w297,w360],[w94,w214,w265,w297,w360],[w101,w214,w265,w297,w360],[w105,w214,w265,w297,w360],[w130,w214,w265,w297,w360],[w134,w214,w265,w297,w360],[w182,w214,w265,w297,w360],[w195,w214,w265,w297,w360],[w214,w265,w284,w297,w360],[w214,w265,w285,w297,w360],[w214,w265,w297,w346,w360],[w214,w265,w297,w355,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 94) (nx := n14_x4) (hintWords 128 9 [0xbba440088a01b8f,0xe1a4478c2558081,0x9c320c80742a00b,0x153004b810200016,0x200000081025c082,0x4b0204ec91150e00,0x3c006210001000,0x12b53504e1f,0x8d1d1810205222,0x423a00180009401e,0x8626aa20005a1b,0x15200001007c000,0x2b6eb001a9402eaf,0x155a386af58fc081,0xaaeac01b9800081,0x101e04081640593b,0x102d972c0072700,0x3e00040ac1ee5c33,0xbb8d80005477152,0x108c80810205930,0x63000002000000bd,0x1a29826800a80012,0x36360408603428cf,0x5f0005eada6ac9db,0x1025c0815205100,0x2f22e5c21c65c081,0x274c0300088017ae,0x1b16ac98a644828,0x622303c1404087,0x1bc000250094000,0x481]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
def n14_x5 := toC16 n14_d5
theorem n14_len5 : 13 = n14_d5.length := by decide +kernel
def n14_d6_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l6_0 : LevelN true n14_T 6 n14_d6_0 :=
  levelStep_fast (nl := 13) (nx := n14_x5) (hintWords 32 12 [0x6042e59a2d021e0,0x384305002048240]) n14_cfg n14_l5 n14_len5 rfl (by decide +kernel)
def n14_d6 : List (List Nat) := n14_d6_0
theorem n14_l6 : LevelN true n14_T 6 n14_d6 := n14_l6_0
def n14_x6 := toC16 n14_d6
theorem n14_len6 : 1 = n14_d6.length := by decide +kernel
theorem n14_L : LowN true n14_R n14_T 7 :=
  lowSearch n14_B n14_l6 (by decide +kernel)

def n16_T : Nat := 0x2acc2acc2acc2acc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
theorem n16_s0 : SliceProp true n16_R n16_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n3_B n3_L (by decide +kernel)
def n16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst h; exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,0x40,0x80,0x200,0x800,0x2000]
def n16_QM : List Nat := [1,2,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x88b088b088b088b0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x10,0x20,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 2047 5 11 2048 0x100200400801 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w28,w214,w265,w360],[w121,w265,w297,w360],[w167,w265,w297,w360],[w214,w265,w360,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
theorem n17_len3 : 4 = n17_d3.length := by decide +kernel
def n17_d4_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 4) (nx := n17_x3) (hintWords 4 32 [0x36]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n20_T : Nat := 0xacf4acf4acf4acf4
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
theorem n20_s0 : SliceProp true n20_R n20_T (0xcccccccccccccccc,5,[2,3,0],true) :=
  mkSlice (w := 2) n20_B n0_B n0_L (by decide +kernel)
def n20_Z : List SliceD := [(0xcccccccccccccccc,5,[2,3,0],true)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst h; exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,0x10,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,8,0x100,0x200,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d5_0 : List (List Nat) := [[w214,w265,w297,w360]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)

def n26_T : Nat := 0x7a3cc8007a3cc80
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false) :=
  mkSlice (w := 1) n26_B n14_B n14_L (by decide +kernel)
theorem n26_s1 : SliceProp true n26_R n26_T (0xff00ff00ff00ff00,5,[1,0,2,4],false) :=
  mkSlice (w := 8) n26_B n9_B n9_L (by decide +kernel)
theorem n26_s2 : SliceProp true n26_R n26_T (0xaa00aa00aa00aa00,4,[1,2,4],false) :=
  mkSlice (w := 9) n26_B n1_B n1_L (by decide +kernel)
theorem n26_s3 : SliceProp true n26_R n26_T (0xcccc0000cccc0000,5,[0,2,3],false) :=
  mkSlice (w := 18) n26_B n0_B n0_L (by decide +kernel)
theorem n26_s4 : SliceProp true n26_R n26_T (0xcccccccccccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n26_B n13_B n13_L (by decide +kernel)
theorem n26_s5 : SliceProp true n26_R n26_T (0xf000f000f000f00,4,[1,4,0],false) :=
  mkSlice (w := 8) n26_B n5_B n5_L (by decide +kernel)
theorem n26_s6 : SliceProp true n26_R n26_T (0xff00ff00ff00ff,5,[0,2,4,1],false) :=
  mkSlice (w := 0) n26_B n17_B n17_L (by decide +kernel)
theorem n26_s7 : SliceProp true n26_R n26_T (0xf0f0f0f0f0f0f0f,5,[3,4,0,1],false) :=
  mkSlice (w := 0) n26_B n16_B n16_L (by decide +kernel)
theorem n26_s8 : SliceProp true n26_R n26_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n26_B n11_B n11_L (by decide +kernel)
theorem n26_s9 : SliceProp true n26_R n26_T (0xa0a0a0a0a0a0a0a,4,[3,4,1],false) :=
  mkSlice (w := 1) n26_B n3_B n3_L (by decide +kernel)
theorem n26_s10 : SliceProp true n26_R n26_T (0x5555555555555555,5,[3,1,4,2],false) :=
  mkSlice (w := 0) n26_B n10_B n10_L (by decide +kernel)
theorem n26_s11 : SliceProp true n26_R n26_T (0xffff0000ffff0000,6,[3,1,2,0],true) :=
  mkSlice (w := 16) n26_B n20_B n20_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xcccc0000cccc0000,5,[0,2,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf000f000f000f00,4,[1,4,0],false),(0xff00ff00ff00ff,5,[0,2,4,1],false),(0xf0f0f0f0f0f0f0f,5,[3,4,0,1],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a,4,[3,4,1],false),(0x5555555555555555,5,[3,1,4,2],false),(0xffff0000ffff0000,6,[3,1,2,0],true)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
  · exact n26_s4
  · exact n26_s5
  · exact n26_s6
  · exact n26_s7
  · exact n26_s8
  · exact n26_s9
  · exact n26_s10
  · exact n26_s11
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(6,[]),(7,[]),(8,[]),(0,[(3,1,2),(0,0,1)]),(9,[]),(0,[(3,1,2),(2,3,4)]),(3,[(0,1,2)]),(10,[]),(0,[(0,2,3),(3,1,4)]),(11,[(3,0,2)]),(11,[(0,0,2)]),(9,[(0,0,2)]),(10,[(0,0,1)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,1)]),(5,[(0,1,2)]),(1,[(0,1,3)]),(9,[(2,0,1)]),(3,[(3,0,2)]),(4,[(2,0,1)]),(0,[(0,2,3)]),(3,[(2,0,1)]),(5,[(0,0,2)]),(11,[(1,0,2)]),(3,[(1,1,2),(0,0,3)]),(3,[(3,1,2)]),(11,[(2,0,2)]),(11,[(3,0,2),(2,1,4)]),(0,[(0,0,3),(2,2,4)]),(0,[(3,2,3)]),(4,[(2,1,2)]),(0,[(3,2,3),(1,1,4)]),(2,[(3,1,2)]),(4,[(1,1,2)]),(6,[(0,0,1)]),(4,[(2,0,2)]),(8,[(2,0,2)]),(3,[(1,0,1)]),(11,[(3,2,3),(1,0,4)]),(3,[(2,0,1),(1,2,3)]),(3,[(0,0,1)]),(4,[(0,0,1)]),(3,[(3,0,1)]),(6,[(3,0,1)]),(8,[(1,0,2)]),(9,[(1,0,1)]),(3,[(2,0,1),(2,2,3)]),(11,[(3,2,3),(2,0,4)]),(10,[(2,2,3)]),(10,[(0,2,3)]),(8,[(2,1,3)]),(0,[(3,0,2),(0,2,3)]),(0,[(1,0,2),(0,2,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(2,0,4),(3,0,2)]),(3,[(0,1,2),(2,0,3)]),(6,[(2,2,3)]),(6,[(1,2,3)]),(10,[(3,0,1)]),(9,[(3,0,2)]),(0,[(0,0,3),(0,2,3)]),(0,[(0,2,3),(0,0,4)]),(0,[(0,0,1)]),(4,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(4,[(1,0,1)]),(0,[(3,1,2)]),(3,[(0,0,2),(2,1,3)]),(0,[(3,1,2),(1,1,3)]),(4,[(0,1,2)]),(0,[(3,1,2),(2,0,4)]),(0,[(3,1,2),(2,0,1)]),(4,[(0,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2),(1,1,2)]),(0,[(3,0,3)]),(0,[(3,1,2),(1,3,4)]),(0,[(2,0,1),(0,2,4)]),(2,[(0,1,2)]),(2,[(0,1,2),(1,0,3)]),(3,[(0,0,2),(1,1,3)]),(5,[(2,1,2)]),(5,[(2,0,2)]),(5,[(2,0,2),(2,1,3)]),(4,[(3,0,2)]),(0,[(3,1,3)]),(4,[(3,1,2)]),(0,[(3,0,2)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(8,[(1,1,3)]),(0,[(0,0,2)]),(0,[(3,1,3),(2,2,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(2,0,1),(0,3,4)]),(0,[(1,0,2),(0,3,4)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,1),(0,3,4)]),(11,[(1,0,2),(3,3,4)]),(4,[(1,1,2),(3,0,4)]),(3,[(1,1,2),(3,0,3)]),(0,[(3,0,1)]),(4,[(0,1,2),(1,0,4)]),(3,[(0,1,2),(1,0,3)]),(11,[(0,0,2),(1,3,4)]),(0,[(2,0,2),(2,0,1)]),(0,[(1,0,2),(2,0,1)]),(0,[(2,0,1),(2,2,4)]),(0,[(0,2,3),(3,0,4)]),(0,[(3,0,2),(2,3,4)]),(0,[(3,0,2),(1,1,4)]),(0,[(2,0,1),(2,2,4),(2,0,2)]),(0,[(1,1,2),(2,0,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(1,0,2),(2,3,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(2,0,3)]),(0,[(1,0,3)]),(5,[(2,1,2),(2,0,3)]),(9,[(3,0,2),(1,1,3)]),(0,[(0,0,3),(2,1,4)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,3),(3,0,3)]),(2,[(3,0,1)]),(3,[(2,0,2),(3,0,2)]),(0,[(2,0,1),(2,3,4)]),(0,[(3,2,3),(2,0,4)]),(0,[(1,1,2),(0,0,4)]),(3,[(0,0,1),(1,0,1)]),(0,[(3,0,3),(2,2,4)]),(0,[(1,0,1),(0,2,4)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[7,10,11,14,15,16,17,21,23,24,25,26],[0,1,2,3,4,5,6,8,9,12,13,18,19,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n26_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x100,0x200,0x1000,0x2000,0x40000,0x80000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 145 145 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w1,w66,w85,w214,w360],[w16,w25,w156,w297,w360],[w16,w122,w297,w316,w360],[w16,w137,w265,w297,w316],[w16,w154,w172,w265,w297],[w18,w25,w156,w297,w360],[w25,w156,w182,w297,w360],[w25,w182,w334,w360,w406],[w25,w214,w297,w327,w360],[w40,w182,w332,w360,w406],[0x8aa00aa08aa00aa,w67,w297,w360,w406],[w48,w63,w67,w297,w406],[w48,w67,w243,w297,w406],[w49,w67,w297,w360,w406],[w49,w265,w297,w404,w406],[w66,w122,w293,w360,w406],[w66,w137,w265,w293,w406],[w66,w167,w243,w293,w406],[w67,w214,0xae00cc00ae00cc00,w297,w406],[w68,w214,w297,w359,w406],[w69,w137,w265,w297,w406],[w72,w297,w338,w360,w406],[0xcf3ff000cf3ff00,w214,w265,w297,w406],[w81,w206,w265,w360,w371],[0xf0b08080f0b0808,w214,w265,w360,w371],[w82,w206,w265,w360,w371],[w82,w208,w265,w356,w386],[w84,w214,w265,w360,w383],[w86,w137,w265,w297,w406],[w89,w214,w265,w297,w406],[w89,w214,w265,w360,w406],[w90,w212,w265,w297,w406],[w90,w212,w265,w360,w406],[w107,w214,w256,w297,w356],[w113,w214,w250,w297,w360],[w113,w214,w297,w360,w366],[0x3fc033cc3fc033cc,w214,w265,w297,w406],[w122,w182,w297,w316,w360],[w122,w190,w297,w316,w360],[w124,w214,w297,w316,w360],[0x5858080858580808,w265,w333,w360,w406],[w156,w265,w297,w356,w386],[0x8787f0f08787f0f0,w214,w265,w360,w406],[0x8877ff008877ff00,w214,w265,w297,w406],[w172,w265,w293,w297,w406],[w180,w214,w250,w360,w406],[0xa8a0a0a0a8a0a0a0,w265,w297,w360,w371],[0xaa440044aa440044,w216,w265,w297,w406],[w207,w265,w291,w360,w406],[w207,w265,w297,w360,w371],[w212,w250,w297,w360,w366],[w214,0xb4b43c3cb4b43c3c,w265,w360,w406],[w214,0xbb4433ccbb4433cc,w265,w297,w406],[w214,0xc30ff0f0c30ff0f0,w265,w360,w406],[w214,w265,w282,w297,w366],[w214,w265,0xf03c3c3cf03c3c3c,w360,w406],[w215,w265,w297,w360,w393],[w265,w279,w334,w360,w406],[w265,w332,w360,w386,w406],[w265,w334,w356,w386,w406],[w265,w334,w360,w384,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
theorem n26_len4 : 61 = n26_d4.length := by decide +kernel
def n26_d5_0 : List (List Nat) := [[w1,w28,w91,w214,w265,w360],[w1,w47,w66,w297,w360,w406],[w1,w50,w214,w297,w360,w406],[w1,w60,w66,w297,w360,w406],[w1,w60,w72,w297,w360,w406],[w1,w60,w91,w265,w297,w360],[w1,w66,w91,w214,w297,w360],[w1,w66,w214,w293,w360,w406],[w1,w68,w214,w297,w360,w406],[w1,w70,w91,w214,w297,w360],[w1,w72,w91,w214,w297,w360],[w1,w72,w214,w297,w313,w360],[w1,w72,w297,w341,w360,w406],[w1,w85,w214,w265,w297,w360],[w1,w90,w214,w265,w297,w406],[w1,w90,w214,w265,w360,w406],[w1,w91,w214,w265,w360,w401],[w1,w91,w265,w297,w341,w360],[w1,w111,w214,w250,w297,w360],[w1,w127,w214,w225,w297,w360],[w1,w129,w214,w297,w360,w406],[w1,w149,w214,w265,w297,w360],[w1,w177,w214,w297,w360,w406],[w1,w214,w255,w297,w360,w406],[w1,w214,w297,w312,w316,w360],[0x80a0a00080a0a,w214,w265,w297,w360,w371],[0x8cccc0008cccc,w214,w265,w297,w360,w406],[w5,w214,w265,w297,w359,w406],[0xa020a000a020a,w214,w265,w297,w359,w406],[0xaccce000accce,w214,w265,w297,w360,w406],[w6,w214,w265,w291,w360,w406],[w6,w214,w265,w297,w360,w371],[w7,w67,w214,w297,w360,w406],[w7,w107,w214,w297,w360,w393],[w7,w138,w265,w297,w360,w406],[w7,w167,w214,w297,w360,w406],[w7,w205,w265,w297,w360,w406],[w7,w214,w243,w297,w360,w406],[w7,w214,w259,w297,w360,w406],[w7,w214,w261,w297,w360,w406],[w7,w214,w265,w297,w360,w402],[w7,w214,w297,w350,w360,w406],[0xf000c000f000c,w214,w265,w297,w367,w406],[0xfcccc000fcccc,w214,w265,w297,w360,w393],[w8,w16,w122,w265,w297,w406],[w8,w214,w227,w265,w297,w406],[0x4c4c4c004c4c4c,w214,w265,w297,w360,w406],[0x4ccccc004ccccc,w214,w265,w297,w360,w406],[0x50007000500070,w212,w265,w297,w360,w406],[w9,w164,w214,w265,w297,w406],[0x80cccc0080cccc,w214,w265,w297,w360,w406],[w10,w214,w265,w297,w360,w371],[w11,w198,w265,w297,w360,w371],[w11,w208,w265,w297,w360,w371],[w12,w66,w214,w297,w360,w406],[w12,w107,w214,w297,w360,w374],[w12,w214,w252,w297,w360,w406],[w12,w214,w254,w297,w360,w406],[w12,w214,w265,w297,w360,w378],[w13,w82,w214,w243,w265,w406],[w13,w84,w214,w265,w360,w406],[w13,w214,w245,w265,w297,w406],[w13,w214,w265,w297,w359,w406],[w13,w214,w265,w299,w360,w406],[0xa000a200a000a2,w84,w214,w265,w360,w406],[0xa020a000a020a0,w214,w265,w297,w359,w406],[w14,w208,w265,w297,w360,w366],[0xa0ccec00a0ccec,w214,w265,w297,w360,w406],[0xa0ffa000a0ffa0,w214,w265,w297,w356,w406],[w16,w25,w167,w297,w360,w406],[w16,w45,w265,w297,w360,w406],[w16,w53,w82,w243,w265,w406],[w16,w53,w245,w265,w297,w406],[w16,w53,w265,w297,w359,w406],[w16,w66,w122,w297,w360,w406],[w16,w66,w137,w265,w297,w406],[w16,w66,w167,w243,w297,w406],[w16,w82,w137,w265,w297,w406],[w16,w82,w238,w265,w360,w406],[w16,w84,w195,w265,w360,w406],[w16,w115,w265,w297,w360,w406],[w16,w120,w122,w265,w297,w406],[w16,w156,w265,w297,w356,w360],[w16,w172,w265,w297,w406],[w16,w208,w265,w297,w316,w360],[w16,w216,w265,w297,w406],[w16,w238,w243,w265,w297,w406],[w16,w240,w265,w297,w360,w406],[w16,w243,w265,w297,w325,w406],[w16,w243,w265,w297,w334,w406],[w16,w243,w265,w297,w344,w406],[w16,w265,w297,w332,w360,w406],[w17,w53,w265,w297,w359,w406],[w18,w25,w167,w297,w360,w406],[w18,w67,w214,w297,w360,w406],[w18,w156,w265,w297,w356,w360],[w18,w214,w265,w297,w316,w360],[0xaacccc00aacccc,w214,w265,w297,w360,w374],[w21,w116,w214,w265,w297,w406],[w22,w214,w265,w304,w360,w406],[w23,w66,w214,w297,w360,w406],[w23,w107,w214,w297,w360,w366],[w23,w214,w247,w297,w360,w406],[w23,w214,w250,w297,w360,w406],[w23,w214,w265,w297,w360,w372],[0xc4cccc00c4cccc,w214,w265,w297,w360,w406],[w24,w45,w214,w297,w360,w406],[w24,w47,w66,w265,w297,w406],[w24,w47,w265,w297,w406],[w24,w57,w82,w265,w297,w406],[w24,w57,w265,w297,w406],[w24,w61,w214,w265,w297,w406],[w24,w203,w265,w297,w356,w406],[w24,w214,w265,w297,w330,w406],[w25,w42,w214,w297,w360,w406],[w25,w66,w214,w291,w360,w406],[w25,w66,w214,w297,w316,w360],[w25,w66,w214,w297,w360,w371],[w25,w66,w214,w304,w360,w406],[w25,w107,w214,w297,w360,w398],[w25,w127,w214,w297,w360,w406],[w25,w156,w167,w214,w297,w360],[w25,w156,w214,w297,w356,w360],[w25,w156,w214,w297,w360],[w25,w167,w182,w297,w360,w406],[w25,w167,w199,w297,w360,w406],[w25,w167,w214,w297,w360,w371],[w25,w190,w214,w297,w360,w406],[w25,w203,w265,w297,w360,w406],[w25,w205,w265,w297,w360,w406],[w25,w207,w265,w297,w360,w406],[w25,w214,w248,w297,w360,w406],[w25,w214,w250,w297,w360,w406],[w25,w214,w253,w297,w360,w406],[w25,w214,w254,w297,w360,w406],[w25,w214,w260,w297,w360,w406],[w25,w214,w261,w297,w360,w406],[w25,w214,w265,w297,w360,w372],[w25,w214,w265,w297,w360,w378],[w25,w214,w265,w297,w360,w402],[w25,w214,w297,w316,w356,w360],[w25,w214,w297,w334,w360,w406],[w27,w93,w214,w265,w360,w406],[w27,w214,w265,w297,w397,w406],[w28,w56,w82,w265,w360,w406],[w28,w56,w92,w265,w360,w406],[w28,w57,w82,w265,w360,w406],[w28,w79,w212,w265,w297,w406],[w28,w79,w212,w265,w360,w406],[w28,w82,w137,w214,w265,w406],[w28,w82,w214,w265,w266,w406],[w28,w91,w214,w264,w265,w360],[w28,w92,w214,w243,w265,w406],[w28,w93,w214,w265,w360,w406],[w28,0xfff0cfc0fff0cfc,w214,w265,w360,w406],[w28,w107,w214,w261,w297,w406],[w28,w135,w213,w265,w297,w406],[w28,w137,w209,w265,w297,w406],[w28,w169,w243,w265,w297,w406],[w28,w169,w265,w266,w297,w406],[w28,w170,w265,w334,w360,w406],[w28,w171,w265,w335,w360,w406],[w28,w172,w214,w265,w297,w406],[w28,w180,w214,w265,w360,w406],[w28,w191,w243,w265,w297,w406],[w28,w212,w250,w297,w360,w406],[w28,w212,w265,w285,w360,w406],[w28,w212,w265,w297,w360,w366],[w28,w212,w265,w297,w401,w406],[w28,w214,w243,w265,w334,w406],[w28,w214,w261,w264,w297,w406],[w28,w214,w262,w265,w297,w406],[w28,w214,w265,0xccf0fff0ccf0fff0,w297,w406],[w28,w214,w265,w282,w297,w406],[w28,w214,w265,0xf000fc0cf000fc0c,w360,w406],[w28,w214,w265,w289,w360,w406],[w28,w214,w265,w297,w397,w406],[w28,w214,w265,w297,0xfff0ccf0fff0ccf0,w406],[w28,w214,w265,w332,w360,w406],[w29,w214,w265,w297,w399,w406],[0xf033f000f033f0,w214,w265,w297,w401,w406],[0xf0cccc00f0cccc,w214,w265,w297,w360,w366],[w31,w214,w265,w302,w360,w406],[w31,w214,w265,w304,w360,w406],[w32,w64,w214,w265,w297,w406],[0xf400fc00f400fc,w122,w214,w265,w297,w406],[0xf8f8f800f8f8f8,w214,w265,w297,w360,w406],[0xfa00f800fa00f8,w212,w265,w297,w360,w406],[w35,w191,w243,w265,w297,w406],[w37,w66,w214,w297,w356,w360],[w37,w214,w265,w297,w360,w398],[w38,w214,w231,w265,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 :=
  levelStep_fast (nl := 61) (nx := n26_x4) (hintWords 256 8 [0x708910807080722,0x7c0e080eb3910707,0xc206c8c12e2e0e1b,0x1010509000105,0xec5130704040100,0xbc66036604010100,0x32e00000803030e,0xa593a00707849200,0x3c0eada2948aa10e,0x4747479217470704,0x8a958a0707bd4747,0x1c1c1c940093038a,0x1c07071c1c1b1cc0,0x307073d37371306,0xb407c8b5969607,0x2222070784070100,0x243b1b1b07071b47,0x4696430e43059907,0x9803009243439743,0x5091b1b09430697,0xc2c10901,0x398030303010000,0x4043cb1b0300404,0x2704be50470e130e,0x13130403c31504c3,0xa70104043d0404c7,0xc64003]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5_1 : List (List Nat) := [[w39,w214,w222,w265,w360,w406],[w40,w67,w214,w297,w360,w406],[w40,w214,w297,w332,w360,w406],[0x40c44cc040c44cc,w67,w214,w297,w360,w406],[0x40ccccc040ccccc,w214,w265,w297,w360,w406],[0x4440ccc04440ccc,w214,w265,w297,w360,w406],[0x500070005000700,w212,w265,w297,w360,w406],[0x555005005550050,w82,w92,w265,w360,w406],[0x555044405550444,w93,w265,w297,w360,w406],[w41,w156,w182,w265,w360,w406],[w41,w160,w214,w265,w360,w406],[0x777000007770000,w214,w265,w297,w360,w406],[0x800880008008800,w67,w214,w297,w360,w406],[0x800cccc0800cccc,w214,w265,w297,w360,w406],[w42,w214,w265,w297,w360,w371],[w43,w67,w189,w297,w360,w406],[w43,w67,w208,w297,w360,w406],[w44,w67,w214,w297,w360,w406],[w44,w208,w265,w297,w316,w360],[0x80a080a080a080a,w224,w265,w297,w360,w406],[w46,w265,w297,w307,w360,w406],[0x8a808a808a808a8,w74,w265,w297,w360,w406],[w47,w66,w243,w265,w297,w406],[w47,w66,w265,w293,w360,w406],[w47,w66,w265,w294,w360,w406],[w47,w66,w297,w360,w406,w408],[w47,w69,w265,w297,w360,w406],[w47,w265,w297,w316,w360,w406],[w48,w67,w214,w297,w360,w406],[w48,w67,w265,w297,w360,w406],[w48,w67,w297,w311,w360,w406],[w48,w67,w297,w360,w406],[w49,w66,w265,w297,w360,w406],[w49,w265,w297,w316,w360,w406],[0x8cc000008cc0000,w214,w265,w297,w360,w406],[w50,w214,w297,w360,w406,w408],[0x8ff080808ff0808,w214,w265,w297,w360,w406],[0xa00cecc0a00cecc,w214,w265,w297,w360,w406],[0xa0200000a020000,w214,w265,w297,w360,w371],[w52,w214,w265,w297,w360,w371],[0xa0a000a0a0a000a,w186,w265,w297,w360,w406],[0xa0a08080a0a0808,w148,w265,w297,w360,w406],[w53,w81,w214,w265,w360,w371],[w53,w82,w214,w265,w360,w371],[w53,w88,w214,w265,w360,w406],[w53,w148,w265,w297,w360,w406],[w53,w182,w265,w297,w359,w406],[w53,w243,w258,w265,w297,w406],[w53,w265,w297,w360,w375,w406],[w55,w265,w288,w297,w360,w406],[w56,w82,w92,w265,w360,w406],[w56,w82,w265,w360,w406],[w56,w92,w265,w297,w360,w406],[w57,w82,w233,w265,w360,w406],[w57,w82,w243,w265,w297,w406],[w57,w86,w265,w297,w360,w406],[w57,w234,w265,w297,w360,w406],[w58,w93,w265,w297,w360,w406],[w58,w265,w285,w297,w360,w406],[w59,w84,w214,w265,w360,w406],[w59,w84,w265,w287,w360,w406],[w59,w84,w265,w360,w406],[w60,w66,w243,w265,w297,w406],[w60,w66,w297,w360,w406,w408],[w60,w70,w265,w297,w360,w406],[w60,w72,w297,w360,w406,w408],[w60,w82,w243,w265,w297,w406],[w60,w84,w214,w265,w360,w406],[w60,w84,w265,w285,w360,w406],[w60,w84,w265,w360,w406],[w60,w91,w264,w265,w297,w360],[w60,w93,w265,w297,w360,w406],[w60,w230,w265,w297,w360,w406],[w60,w234,w265,w297,w360,w406],[w60,w265,w289,w297,w360,w406],[w60,w265,w297,w313,w360,w406],[w60,w265,w297,w314,w360,w406],[w60,w265,w297,w316,w360,w406],[0xace00cc0ace00cc,w214,w265,w297,w360,w406],[0xaff08cc0aff08cc,w214,w265,w297,w360,w406],[w63,w67,w195,w214,w297,w406],[w63,w67,w214,w297,w311,w406],[w63,w67,w214,w297,w356,w406],[w63,w67,w214,w352,w360,w406],[w64,w67,w214,w297,w360,w406],[w64,w214,w265,w297,w316,w356],[w64,w214,w265,w297,w365,w406],[w66,w81,w214,w265,w360,w371],[w66,w85,w214,w265,w360,w406],[w66,w86,w214,w265,w360,w406],[w66,w122,w182,w297,w360,w406],[w66,w122,w190,w297,w360,w406],[w66,w122,w214,w222,w360,w406],[w66,w122,w214,w297,w316,w360],[w66,w122,w214,w322,w360,w406],[w66,w124,w214,w297,w360,w406],[w66,w159,w214,w297,w360,w406],[w66,w163,w214,w297,w360,w406],[w66,w167,w265,w293,w360,w406],[w66,w208,w265,w293,w360,w406],[w66,w214,w230,w297,w360,w406],[w66,w214,w243,w265,w293,w406],[w66,w214,w244,w353,w360,w406],[w66,w214,w265,0xfc5cfc5cfc5cfc5c,w360,w406],[w66,w214,w293,w360,w406,w408],[w66,w214,w297,w317,w356,w360],[w66,w214,w297,w360,w363,w408],[w66,w214,w297,w360,w366,w408],[w66,w214,w297,w360,w374,w408],[w67,w75,w214,w297,w360,w406],[w67,w97,w214,w297,w360,w406],[w67,w123,w214,w297,w360,w406],[w67,w137,w214,w297,w360,w406],[w67,w141,w214,w297,w360,w406],[w67,0x5d00dd005d00dd00,w214,w297,w360,w406],[w67,w144,w214,w297,w360,w406],[w67,w153,w214,w297,w360,w406],[w67,w161,w214,w297,w360,w406],[w67,w167,w189,w297,w360,w406],[w67,0xa2002200a2002200,w214,w297,w360,w406],[w67,w188,w214,w297,w360,w406],[w67,0xa2a2aaaaa2a2aaaa,w214,w297,w360,w406],[w67,0xa2aa22aaa2aa22aa,w214,w297,w360,w406],[w67,w194,w214,w297,w360,w406],[w67,w195,w214,w243,w297,w406],[w67,w208,w214,w297,w316,w360],[w67,w214,0xae0ceeccae0ceecc,w297,w360,w406],[w67,w214,0xaeaeccccaeaecccc,w297,w360,w406],[w67,w214,w243,w297,w311,w406],[w67,w214,w243,w352,w360,w406],[w67,w214,w297,w310,w360,w406],[w67,w214,w297,0xf300ff00f300ff00,w360,w406],[w67,w214,w297,w316,w356,w360],[w67,w214,w297,w319,w360,w406],[w67,w214,w297,0xf7007700f7007700,w360,w406],[w67,w214,w297,w327,w360,w406],[w67,w214,w297,w360,0xff0cccccff0ccccc,w406],[w67,w214,w352,w360,w406],[w67,w297,w311,0xfbaabbaafbaabbaa,w360,w406],[0xc8c00000c8c0000,w214,w265,w297,w360,w406],[0xc8c00880c8c0088,w214,w265,w297,w360,w406],[w68,w208,w265,w297,w360,w406],[w68,w214,w297,w360,w406,w408],[0xcae00000cae0000,w214,w265,w297,w360,w406],[0xcae00aa0cae00aa,w214,w265,w297,w360,w406],[w69,w167,w265,w297,w360,w406],[w69,w208,w265,w297,w360,w406],[w69,w214,w243,w265,w297,w406],[0xcaeaeae0caeaeae,w214,w265,w297,w360,w406],[w70,w73,w214,w297,w360,w406],[w70,w214,w230,w297,w360,w406],[w70,w214,w265,w297,w313,w360],[w70,w265,w297,w341,w360,w406],[w71,w214,w234,w297,w360,w406],[w71,w214,w265,w297,w313,w360],[w72,w122,w214,w297,w360,w406],[w72,w214,w230,w297,w360,w406],[w72,w214,w234,w297,w360,w406],[w72,w214,w297,0xf333c000f333c000,w360,w406],[w72,w297,w341,w360,w406,w408],[w73,w214,w297,w313,w360,w406],[w73,w214,w297,w316,w360,w406],[w75,w214,w265,w297,w316,w360],[w78,w93,w214,w265,w297,w406],[w78,w214,w265,w360,w397,w406],[w79,w93,w214,w265,w297,w406],[w79,w212,w265,w285,w297,w406],[w79,w212,w265,w360,w401,w406],[w79,w214,w265,w297,w367,w406],[w79,w214,w265,w360,w367,w406],[w79,w214,w265,w360,w397,w406],[w81,w214,w265,w290,w297,w371],[w81,w214,w265,w360,w371,w403],[0xf0a0f080f0a0f08,w212,w265,w297,w360,w406],[w82,0xfaf00a00faf00a0,w214,w265,w360,w406],[w82,w100,w265,w297,w360,w406],[w82,w123,w182,w265,w360,w406],[w82,w127,w214,w234,w360,w406],[w82,w133,w214,w243,w265,w406],[w82,w137,w182,w265,w360,w406],[w82,w140,w214,w265,w360,w406],[w82,w141,w182,w265,w360,w406],[w82,0x5fff50f05fff50f0,w214,w265,w360,w406],[w82,w153,w182,w265,w360,w406],[w82,w167,w214,w250,w360,w406],[w82,w167,w265,w360,w386,w406],[w82,w177,w214,w265,w360,w406],[w82,w182,w195,w243,w265,w406],[w82,w182,w208,w265,w356,w360],[w82,w191,w243,w265,w360,w406],[w82,w195,w221,w265,w360,w406],[w82,w197,w214,w243,w265,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_1 : LevelN true n26_T 5 n26_d5_1 :=
  levelStep_fast (nl := 61) (nx := n26_x4) (hintWords 256 8 [0x93e039a043e0bc4,0x3ebb3d06750e3000,0x2200000003030303,0x9d22070722222244,0x79f9e229c9c0b22,0x2e0001454503070e,0xb2e040005030600,0x44443d30303c00,0x3875444400303030,0x443807080b084444,0x5070530000e0744,0x1b030e0705080507,0x3e03039c030b040e,0xb77cb7b636910303,0x1a1a0a20800b80e,0x31b03030e0830a2,0xb0b3e0322033e08,0xb9e0b039d05a303,0x53e3e3e0322059b,0xe07a50ea4080e22,0x800000e03000000,0x4040404000307a6,0x30a8030304050504,0xab5038be38303c38,0x30]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5_2 : List (List Nat) := [[w82,w203,w265,w356,w360,w406],[w82,w205,w243,w265,w360,w406],[w82,w205,w265,w356,w360,w406],[w82,w208,w265,w360,w386,w406],[w82,w214,w217,w265,w360,w406],[w82,w214,w234,w250,w360,w406],[w82,w214,w243,w265,w362,w406],[w82,w214,w246,w265,w360,w406],[w82,w214,w255,w265,w360,w406],[w82,w214,w256,w265,w360,w406],[w82,w214,w265,w279,w360,w406],[w82,w214,w265,w290,w297,w371],[w82,w214,w265,w290,w386,w406],[w82,w214,w265,w290,w390,w406],[w82,w214,w265,0xf0a0ffa0f0a0ffa0,w360,w406],[w82,w214,w265,w297,w313,w360],[w82,w214,w265,w356,w386,w406],[w82,w214,w265,w360,w371,w403],[w82,w214,w265,w360,w384,w406],[w83,w86,w214,w265,w360,w406],[w84,w87,w214,w265,w360,w406],[w84,w133,w214,w265,w360,w406],[w84,0x5f005d005f005d00,w214,w265,w360,w406],[w84,w146,w214,w265,w360,w406],[w84,w181,w214,w265,w360,w406],[w84,0xa000a200a000a200,w214,w265,w360,w406],[w84,w182,w195,w265,w360,w406],[w84,w183,w195,w265,w360,w406],[w84,0xaa0aaa08aa0aaa08,w214,w265,w360,w406],[w84,w197,w214,w265,w360,w406],[w84,w214,0xaf0fae0caf0fae0c,w265,w360,w406],[w84,w214,w265,w293,w360,w406],[w84,w214,w265,w360,w386,w406],[w84,w214,w265,w360,0xffa0ffa2ffa0ffa2,w406],[w84,w265,w285,w341,w360,w406],[w84,w265,w287,0xfaaafbaafaaafbaa,w360,w406],[w85,w167,w265,w297,w360,w406],[w85,w214,w243,w265,w297,w406],[w85,w214,w264,w265,w297,w360],[w86,w167,w265,w297,w360,w406],[w86,w208,w265,w297,w360,w406],[w86,w214,w243,w265,w297,w406],[0xfaf0c8c0faf0c8c,w214,w265,w297,w360,w406],[w87,w214,w265,w297,w360,w406],[w90,w107,w214,w265,w297,w406],[w90,w107,w214,w265,w360,w406],[w90,w214,w264,w265,w297,w406],[w90,w214,w264,w265,w360,w406],[w90,w214,w265,w297,w406,w408],[w90,w214,w265,w360,w406,w408],[w91,0xfffcccc0fffcccc,w214,w265,w297,w360],[w91,w214,w230,w264,w297,w360],[w91,w214,w264,w265,w360,w401],[w91,w214,w265,w297,w313,w360],[w91,w214,w265,w297,w316,w360],[w91,w264,w265,w297,w341,w360],[w92,w214,w265,w360,w366,w406],[w93,w214,w265,w297,w401,w406],[w93,w214,w265,w360,w401,w406],[w93,w265,w297,w341,w360,w406],[0x135f0000135f0000,w214,w265,w297,w360,w406],[w95,w167,w250,w297,w360,w406],[0x22aaaaaa22aaaaaa,w214,w265,w297,w360,w371],[0x2aaa00aa2aaa00aa,w118,w265,w297,w360,w406],[w100,w234,w265,w297,w360,w406],[0x2faf22aa2faf22aa,w214,w265,w297,w360,w406],[w102,w214,w265,w320,w360,w406],[w103,w214,w265,w309,w360,w406],[w103,w214,w265,w320,w360,w406],[0x32fa30f032fa30f0,w214,w265,w297,w360,w406],[0x330a330a330a330a,w214,w243,w265,w297,w406],[w107,w138,w261,w297,w360,w406],[w107,w138,w265,w297,w360,w393],[w107,w203,w265,w297,w356,w360],[w107,w205,w261,w297,w360,w406],[w107,w205,w265,w297,w356,w360],[w107,w205,w265,w297,w360,w393],[w107,w214,w256,w297,w360,w406],[w107,w214,w259,w261,w297,w360],[w107,w214,w261,w285,w297,w406],[w107,w214,w261,w297,w356,w360],[w107,w214,w261,w297,w360,w393],[w107,w214,w263,w297,w360,w406],[w107,w214,w265,w297,w342,w360],[w107,w214,w265,w297,w356,w386],[w107,w214,w265,w297,w360,w361],[w107,w214,w265,w297,w360,w377],[w107,w214,w265,w297,w360,w383],[w107,w214,w265,w297,w360,w405],[0x333b0000333b0000,w214,w265,w297,w360,w406],[0x333b000a333b000a,w214,w265,w297,w360,w406],[w108,w138,w265,w297,w360,w406],[w108,w205,w265,w297,w360,w406],[w108,w214,w259,w265,w297,w360],[w108,w214,w261,w264,w297,w360],[w108,w214,w265,w297,w356,w360],[w108,w214,w265,w297,w360,w393],[0x337f0000337f0000,w214,w265,w297,w360,w406],[0x33b3000033b30000,w214,w265,w297,w360,w406],[0x33b300a033b300a0,w214,w265,w297,w360,w406],[w109,w214,w252,w265,w297,w360],[w109,w214,w265,w297,w356,w360],[w109,w214,w265,w297,w360,w374],[w111,w214,w247,w265,w297,w360],[w111,w214,w251,w297,w360,w406],[w111,w214,w265,w297,w356,w360],[w111,w214,w265,w297,w360,w366],[0x33f300c033f300c0,w214,w250,w297,w360,w406],[0x33f7000033f70000,w214,w265,w297,w360,w406],[w114,w191,w265,w297,w360,w406],[w114,w192,w265,w297,w360,w406],[w114,w205,w265,w297,w360,w406],[w114,w214,w243,w265,w297,w366],[w114,w214,w243,w265,w297,w374],[w114,w214,w251,w297,w360,w406],[w114,w214,w265,w268,w297,w360],[w114,w214,w265,w274,w297,w360],[w114,w214,w265,w297,w350,w360],[w114,w214,w265,w297,w360,w366],[w114,w214,w265,w297,w360,w374],[w114,w214,w265,w297,w360,w393],[0x373f0000373f0000,w214,w265,w297,w360,w406],[0x3b3300003b330000,w214,w265,w297,w360,w406],[0x3b330a003b330a00,w214,w265,w297,w360,w406],[w115,w214,w265,w297,w356,w360],[w116,w214,w265,w297,w368,w406],[w118,w214,w232,w265,w297,w356],[w119,w214,w265,w322,w360,w406],[0x40c0cccc40c0cccc,w214,w265,w297,w360,w406],[w120,w214,w265,w297,w373,w406],[0x4404cc0c4404cc0c,w214,w265,w297,w360,w406],[0x4440ccc04440ccc0,w214,w265,w297,w360,w406],[w122,w172,w214,w297,w360,w406],[w122,w178,w214,w297,w360,w406],[w122,w208,w214,w297,w316,w360],[w122,w214,w240,w297,w360,w406],[w122,w214,w250,w297,w360,w406],[w122,w214,w257,w297,w360,w406],[w122,w214,w265,w297,w321,w406],[w122,w214,w297,w316,w360],[w122,w265,w293,w297,w360,w406],[w122,w265,w297,w360,w386,w406],[0x4450445044504450,w243,w265,w266,w297,w406],[w124,w214,w265,w297,w360,w371],[0x44f4ccfc44f4ccfc,w214,w265,w297,w360,w406],[0x4c4400004c440000,w214,w265,w297,w360,w406],[w125,w128,w214,w297,w360,w406],[w125,w159,w214,w297,w360,w406],[w125,w214,w225,w265,w297,w360],[w126,w214,w234,w297,w360,w406],[w127,w159,w214,w297,w360,w406],[w127,w214,0xb3b38080b3b38080,w297,w360,w406],[w127,w214,w234,w297,w360,w406],[w127,w214,w297,w356,w360,w408],[w128,w214,w225,w297,w360,w406],[w128,w214,w297,w316,w360,w406],[0x4ccc00004ccc0000,w214,w265,w297,w360,w406],[w129,w214,w297,w360,w406,w408],[0x4fcf44cc4fcf44cc,w214,w265,w297,w360,w406],[0x5000700050007000,w212,w265,w297,w360,w406],[w131,w136,w265,w297,w360,w406],[w131,w265,w297,w345,w360,w406],[w132,w214,w265,w322,w360,w406],[w132,w214,w265,w324,w360,w406],[w133,w214,w265,w299,w360,w406],[0x50f0dcfc50f0dcfc,w214,w265,w297,w360,w406],[0x5450fcf05450fcf0,w214,w265,w297,w360,w406],[w135,w213,w265,w285,w297,w406],[w136,w265,w297,w360,w388,w406],[w137,w208,w214,w265,w297,w366],[w137,w214,w265,w297,w316,w360],[w137,w214,w265,w297,w366,w406],[w137,w265,w293,w297,w406],[0x5550444055504440,w265,w297,w360,w397,w406],[0x5550545055505450,w265,w297,w359,w399,w406],[w138,w259,w265,w297,w360,w406],[w138,w261,w264,w297,w360,w406],[w138,w262,w265,w297,w360,w406],[w138,w265,w297,w359,w401,w406],[w138,w265,w297,w360,w393,w408],[w138,w265,w297,w360,w395,w406],[w138,w265,w297,w360,w397,w406],[w139,w212,w265,w297,w360,w406],[w139,w214,w265,w297,w360,w406],[w139,w265,w297,w360,w401,w406],[w139,w265,w297,w360,w406],[0x5550ddd05550ddd0,w214,w265,w297,w360,w406],[w140,w167,w265,w297,w360,w406],[w140,w214,w265,w294,w360,w406],[0x5551505055515050,w265,w297,w360,w371,w403],[w141,w182,w243,w265,w297,w406],[w143,w214,w265,w297,w365,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_2 : LevelN true n26_T 5 n26_d5_2 :=
  levelStep_fast (nl := 61) (nx := n26_x4) (hintWords 256 8 [0x3ab013c090303ab,0x9093030303009aa,0x303003ac09ac0930,0xae040e040e07ad04,0xb105af09080bb005,0x800070007010706,0xe05000e38afae07,0x11b0113c6030e04,0x1b209010101b201,0xe0001000e010e,0x10001000000,0xec5c40100000000,0x6713000e00004700,0x13a037937c7cb63e,0x300000000000100,0x46f750307080e,0x37bd370e9403040e,0xe0e0ea11b373737,0x109c92e012e6f0b,0xe040037050e00,0x1b6f]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5_3 : List (List Nat) := [[0x5d0cff0c5d0cff0c,w214,w265,w297,w360,w406],[w144,w214,w265,w297,w316,w360],[0x5dff0c0c5dff0c0c,w214,w265,w297,w360,w406],[w145,w214,w265,w297,w368,w406],[0x5f554c445f554c44,w214,w265,w297,w360,w406],[w147,w214,w225,w265,w297,w360],[w147,w214,w265,w297,w316,w360],[w148,w195,w265,w297,w360,w406],[w149,w214,w264,w265,w297,w360],[0x5fff4ccc5fff4ccc,w214,w265,w297,w360,w406],[w150,w156,w182,w265,w360,w406],[w150,w214,w265,w328,w360,w406],[w151,w214,w265,w326,w360,w406],[w151,w214,w265,w328,w360,w406],[0x70f000f070f000f0,w156,w214,w265,w360,w406],[0x73f3000073f30000,w214,w265,w297,w360,w406],[0x73f350f073f350f0,w214,w265,w297,w360,w406],[w152,w214,w265,w297,w379,w406],[0x7707000077070000,w214,w265,w297,w360,w406],[w154,w172,w214,w265,w297,w360],[w154,w214,w265,w297,w360,w371],[0x7770000077700000,w214,w265,w297,w360,w406],[0x7770555077705550,w214,w265,w297,w360,w406],[0x7770707077707070,w214,w265,w297,w360,w406],[w155,w208,w265,w297,w360,w406],[0x7770fff07770fff0,w214,w265,w297,w360,w406],[w156,w164,w214,w265,w297,w356],[w156,w174,w214,w265,w297,w360],[w156,w179,w214,w265,w297,w360],[w156,w182,w265,w297,w356,w360],[w156,w214,w265,w297,w332,w360],[w156,w214,w265,w297,w356,w379],[w156,w214,w265,w297,w360,w366],[w156,w214,w265,w297,w360,w380],[w156,w214,w265,w297,w360,w393],[w156,w214,w265,w331,w360,w406],[w156,w265,w293,w297,w360,w406],[w156,w265,w297,w360,w386,w406],[0x77f700f077f700f0,w214,w265,w297,w360,w406],[0x7f0f77007f0f7700,w214,w265,w297,w360,w406],[0x8000cccc8000cccc,w214,w265,w297,w360,w406],[0x8088cccc8088cccc,w214,w265,w297,w360,w406],[w163,w182,w265,w297,w360,w406],[w164,w214,w265,w297,w382,w406],[w165,w265,w275,w297,w360,w406],[0x8880fff08880fff0,w214,w265,w297,w360,w406],[w167,w198,w265,w297,w360,w371],[w167,w208,w250,w297,w360,w406],[w167,w208,w265,w297,w360,w366],[w167,w214,w236,w297,w360,w406],[w167,w214,w250,w334,w360,w406],[w167,w214,w265,w331,w360,w406],[w167,w243,w265,w293,w297,w406],[w167,w265,w279,w297,w360,w406],[w167,w265,w297,w339,w360,w406],[w167,w265,w297,w356,w386,w406],[w167,w265,w297,w360,w383,w406],[w167,w265,w297,w360,w384,w406],[w168,w214,w265,w297,w360,w366],[0x888c000c888c000c,w214,w265,w297,w360,w406],[0x888f0000888f0000,w214,w265,w297,w360,w406],[w169,w243,w265,w266,w297,w406],[w169,w243,w265,w297,w406],[w169,w265,w266,w297,w360,w406],[w170,w173,w265,w297,w360,w406],[w171,w265,w335,w360,w401,w406],[0x88c800c088c800c0,w214,w265,w297,w360,w406],[w172,w182,w265,w297,w360,w406],[0x88f8000088f80000,w214,w265,w297,w360,w406],[0x88f800f088f800f0,w214,w265,w297,w360,w406],[w173,w214,w243,w265,w297,w406],[0x88f8aafa88f8aafa,w214,w265,w297,w360,w406],[w174,w182,w265,w297,w360,w406],[0x8c0c00008c0c0000,w214,w265,w297,w360,w406],[w177,w214,w297,w360,w406,w408],[0x8f0f88008f0f8800,w214,w265,w297,w360,w406],[0x8f8888888f888888,w214,w265,w297,w360,w406],[w180,w214,w265,w360,w401,w406],[0x8fff88888fff8888,w214,w265,w297,w360,w406],[0xa000eccca000eccc,w214,w265,w297,w360,w406],[w182,w195,w265,w299,w360,w406],[w182,w208,w265,w297,w316,w360],[w182,w228,w265,w297,w360,w406],[w182,w243,w265,w334,w360,w406],[w182,w265,w332,w360,w406],[w182,w265,w333,w360,w406],[w182,w265,w334,w356,w360,w406],[w184,w214,w265,w297,w360,w371],[0xa0a8aaaaa0a8aaaa,w214,w265,w297,w360,w371],[0xa0aaeceea0aaecee,w214,w265,w297,w360,w406],[0xa0ecaaeea0ecaaee,w214,w265,w297,w360,w406],[0xa0ecececa0ececec,w214,w265,w297,w360,w406],[0xa0f080f0a0f080f0,w212,w265,w297,w360,w406],[w190,w208,w265,w297,w316,w360],[w190,w214,w265,w297,w360,w371],[0xa2ffa2a2a2ffa2a2,w214,w265,w297,w360,w406],[0xa800a800a800a800,w265,w297,w348,w360,w406],[w191,w243,w265,w294,w360,w406],[w191,w265,w279,w297,w360,w406],[w191,w265,w294,w360,w406],[0xa8a0a8a8a8a0a8a8,w244,w265,w297,w360,w406],[w192,w243,w265,w297,w360,w406],[w194,w214,w265,w297,w316,w360],[0xaa008800aa008800,w265,w297,w360,w375,w406],[0xaa00a000aa00a000,w265,w297,w360,w376,w406],[w195,w214,w265,w297,w351,w406],[w195,w265,w297,w360,w375,w406],[0xaa0a8a0aaa0a8a0a,w214,w265,w297,w359,w406],[w197,w214,w245,w265,w297,w406],[w197,w214,w265,w297,w359,w406],[w197,w214,w265,w299,w360,w406],[w199,w214,w265,w297,w360,w371],[w201,w265,w297,w360,w396,w406],[0xaaa000a0aaa000a0,w265,w297,w360,w394,w406],[w202,w265,w297,w360,w397,w406],[w202,w265,w297,w360,w401,w406],[w203,w265,w294,w356,w360,w406],[w203,w265,w294,w360,w406],[w203,w265,w297,w356,w360,w408],[w203,w265,w297,w356,w386,w406],[w203,w265,w297,w360,w384,w406],[w204,w214,w265,w297,w359,w406],[w204,w265,w297,w359,w399,w406],[w204,w265,w297,w359,w406],[w205,w214,w265,w297,w359,w406],[w205,w259,w265,w297,w360,w406],[w205,w261,w264,w297,w360,w406],[w205,w262,w265,w297,w360,w406],[w205,w265,w297,w356,w360,w408],[w205,w265,w297,w359,w401,w406],[w205,w265,w297,w359,w406],[w205,w265,w297,w360,w393,w408],[w205,w265,w297,w360,w395,w406],[w205,w265,w297,w360,w397,w406],[w206,w214,w265,w297,w360,w371],[w206,w265,w297,w360,w371],[w206,w265,w297,w360,w371,w403],[w206,w265,w297,w360,w371,w406],[w207,w265,w297,w356,w360,w406],[w208,w214,w243,w265,w297,w366],[w208,w214,w265,w297,w313,w360],[w208,w214,w265,w297,w319,w360],[w208,w214,w265,w297,w321,w406],[w208,w243,w265,w293,w297,w406],[w208,w256,w265,w297,w360,w406],[w208,w265,w279,w297,w360,w406],[w208,w265,w297,w330,w360,w406],[w208,w265,w297,w356,w386,w406],[w208,w265,w297,w360,w384,w406],[w209,w217,w265,w297,w360,w406],[w211,w214,w250,w297,w360,w406],[w212,w214,w250,w297,w360,w406],[w212,w214,w265,w297,w360,w366],[w212,w218,w265,w297,w360,w406],[w212,0xaf008f00af008f00,w265,w297,w360,w406],[w212,0xafaa8f88afaa8f88,w265,w297,w360,w406],[w212,w250,w297,w360,w406],[w212,w265,w285,w297,w401,w406],[w212,w265,w285,w360,w401,w406],[w212,w265,0xf0a0f080f0a0f080,w297,w360,w406],[w212,w265,w297,0xf5f0f7f0f5f0f7f0,w360,w406],[w212,w265,w297,0xfa00f800fa00f800,w360,w406],[w212,w265,w297,w340,w360,w406],[w212,w265,w297,w360,w366],[w212,w265,w297,w360,0xff50ff70ff50ff70,w406],[w212,w265,w297,w360,0xfffafff8fffafff8,w406],[w214,w216,w265,w285,w297,w406],[w214,0xaafa22f2aafa22f2,w265,w297,w360,w406],[w214,w218,w265,w297,w360,w406],[w214,0xae0c0c0cae0c0c0c,w265,w297,w360,w406],[w214,0xaeaa0c00aeaa0c00,w265,w297,w360,w406],[w214,0xaeee0cccaeee0ccc,w265,w297,w360,w406],[w214,w220,w243,w265,w297,w406],[w214,0xaf0f8c0caf0f8c0c,w265,w297,w360,w406],[w214,0xb3330000b3330000,w265,w297,w360,w406],[w214,0xb333a000b333a000,w265,w297,w360,w406],[w214,w225,w265,w297,w356,w360],[w214,0xb3bb0000b3bb0000,w265,w297,w360,w406],[w214,0xb3bba0aab3bba0aa,w265,w297,w360,w406],[w214,0xb3ffa0a0b3ffa0a0,w265,w297,w360,w406],[w214,w227,w265,w297,w387,w406],[w214,w228,w265,w294,w297,w360],[w214,0xbbb03330bbb03330,w265,w297,w360,w406],[w214,w229,w265,w297,w391,w406],[w214,0xc040cc44c040cc44,w265,w297,w360,w406],[w214,0xc040ccccc040cccc,w265,w297,w360,w406],[w214,w234,w249,w297,w360,w406],[w214,w234,w250,w297,w360,w406],[w214,w234,w265,w297,w360,w372],[w214,w236,w265,w297,w360,w371],[w214,0xc0eacceec0eaccee,w265,w297,w360,w406],[w214,0xc0eaeaeac0eaeaea,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_3 : LevelN true n26_T 5 n26_d5_3 :=
  levelStep_fast (nl := 61) (nx := n26_x4) (hintWords 256 8 [0xe040600000000,0xe083cbb3c090404,0x4306950304bc,0x97ba3c0000006f00,0xba380e000e3d00,0x27030307000907,0xcc75caa204000010,0x221313000300cdba,0x9030e1300242422,0xe080e04040e0447,0x6000b6030903043c,0x8e3dcb5a8e130eca,0x2209098e8e9a8e3d,0x222222b91a4d2222,0x984ccc0ecd09090b,0x301ab70377040404,0x92222223d132e00,0x5000009b809,0x1b1b6f2424001b00,0x1012424371b0909,0xe05010906242437,0x1ba806a81b2e0500,0x75370000c7aa1b09,0x756f75b1b02727ab,0x40e47476f6f1515,0x96013010e04040e,0x30eb5]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5_4 : List (List Nat) := [[w214,0xc400ccccc400cccc,w265,w297,w360,w406],[w214,w238,w265,w297,w360,w371],[w214,0xc4cc0000c4cc0000,w265,w297,w360,w406],[w214,0xc4ffc4c4c4ffc4c4,w265,w297,w360,w406],[w214,0xc888c000c888c000,w265,w297,w360,w406],[w214,0xc8c00000c8c00000,w265,w297,w360,w406],[w214,w239,w265,w294,w360,w406],[w214,0xc8c0faf0c8c0faf0,w265,w297,w360,w406],[w214,w243,0xcca0cca0cca0cca0,w265,w297,w406],[w214,w243,w265,w286,w352,w406],[w214,w243,w265,w293,w352,w406],[w214,w243,w265,w297,w330,w406],[w214,w243,w265,w297,0xfc50fc50fc50fc50,w406],[w214,w243,w265,w297,w361,w406],[w214,w243,w265,w297,w377,w406],[w214,w245,w265,w293,w297,w406],[w214,w245,w265,w297,w362,w406],[w214,0xcc080000cc080000,w265,w297,w360,w406],[w214,0xcc08ff0acc08ff0a,w265,w297,w360,w406],[w214,w247,w250,w297,w360,w408],[w214,w247,w251,w297,w360,w406],[w214,w247,w265,w297,w360,w372],[w214,w247,w297,w360,w366,w408],[w214,w248,w297,w356,w360,w408],[w214,w250,w265,w266,w297,w406],[w214,w250,w265,w334,w360,w406],[w214,w250,w297,w356,w360,w408],[w214,w250,w297,w360,w366,w408],[w214,w251,w297,w316,w360,w406],[w214,w252,w265,w297,w360,w378],[w214,w253,w265,w297,w360,w371],[w214,0xcc4c0000cc4c0000,w265,w297,w360,w406],[w214,w255,w297,w360,w406,w408],[w214,0xcc800000cc800000,w265,w297,w360,w406],[w214,0xcc808080cc808080,w265,w297,w360,w406],[w214,w256,w264,w297,w360,w406],[w214,w256,w265,w297,w356,w406],[w214,0xcc80ffa0cc80ffa0,w265,w297,w360,w406],[w214,w259,w265,w297,w360,w402],[w214,w260,w265,w297,w360,w371],[w214,w261,w264,w285,w297,w406],[w214,w261,w297,w360,0xfff3ccc0fff3ccc0,w406],[w214,w262,w265,w285,w297,w406],[w214,0xccc40000ccc40000,w265,w297,w360,w406],[w214,w263,w264,w297,w360,w406],[w214,w265,0xce0acc00ce0acc00,w297,w360,w406],[w214,w265,0xcf4fcc44cf4fcc44,w297,w360,w406],[w214,w265,0xd5c0ffc0d5c0ffc0,w297,w360,w406],[w214,w265,0xd5ffc0c0d5ffc0c0,w297,w360,w406],[w214,w265,0xdf5fcc00df5fcc00,w297,w360,w406],[w214,w265,0xeac0c0c0eac0c0c0,w297,w360,w406],[w214,w265,0xeaeec0cceaeec0cc,w297,w360,w406],[w214,w265,w278,w279,w297,w406],[w214,w265,0xeca00000eca00000,w297,w360,w406],[w214,w265,0xeca0a0a0eca0a0a0,w297,w360,w406],[w214,w265,w279,w297,w356,w406],[w214,w265,0xeca0eeaaeca0eeaa,w297,w360,w406],[w214,w265,0xeca0ffa0eca0ffa0,w297,w360,w406],[w214,w265,w282,w285,w297,w406],[w214,w265,0xeeaecc0ceeaecc0c,w297,w360,w406],[w214,w265,0xeeeaccc0eeeaccc0,w297,w360,w406],[w214,w265,0xf000c000f000c000,w360,w367,w406],[w214,w265,w285,w297,w397,w406],[w214,w265,w285,w360,w367,w406],[w214,w265,w285,w360,0xff0ffc0cff0ffc0c,w406],[w214,w265,w285,w360,w397,w406],[w214,w265,w287,w360,w369,w406],[w214,w265,w289,w360,w401,w406],[w214,w265,w290,w297,w371],[w214,w265,0xf050d050f050d050,w297,w359,w406],[w214,w265,w293,w297,w359,w406],[w214,w265,w293,w318,w360,w406],[w214,w265,0xf050fc54f050fc54,w297,w360,w406],[w214,w265,0xf050fcdcf050fcdc,w297,w360,w406],[w214,w265,0xf050ff50f050ff50,w300,w360,w406],[w214,w265,w297,0xf0f8fafaf0f8fafa,w360,w371],[w214,w265,w297,w301,w359,w406],[w214,w265,w297,0xf0faf2faf0faf2fa,w359,w406],[w214,w265,w297,w304,w360,w371],[w214,w265,w297,0xf2fa22aaf2fa22aa,w360,w406],[w214,w265,w297,w310,w404,w406],[w214,w265,w297,w313,w360,w371],[w214,w265,w297,0xf3510000f3510000,w360,w406],[w214,w265,w297,0xf351f050f351f050,w360,w406],[w214,w265,w297,0xf3730000f3730000,w360,w406],[w214,w265,w297,0xf373f050f373f050,w360,w406],[w214,w265,w297,w316,w356,w404],[w214,w265,w297,w316,w360,w363],[w214,w265,w297,w316,w360,w366],[w214,w265,w297,w316,w360,w374],[w214,w265,w297,0xf3fb00aaf3fb00aa,w360,w406],[w214,w265,w297,0xf444fcccf444fccc,w360,w406],[w214,w265,w297,0xf4fc44ccf4fc44cc,w360,w406],[w214,w265,w297,w323,w407],[w214,w265,w297,0xf500fdccf500fdcc,w360,w406],[w214,w265,w297,0xf5310000f5310000,w360,w371],[w214,w265,w297,0xf5f0ff00f5f0ff00,w360,w406],[w214,w265,w297,w325,w360,w371],[w214,w265,w297,0xf5fd00ccf5fd00cc,w360,w406],[w214,w265,w297,0xf5ffc4ccf5ffc4cc,w360,w406],[w214,w265,w297,0xf7330000f7330000,w360,w406],[w214,w265,w297,0xf733f500f733f500,w360,w406],[w214,w265,w297,0xf777f000f777f000,w360,w406],[w214,w265,w297,0xf7c0f7c0f7c0f7c0,w360,w406],[w214,w265,w297,0xf7f07700f7f07700,w360,w406],[w214,w265,w297,w327,w356,w360],[w214,w265,w297,w329,w382,w406],[w214,w265,w297,0xf800f8f8f800f8f8,w360,w406],[w214,w265,w297,0xf830f830f830f830,w360,w406],[w214,w265,w297,0xf8880000f8880000,w360,w406],[w214,w265,w297,0xf888f000f888f000,w360,w406],[w214,w265,w297,0xf888faaaf888faaa,w360,w406],[w214,w265,w297,0xf888ff88f888ff88,w360,w406],[w214,w265,w297,0xf8f08800f8f08800,w360,w406],[w214,w265,w297,w334,w360,w371],[w214,w265,w297,0xf8ff8888f8ff8888,w360,w406],[w214,w265,w297,w336,w387,w406],[w214,w265,w297,0xfa00f0f0fa00f0f0,w360,w406],[w214,w265,w297,0xfa32f030fa32f030,w360,w406],[w214,w265,w297,0xfaaaf222faaaf222,w360,w406],[w214,w265,w297,w340,w360,w406],[w214,w265,w297,w342,w360,w408],[w214,w265,w297,0xfaf03230faf03230,w360,w406],[w214,w265,w297,0xfaf0c8c0faf0c8c0,w360,w406],[w214,w265,w297,0xfaf2f0f0faf2f0f0,w360,w371],[w214,w265,w297,w344,w360,w371],[w214,w265,w297,0xfbaaf300fbaaf300,w360,w406],[w214,w265,w297,w347,0xfca0fca0fca0fca0,w406],[w214,w265,w297,0xfcf0f0f0fcf0f0f0,w360,w371],[w214,w265,w297,0xfdf5cc00fdf5cc00,w360,w406],[w214,w265,w297,w356,w386,w408],[w214,w265,w297,w357,w386,w406],[w214,w265,w297,w359,0xff0ace0aff0ace0a,w406],[w214,w265,w297,w359,w362,w406],[w214,w265,w297,w359,w385,w406],[w214,w265,w297,w359,w386,w406],[w214,w265,w297,w360,0xff080808ff080808,w406],[w214,w265,w297,w360,w361,w408],[w214,w265,w297,w360,0xff0a3302ff0a3302,w406],[w214,w265,w297,w360,0xff0acc08ff0acc08,w406],[w214,w265,w297,w360,w371,0xff3b0a0aff3b0a0a],[w214,w265,w297,w360,w371,0xff3f0c0cff3f0c0c],[w214,w265,w297,w360,w371,0xffbb8888ffbb8888],[w214,w265,w297,w360,0xff4c4c4cff4c4c4c,w406],[w214,w265,w297,w360,0xff5d0c0cff5d0c0c,w406],[w214,w265,w297,w360,w377,w408],[w214,w265,w297,w360,0xff5fcc4cff5fcc4c,w406],[w214,w265,w297,w360,0xff8f8888ff8f8888,w406],[w214,w265,w297,w360,w383,w408],[w214,w265,w297,w360,0xffa03320ffa03320,w406],[w214,w265,w297,w360,0xffa0b3a0ffa0b3a0,w406],[w214,w265,w297,w360,0xffa0cc80ffa0cc80,w406],[w214,w265,w297,w360,w385,w406],[w214,w265,w297,w360,0xffa2a2a2ffa2a2a2,w406],[w214,w265,w297,w360,0xffc4c4c4ffc4c4c4,w406],[w214,w265,w297,w360,w405,w408],[w214,w265,w297,w360,0xfff5ccc4fff5ccc4,w406],[w214,w265,w297,w360,0xfff88888fff88888,w406],[w214,w265,w297,w367,w401,w406],[w214,w265,w299,w360,w386,w406],[w214,w265,w333,w360,w401,w406],[w214,w297,w312,w317,w360,w406],[w214,w343,w354,w360,w406],[w215,w265,w297,w360,w401,w406],[w230,w265,w297,w341,w360,w406],[w265,w285,w297,w338,w360,w406],[w265,w285,w297,w340,w360,w406],[w265,w289,w297,w341,w360,w406],[w265,w297,w313,w341,w360,w406],[w265,w297,w314,w341,w360,w406],[w265,w297,0xf5a0ffa0f5a0ffa0,w360,w406],[w265,w297,0xf7a0f7a0f7a0f7a0,w360,w406],[w265,w297,0xf850f850f850f850,w360,w406],[w265,w297,0xfa50f050fa50f050,w360,w406],[w265,w297,w340,w360,w406],[w265,w297,w345,w360,w388,w406],[w265,w334,w360,w386,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_4 : LevelN true n26_T 5 n26_d5_4 :=
  levelStep_fast (nl := 61) (nx := n26_x4) (hintWords 256 8 [0x3213130e5d0e0000,0x8c3010eb4b30e07,0x1b20301080e0301,0xe0413040e000e0e,0x40e0413040e040e,0x454504af0404ae04,0xea407a404070545,0x5a79f0303450703,0xe0000080e00080e,0x505040304000703,0x3b463b05023b0505,0xe030e1b45030e,0x9907040400030403,0x4000e220e,0x30403220e0422,0x31b040e090004,0xe012e2e0406bf09,0x403a90503030604,0xac0304040001080e,0xe0e040e040e0e01,0x3040404000e0109,0xb5d05053d3d0904,0x6f0e055d5d5d0505,0x70e0e75a6736fc9,0x1b2e0e0e381b3838,0xe0e223730223822,0x382238751b372222,0x22cc0e0e38cb22]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := ((n26_d5_0 ++ n26_d5_1) ++ (n26_d5_2 ++ (n26_d5_3 ++ n26_d5_4)))
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := (LevelN_append (LevelN_append n26_l5_0 n26_l5_1) (LevelN_append n26_l5_2 (LevelN_append n26_l5_3 n26_l5_4)))
def n26_x5 := toC16 n26_d5
theorem n26_len5 : 945 = n26_d5.length := by decide +kernel
def n26_d6_0 : List (List Nat) := [[w0,w214,w265,w297,w360,w366],[w1,w5,w214,w265,w297,w360,w406],[w1,w13,w214,w265,w297,w360,w406],[w1,w16,w53,w265,w297,w360,w406],[w1,w16,w66,w214,w297,w360,w406],[w1,w16,w195,w265,w297,w360,w406],[w1,w28,w66,w214,w297,w360,w406],[w1,w28,w79,w214,w265,w297,w406],[w1,w28,w79,w214,w265,w360,w406],[w1,w28,w214,w250,w297,w360,w406],[w1,w28,w214,w265,w285,w360,w406],[w1,w28,w214,w265,w297,w401,w406],[w1,w51,w214,w265,w297,w360,w406],[w1,w53,w182,w265,w297,w360,w406],[w1,w60,w214,w265,w297,w360,w406],[w1,w60,w265,w285,w297,w360,w406],[w1,w60,w265,w297,w360,w406],[w1,w66,w182,w214,w297,w360,w406],[w1,w66,w190,w214,w297,w360,w406],[w1,w66,w195,w214,w297,w360,w406],[w1,w66,w214,w285,w297,w360,w406],[w1,w66,w214,w297,w312,w360,w406],[w1,w66,w214,w297,w316,w360],[w1,w66,w214,w297,w360,w365,w406],[w1,w72,w214,w285,w297,w360,w406],[w1,w72,w214,w297,w360,w406],[w1,w79,w214,w265,w285,w297,w406],[w1,w79,w214,w265,w360,w401,w406],[w1,w91,w214,w265,w285,w297,w360],[w1,w91,w214,w265,w297,w360],[w1,w127,w182,w214,w297,w360,w406],[w1,w127,w214,w297,w360,w406],[w1,w133,w214,w265,w297,w360,w406],[w1,w138,w265,w297,w360,w401,w406],[w1,w146,w214,w265,w297,w360,w406],[w1,w181,w214,w265,w297,w360,w406],[w1,w182,w195,w265,w297,w360,w406],[w1,w187,w214,w265,w297,w360,w406],[w1,w197,w214,w265,w297,w360,w406],[w1,w205,w214,w265,w297,w360,w406],[w1,w205,w265,w297,w360,w401,w406],[w1,w205,w265,w297,w360,w406],[w1,w214,w250,w297,w360,w406],[w1,w214,w265,w285,w297,w401,w406],[w1,w214,w265,w285,w360,w401,w406],[w1,w214,w265,w293,w297,w360,w406],[w1,w214,w265,w297,w301,w360,w406],[w1,w214,w265,w297,w323,w360,w406],[w1,w214,w265,w297,w343,w360,w406],[w1,w214,w265,w297,w360,w362,w406],[w1,w214,w265,w297,w360,w386,w406],[w1,w265,w285,w297,w341,w360,w406],[w3,w205,w265,w297,w360,w406],[w3,w214,w265,w297,w362,w406],[w4,w138,w265,w297,w360,w406],[w4,w205,w265,w297,w360,w406],[w5,w107,w214,w265,w297,w360,w406],[w5,w214,w264,w265,w297,w360,w406],[w5,w214,w265,w297,w360,w406,w408],[0xa0a0a000a0a0a,w214,w265,w297,w356,w360,w406],[0xaaaaa000aaaaa,w214,w265,w297,w360,w393,w406],[w6,w25,w214,w265,w297,w360,w406],[w6,w214,w265,w297,w356,w360,w406],[w7,w214,w265,w297,w360,w393,w406],[w7,w214,w265,w297,w360,w401,w406],[w7,w214,w265,w297,w360,w406],[w8,w122,w214,w265,w297,w360,w406],[w9,w156,w214,w265,w297,w360,w406],[w10,w25,w214,w265,w297,w360,w406],[w10,w214,w265,w297,w356,w360,w406],[w11,w214,w265,w297,w360,w371],[w11,w214,w265,w297,w360,w371,w406],[w12,w16,w214,w265,w297,w360,w406],[w12,w214,w265,w297,w360,w374,w406],[w12,w214,w265,w297,w360,w406],[w13,w82,w214,w265,w360,w406],[w13,w107,w214,w265,w297,w360,w406],[w13,w214,w243,w265,w297,w406],[w13,w214,w264,w265,w297,w360,w406],[w13,w214,w265,w297,w360,w406,w408],[w14,w214,w265,w297,w360,w366,w406],[w15,w214,w243,w265,w297,w406],[w16,w19,w214,w265,w297,w360,w406],[w16,w24,w167,w265,w297,w406],[w16,w24,w208,w265,w297,w406],[w16,w25,w214,w265,w297,w360,w406],[w16,w53,w82,w265,w360,w406],[w16,w53,w107,w265,w297,w360,w406],[w16,w53,w243,w265,w297,w406],[w16,w53,w264,w265,w297,w360,w406],[w16,w53,w265,w297,w360,w406,w408],[w16,w65,w214,w265,w297,w360,w406],[w16,w66,w82,w214,w265,w360,w406],[w16,w66,w167,w265,w297,w360,w406],[w16,w66,w208,w265,w297,w360,w406],[w16,w66,w214,w243,w265,w297,w406],[w16,w66,w214,w297,w360,w406,w408],[w16,w82,w167,w265,w297,w360,w406],[w16,w82,w208,w265,w297,w360,w406],[w16,w82,w214,w243,w265,w297,w406],[w16,w83,w214,w265,w360,w406],[w16,w84,w214,w265,w297,w360,w406],[w16,w84,w214,w265,w360,w406],[w16,w107,w195,w265,w297,w360,w406],[w16,w107,w214,w265,w297,w356,w360],[w16,w107,w214,w265,w297,w360,w374],[w16,w109,w214,w265,w297,w360,w406],[w16,w110,w214,w265,w297,w360,w406],[w16,w114,w214,w243,w265,w297,w406],[w16,w114,w214,w265,w297,w360,w406],[w16,w122,w265,w297,w360,w406],[w16,w137,w265,w297,w406],[w16,w156,w265,w297,w360,w406],[w16,w167,w243,w265,w297,w360,w406],[w16,w167,w243,w265,w297,w406],[w16,w167,w265,w297,w356,w360,w406],[w16,w195,w264,w265,w297,w360,w406],[w16,w195,w265,w297,w360,w406,w408],[w16,w208,w243,w265,w297,w360,w406],[w16,w208,w243,w265,w297,w406],[w16,w208,w265,w297,w356,w360,w406],[w16,w214,w234,w265,w297,w360,w406],[w16,w214,w243,w258,w265,w297,w406],[w16,w214,w243,w265,w297,w352,w406],[w16,w214,w243,w265,w297,w374,w406],[w16,w214,w245,w265,w297,w406],[w16,w214,w252,w265,w297,w360,w406],[w16,w214,w265,w297,w299,w360,w406],[w16,w214,w265,w297,w316,w360,w406],[w16,w214,w265,w297,w318,w360,w406],[w16,w214,w265,w297,w347,w406],[w16,w214,w265,w297,w356,w360,w408],[w16,w214,w265,w297,w359,w406],[w16,w214,w265,w297,w360,w374,w408],[w16,w214,w265,w297,w360,w375,w406],[w16,w214,w265,w300,w360,w406],[w16,w238,w265,w297,w360,w406],[w16,w265,w297,w325,w360,w406],[w16,w265,w297,w334,w360,w406],[w16,w265,w297,w344,w360,w406],[w17,w214,w265,w297,w359,w406],[w18,w24,w214,w265,w297,w356,w406],[w18,w24,w214,w265,w297,w406],[w18,w25,w214,w265,w297,w360,w406],[w18,w31,w214,w265,w297,w360,w406],[w18,w53,w265,w297,w356,w360,w406],[w18,w66,w214,w265,w297,w360,w406],[w18,w82,w214,w265,w297,w360,w406],[w18,w107,w214,w265,w297,w356,w360],[w18,w167,w265,w297,w356,w360,w406],[w18,w208,w265,w297,w356,w360,w406],[w18,w214,w233,w265,w297,w360,w406],[w18,w214,w243,w265,w297,w406],[w18,w214,w265,w294,w297,w360,w406],[w18,w214,w265,w297,w356,w360,w408],[w18,w214,w265,w297,w360,w398,w406],[w19,w214,w265,w297,w360,w406],[w20,w82,w214,w265,w360,w406],[w21,w214,w234,w265,w297,w360,w406],[w22,w25,w214,w265,w297,w360,w406],[w23,w28,w214,w265,w297,w360,w406],[w23,w214,w265,w297,w360,w366,w406],[w23,w214,w265,w297,w360,w406],[w24,w25,w214,w265,w297,w360,w371],[w24,w28,w82,w214,w265,w406],[w24,w42,w214,w265,w297,w360,w406],[w24,w52,w214,w265,w297,w360,w406],[w24,w53,w82,w214,w265,w360,w406],[w24,w53,w214,w265,w297,w356,w406],[w24,w60,w214,w265,w297,w406],[w24,w60,w265,w297,w406],[w24,w66,w195,w214,w265,w297,w406],[w24,w66,w214,w265,w297,w312,w406],[w24,w82,w195,w214,w265,w297,w406],[w24,w82,w214,w265,w290,w297,w406],[w24,w91,w214,w265,w297,w406],[w24,w153,w167,w214,w265,w297,w406],[w24,w153,w214,w265,w297,w406],[w24,w167,w214,w265,w285,w297,w406],[w24,w184,w214,w265,w297,w360,w406],[w24,w190,w214,w265,w297,w360,w406],[w24,w194,w214,w265,w297,w406],[w24,w208,w214,w265,w285,w297,w406],[w24,w214,w238,w265,w297,w360,w406],[w24,w214,w242,w265,w297,w360,w371],[w24,w214,w265,w290,w297,w406],[w24,w214,w265,w297,w312,w406],[w24,w214,w265,w297,w323,w406],[w24,w214,w265,w297,w325,w360,w406],[w24,w214,w265,w297,w334,w360,w406],[w24,w214,w265,w297,w344,w360,w406],[w24,w214,w265,w297,w356,w371]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x802005405810,0x600c00400808,0xe00405400000,0x5012038018ae,0xe00635007024,0x401034007006,0x5060038058a8,0x61300f802844,0x9f01a0200200e,0x100228003805,0x728001004001,0x401002448804,0xb01c00cbb00e,0xe0080200480e,0xb01c0380180b,0x4433601c0700b,0x4412a1103a807,0xe01602c07096,0x3006002022044,0x700a01403808,0x4412811022044,0x4408811022044,0x800a02c1b008,0x970062503b015,0x31241d854805,0x6700600c01803,0x300600c1f07c,0x30062a41f003,0x400e01c03805,0xd1360344a89d,0x801a01c03807,0x520a401c03808,0x9c01a03402004,0x400e0140200d,0x9614400c03807,0x2430222444d80d,0x701002006811,0x401a0104d007,0xa101a0344b80d,0xe01c03807091,0xe01c0d002008,0x340680381a00e,0x80680d00400e,0x340080101a835,0x340680d052034,0x356c00c1a034,0xa70080215a808,0x10de01404850,0x500609162801,0xe00e01403803,0x408803801b20,0xe004298018a5,0x32a01c09002b21,0xe01c02c07003,0x867e03801806,0xe01c00c0300e,0x501203803006,0x100209002809,0x600c03837b55,0x2400a0901200e,0x504802404809,0x2e00200417005,0x2407c0f812024,0x2404809012024,0x100209db3827,0x2704e02013801,0x2704e00400808,0xa304e09c02004,0x3d413e09c13827,0xe01628450007,0x4401000ded003,0x9e0062604c804,0x3e00a00c04803,0x700e00df7803,0x912601022005,0x40b00602401805,0x3200a0242e824,0x41b00600401801,0x10110c007006,0x42600600401c14,0x70eb0e003824,0xa20ea1104e874,0x60040181700e,0x2405c0380702e,0x505c0141202e,0x500a01402809,0x240020040082e,0x105c09002824,0x3200403800801,0x320660c80700e,0x3200a01404805,0x3306400400801,0x20c819005,0x700de00001002,0x50120143886f,0x100a01402809,0x100200400801,0x50e21bc01002,0x900a01402801,0x600c03800801,0x240480901200e,0x501201404805,0x100201402805,0x600200400801,0x500a09012006,0x100202404805,0x2400803935804,0x244d200d31804,0x47780380180e,0xe85800c123bd,0x601d0b402004,0x2e0022b004805,0x80040380000b,0x11c00646089841,0x35b0042c057809,0x2300800401815,0x91640505b801,0x2300201001808,0x141702cc5a801,0xb701c0000000e,0x301202401814,0x100600400803,0x117201002014,0x3e07c0505a001,0x140280500a0b6,0x65006a6803814,0x2f200e2f45f001,0x322c00061001,0x171880382091b,0xc400431400803,0x3dc00aebc01803,0x100200c028aa,0x618a01803003,0x300200001006,0xc600403800803,0x400606007002,0xca03003807000,0x181920380c004,0xe000000070c8,0x90120200c0c9,0x300200401808,0xcb0080100c00e,0x1818e0600700e,0x1ff0100600c018,0x843202005808,0x3006000c01805,0x50160f004008,0x519802c1e005,0x30080393a004,0xce00203803267,0x473200409801,0x39f00201400804,0x500404c17013,0x100200809805,0xe00603866005,0x3b1008018073b0,0x400803a11003,0xcd01001807423,0xb002000008cf,0x1300234c0580e,0x10080100b801,0x1802606000805,0xe00000c00801,0x800002000,0x700801002022,0x2204401002022,0x4406011022,0x2202608803800,0x2204401803022,0x300bc0c018,0x1c03801c0e000,0x1c0380700d81c,0x1c03807073047,0x180300700e013,0xe00c0180d81b,0x11700605c02003,0xd600200407000,0x3000a02018007,0xa01402805,0x3000a37c18000,0xd800a01418030,0x501c02c22005,0x500e04c038d9,0x500a60002807,0x1302601c02805,0x502639c09807,0x500a01474813,0x44016038220d8,0x5016038c080e,0x1e101c0146d030,0x50000380480e,0x3005e024d5005,0xe366010071e2,0xe3c637418000,0x18060038da003,0x13c83706d8e5,0x671ba064099b6,0x23800a6f4019b9,0x3001c0f00180e,0x3c0060391c830,0x23a1bc0c00000e,0xd803204c66001,0x501201512005,0x1800600c02816,0x300601402805,0x180780c018018,0x3c00a0f002805,0x23c01c0140c018,0x90123340480e,0x3006000007230,0xe001234512809,0x2f00801017855,0x30060600b86d,0x2f05e0c018018,0x180da1b4368e0,0x60080bc17818,0x102e01c0080e,0x101c00c0700e,0x401c0bc0700e,0x101c0013b818,0x1c00002007,0x1950405c00807,0x1701c00c07013,0x701c00144003,0xe53a0380700e,0x3006003807017,0x717a01c038e2,0x181b606000000,0xe01c0600c018,0xe01c03807007,0xe01c0380700e,0xe01c038072bd,0x700e01c03807,0x700e01c038e4,0x1b00e01c03807,0x8a11406c6e08a,0x1b11406c4508a,0x2f501c038070de,0x1c0380b80e,0x700e0c018000,0x180300600700e,0x1700806071818,0x2200e01c0000e,0x700801002007,0x400804c0b813,0x18026c1409813,0x1300e00000007,0x1802604c75019,0x181ba0bc11022,0x701c05c0182f,0xe008358178e3,0xe67603802006,0x100e38002806,0x700e0380b803,0x1300e01c0e007,0x13026d8009817,0x700e04c09807,0x130263ac0c013,0x170060700e019,0x38f01c01c0000e,0x701c001c480e,0x100e01c03807,0x1310ee7400b9b,0x1303201c00819,0x400e1e403807,0x18030e8067004,0x2f00e00000007,0x180303643d02f,0x1c00c00801,0xe012038048d0,0xe01c000183d9,0x3ea006f8c073eb,0x100a39407000,0x901cf6004807,0x701c001f200e,0x2f00801002807,0x500a01402805,0x1800600c02807,0x700a0141782f,0x1803001c00000,0x700205c00801,0x2f00801017807,0x807ae2b1ee8cf,0x1800600c0c007,0x71b41b01782f,0x1803001c00000,0xe01c00c00801,0x40d8cec0080e,0x700001c0000e,0x1800600c02807,0x57b601404805,0x1800600c02807,0x70600c00c018,0x1803001c03805,0xe01c03802807,0x4b01c02c0700e,0xb0000000700e,0xe101601c05807,0xb0be39c18030,0xe01c02c070df,0xe91ae02c0580e,0x300600000005e,0xe01c03803807,0xe0440380700e,0xe87a0c00700e,0xc01104d,0x2201c038110ea,0x301d801c03822,0xe01c0381800e,0xe807003a1f030,0xe01c06c75830,0xe01c1801b,0x405e01c03800,0xad7bc34817804,0x303001c363d6,0x6c05e0bc0c003,0x700e1b0038ed,0x1805e01c0c018,0x700600c03807,0x500a01002007,0x700400800801,0x180300080c007,0xe03006023802,0x11600600002003,0xee00406007002,0x1c00807007,0x701c00804147,0x1e501c01c07000,0xe0100240480e,0xb01c3c40c002,0xe0120200280e,0x60081e002,0xee0303c00380e,0x700e03800003,0x9010039c800e,0x700e03801008,0x500801003807,0x700e06000805,0x130261240c013,0xf01c06003818,0x20120200400e,0x21de0601e80e,0xe00a02401007,0x201c01407000,0x1801c0000000e,0x901006002004,0xc04009,0xe00801007003,0x180300600c018,0xb01003404018,0x800a0200a808,0x801000c01803,0x38d006e2c03808,0x322802479801,0x100a0207a11a,0x801201001810,0x100083e00a801,0xe1ec0547b801,0x151ee03800000,0x301000c01808,0x1500200c00801,0x10023e402004,0x1502a0547a815,0x300611401815,0x500a01402803,0x500a0140a805,0x500a0b00280d,0x100e03802805,0x15f04202c0480e,0x19f01c08803801,0x12f008407001,0x17d00a0140d807,0x50065f010809,0x4700e12010805,0x500a01402805,0x500a01c03805,0x100801003807,0x208e12023801,0x500a01401047,0x208e00823805,0x700a01402805,0x500a01403807,0x500a01402805,0x4708811c02805,0x500a01402848,0x509011c22047,0x4408801402805,0x500a01422044,0x4700c01c03005,0xfc00202403805,0x508e01803806,0x21c01202402805,0x500a0147f001,0x4700a01403807,0x100201002047,0x501a03403807,0x101c03807005,0xe01c01c2a804,0x400407803807,0x400801003807,0x1e00e01403804,0x4700e40811022,0xa01c0059580e,0x100eca01a00e,0xe0021ac07047,0x340160240701a,0x1e08e00403b2f,0x202c01c03807,0x70080100c007,0x1b03601803805,0x4708e01c00b77,0x900e03807001,0x10bee481080b,0xc00600c01807,0x700a01c03805,0x500a01402805,0x4700e01dea80d,0x10080107f807,0x500e00403807,0x500a01403807,0x700e01402807,0x40083f403847,0xe01a01c00801,0x500a01c0380e,0x3ee07601403805,0x700a01402805,0x400a01c02807,0x10000e00400804,0x21016005f9801,0x71f60102f3f2,0x4d00202403001,0x228060c5fe800,0x100e01811004,0x3180e00404801,0x100e06c01c0e,0x300600c01801,0x200400c01803,0x500600c01803,0xc01805]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_1 : List (List Nat) := [[w24,w214,w265,w297,w356,w398,w406],[w24,w214,w265,w297,w366,w406],[w24,w214,w265,w297,w374,w406],[w25,w28,w214,w265,w297,w360,w406],[w25,w31,w214,w265,w297,w360,w406],[w25,w53,w214,w265,w297,w360,w406],[w25,w66,w214,w297,w356,w360,w406],[w25,w66,w214,w297,w360,w406],[w25,w107,w214,w297,w356,w360],[w25,w167,w214,w297,w356,w360,w406],[w25,w167,w214,w297,w360,w406],[w25,w182,w214,w265,w297,w360,w406],[w25,w199,w214,w265,w297,w360,w406],[w25,w214,w265,w291,w297,w360,w406],[w25,w214,w265,w297,w304,w360,w406],[w25,w214,w265,w297,w356,w360,w371],[w25,w214,w265,w297,w360,w371],[w25,w214,w265,w297,w360,w398,w406],[w25,w214,w265,w297,w360,w401,w406],[w26,w214,w243,w265,w297,w406],[w28,w30,w214,w265,w297,w360,w406],[w28,w66,w214,w243,w265,w297,w406],[w28,w66,w214,w297,w360,w406,w408],[w28,w79,w107,w214,w265,w297,w406],[w28,w79,w107,w214,w265,w360,w406],[w28,w79,w214,w264,w265,w297,w406],[w28,w79,w214,w264,w265,w360,w406],[w28,w79,w214,w265,w297,w406,w408],[w28,w79,w214,w265,w360,w406,w408],[w28,w82,w92,w214,w265,w360,w406],[w28,w82,w167,w214,w265,w360,w406],[w28,w82,w184,w214,w265,w360,w406],[w28,w82,w208,w214,w265,w360,w406],[w28,w82,w214,w234,w265,w360,w406],[w28,w82,w214,w243,w265,w297,w406],[w28,w82,w214,w243,w265,w360,w406],[w28,w82,w214,w243,w265,w406],[w28,w82,w214,w250,w265,w360,w406],[w28,w82,w214,w265,w290,w360,w406],[w28,w82,w214,w265,w356,w360,w406],[w28,w82,w214,w265,w360,w366,w406],[w28,w82,w214,w265,w360,w406],[w28,w84,w214,w265,w360,w406],[w28,w91,w214,w265,w360,w406],[w28,w92,w214,w265,w360,w406],[w28,w97,w214,w243,w265,w297,w406],[w28,w107,w214,w265,w285,w360,w406],[w28,w107,w214,w265,w297,w356,w360],[w28,w107,w214,w265,w297,w360,w366],[w28,w107,w214,w265,w297,w401,w406],[w28,w111,w214,w265,w297,w360,w406],[w28,w112,w214,w265,w297,w360,w406],[w28,w114,w214,w243,w265,w297,w406],[w28,w114,w214,w265,w297,w360,w406],[w28,w122,w214,w265,w297,w360,w406],[w28,w137,w208,w214,w265,w297,w406],[w28,w137,w214,w265,w297,w406],[w28,w156,w214,w265,w297,w360,w406],[w28,w166,w214,w265,w297,w360,w406],[w28,w167,w208,w265,w297,w360,w406],[w28,w167,w214,w243,w265,w297,w406],[w28,w167,w214,w265,w334,w360,w406],[w28,w168,w214,w265,w297,w360,w406],[w28,w170,w265,w297,w360,w406],[w28,w171,w265,w297,w360,w406],[w28,w193,w265,w297,w360,w406],[w28,w208,w214,w243,w265,w297,w406],[w28,w209,w265,w297,w360,w406],[w28,w210,w265,w297,w360,w406],[w28,w211,w214,w265,w297,w360,w406],[w28,w212,w214,w265,w297,w360,w406],[w28,w212,w265,w297,w360,w406],[w28,w213,w265,w297,w360,w406],[w28,w214,w234,w265,w297,w360,w406],[w28,w214,w243,w250,w265,w297,w406],[w28,w214,w243,w265,w266,w297,w406],[w28,w214,w243,w265,w294,w406],[w28,w214,w243,w265,w297,w352,w406],[w28,w214,w243,w265,w297,w366,w406],[w28,w214,w243,w265,w297,w406],[w28,w214,w245,w265,w297,w406],[w28,w214,w247,w265,w297,w360,w406],[w28,w214,w250,w297,w360,w406,w408],[w28,w214,w261,w265,w297,w406],[w28,w214,w264,w265,w285,w360,w406],[w28,w214,w264,w265,w297,w401,w406],[w28,w214,w265,w266,w297,w406],[w28,w214,w265,w273,w297,w406],[w28,w214,w265,w285,w360,w406,w408],[w28,w214,w265,w297,w316,w360,w406],[w28,w214,w265,w297,w347,w406],[w28,w214,w265,w297,w356,w360,w408],[w28,w214,w265,w297,w359,w406],[w28,w214,w265,w297,w360,w366,w408],[w28,w214,w265,w297,w360,w367,w406],[w28,w214,w265,w297,w401,w406,w408],[w28,w214,w265,w298,w360,w406],[w28,w214,w265,w299,w360,w406],[w28,w214,w265,w300,w360,w406],[w28,w214,w265,w334,w360,w406],[w29,w214,w265,w297,w359,w406],[0xf0aafa00f0aafa,w214,w265,w297,w360,w406],[w30,w214,w265,w297,w360,w406],[w31,w82,w214,w265,w356,w360,w406],[w31,w82,w214,w265,w360,w406],[w31,w107,w214,w265,w297,w356,w360],[w31,w214,w243,w265,w297,w406],[w31,w214,w265,w297,w356,w360,w408],[0xf0fff000f0fff0,w214,w265,w297,w360,w406],[w32,w214,w265,w297,w316,w360,w406],[w35,w42,w214,w265,w297,w360,w406],[w35,w52,w214,w265,w297,w360,w406],[w35,w53,w82,w214,w265,w360,w406],[w35,w53,w214,w243,w265,w297,w406],[w35,w82,w214,w265,w290,w297,w406],[w35,w97,w214,w243,w265,w297,w406],[w35,w137,w208,w214,w265,w297,w406],[w35,w137,w214,w265,w297,w406],[w35,w184,w214,w265,w297,w360,w406],[w35,w190,w214,w265,w297,w360,w406],[w35,w214,w238,w265,w297,w360,w406],[w35,w214,w243,w265,w297,w352,w406],[w35,w214,w265,w290,w297,w406],[w35,w214,w265,w297,w325,w360,w406],[w35,w214,w265,w297,w334,w360,w406],[w35,w214,w265,w297,w344,w360,w406],[w36,w53,w214,w265,w297,w406],[w36,w214,w265,w297,w356],[w37,w214,w265,w297,w356,w360],[0xffff0000ffff00,w214,w265,w297,w360],[0x20a020a020a020a,w214,w243,w265,w297,w360,w406],[0x2aa02aa02aa02aa,w214,w265,w297,w347,w406],[w38,w114,w214,w265,w297,w360,w406],[w38,w214,w243,w265,w297,w360,w406],[w39,w122,w214,w265,w297,w360,w406],[w39,w208,w214,w265,w297,w360,w406],[0x5000f0005000f00,w208,w214,w265,w297,w360,w406],[0x700070007000700,w167,w214,w265,w297,w360,w406],[w41,w156,w214,w265,w297,w360,w406],[w41,w167,w214,w265,w297,w360,w406],[w42,w214,w243,w265,w297,w360,w406],[w42,w214,w265,w294,w360,w406],[w42,w214,w265,w297,w356,w360,w406],[w43,w67,w214,w265,w297,w360,w406],[w43,w67,w214,w297,w360,w406],[w44,w66,w214,w265,w297,w360,w406],[w44,w214,w265,w297,w316,w360,w406],[w45,w214,w265,w297,w360,w406],[w46,w72,w214,w265,w297,w360,w406],[w47,w66,w214,w265,w297,w360,w406],[w47,w66,w265,w297,w312,w360,w406],[w47,w66,w265,w297,w360,w406],[w47,w265,w297,w360,w406],[w50,w214,w265,w297,w360,w406],[w51,w107,w214,w265,w297,w360,w406],[w51,w214,w264,w265,w297,w360,w406],[w51,w214,w265,w297,w360,w406,w408],[w52,w214,w243,w265,w297,w360,w406],[w52,w214,w265,w297,w356,w360,w406],[w53,w82,w214,w243,w265,w360,w406],[w53,w82,w214,w265,w356,w360,w406],[w53,w97,w243,w265,w297,w360,w406],[w53,w107,w182,w265,w297,w360,w406],[w53,w107,w214,w265,w297,w356,w360],[w53,w114,w214,w265,w297,w360,w406],[w53,w182,w264,w265,w297,w360,w406],[w53,w182,w265,w297,w360,w406,w408],[w53,w214,w242,w265,w297,w360,w406],[w53,w214,w243,w265,w294,w360,w406],[w53,w214,w243,w265,w297,w356,w406],[w53,w214,w244,w265,w297,w360,w406],[w53,w214,w245,w265,w297,w360,w406],[w53,w214,w265,w294,w356,w360,w406],[w53,w214,w265,w297,w356,w360,w408],[w53,w214,w265,w297,w357,w360,w406],[w53,w214,w265,w297,w359,w360,w406],[w53,w214,w265,w297,w359,w406],[w53,w214,w265,w297,w360,w371],[w53,w214,w265,w297,w360,w371,w406],[w53,w214,w265,w297,w360,w407],[w54,w214,w243,w265,w297,w360,w406],[w54,w214,w265,w297,w356,w360,w406],[w55,w91,w214,w265,w297,w360,w406],[w57,w82,w214,w265,w297,w360,w406],[w57,w82,w265,w290,w297,w360,w406],[w57,w82,w265,w297,w360,w406],[w57,w265,w297,w360,w406],[w60,w66,w265,w297,w360,w406],[w60,w72,w265,w297,w360,w406],[w60,w82,w265,w297,w360,w406],[w60,w91,w265,w297,w360,w406],[w60,w107,w214,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_1 : LevelN true n26_T 6 n26_d6_1 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x100a00880823,0x100200c01815,0x400400801002,0x500e0540a804,0x100200402805,0x100200c01818,0x203001c0c018,0x1803001002018,0x100200402805,0x80120100a003,0x722a00c00801,0x14800802401808,0x11400601402808,0xe01602c07007,0x320601404009,0x700e00c02007,0x800e0200391d,0x820841c04007,0x10320c01002003,0x700e00c01910,0x300641401803,0x300600c23003,0x300600c01803,0x4521010c21803,0x700801c01803,0x71dc10485807,0x4100e00000000,0x10f00643800000,0x720647801803,0x321400c01807,0xd60821048690c,0xbf65803801803,0x80120380000e,0x21a42401805,0x300ed002080e,0x515e0200490e,0x91e841003803,0x700641def808,0x300600c01807,0x308a00c22803,0x45680018030c4,0x5160f7c02803,0x300600c01803,0x10600600c87803,0x300611401845,0x401001404803,0x4122201401809,0x801242001918,0x100600402015,0x100646420912,0x400205000813,0x500200402004,0x30020040a801,0x100e14803809,0x1bc00614802809,0x23e00e0151e808,0x148002004a3f,0x73f200520807,0x901002c92005,0x500e7e800a42,0x900201c03125,0x3c01002c90808,0x80124d10483c,0x3c0108541e03c,0xd01049802803,0x1400a02406a16,0xcc01a4a402807,0x500a05093a10,0x502a02002805,0x500e02401805,0x700e08c9180b,0x700692402807,0xb01002404008,0x300a0200a808,0x801001c03803,0xcd0124ac02815,0x40548b83686d,0x1001202415004,0x701204001803,0x2a01002003809,0x70100200402a,0x700e01c04008,0x9125001403807,0x801202003807,0xb24492404005,0x12900e01c03807,0x402604c00805,0x100205003801,0x400200401801,0x2a0024b09e001,0x14f605402003,0x700201003801,0x3002a040a001,0x750e00c0a003,0xe52600550801,0x100ea6401865,0x15740380700e,0xe01c07003802,0x200e01c0701c,0x13300e01c03abc,0x1d03606c03809,0x2e3002bdc00926,0x85e200c3200e,0xe002c5807009,0x10100243400e,0x2201c02c07007,0x1060200d80003,0x13002c5c1100b,0xe01c0149d004,0x31801c0218180e,0x30c803807001,0x31101c02004b0b,0x400808807022,0x220440881102a,0x13102a00c01822,0x2204408815022,0xe02a08811022,0x404403811058,0x2200e01c15004,0x1500600c11007,0x704401c11132,0x1504401c03822,0x2201c1342680e,0x90440a802004,0x300608804809,0x2205408804815,0x2201202404822,0x35c02604c00809,0xb6cc0380393e,0x1500600c0580e,0xb03802c0580b,0x12e03804001803,0xb01602c0e015,0x2901c0400581c,0x30060700701c,0x703801c03815,0x1c02000c0181c,0x1c00e07003807,0xe02006c03807,0x6501c03800b78,0xe00e005b3803,0x6601c03800b79,0x36d001007066,0xe182da807369,0x40080101502a,0x1126edb415136,0x302004011939,0x3740204e001803,0x1242724dc1502a,0x5601c04008125,0x300602c0700b,0x901202405815,0x1b02000c0180b,0x901606c0a92d,0x101202c04809,0x38c00603402003,0x1002011d4809,0x500200897807,0x700e05002812,0x500a01402805,0x1500a01402805,0x70044d402007,0x502a01c00807,0x400e00409801,0x1500201c00804,0x500e01400801,0x727acf467015,0x1500e01c02004,0x701200400815,0x2700800c0a815,0x826c00400bac,0x100200400801,0x500200402801,0x12c27601402807,0x425001004805,0x7002ea40093b,0x10044c003801,0x12700a01c02801,0x20080100700e,0x1500401c03807,0x1500e02400801,0x1377a000402015,0x100e4a803806,0x301a00c01801,0x1012020043e9,0x1200a1b802807,0x705401002005,0x300a01c02807,0x500a0240a803,0x500e00400809,0x301201403807,0x6c19e00411bab,0x40080a99f06c,0x728401c0382a,0x102000c01810,0x700e02403801,0x375805408010,0x10104e000801,0x900e01217bd0,0x42f00201000807,0x14101202003139,0x1501603807001,0x30120240480b,0x700e0540a803,0x1567e34004008,0x90120249f815,0x702a05401803,0x2b00a02004007,0x300601416005,0x700a01c03815,0x502000c01805,0x500e01403807,0x701002003807,0x2201c03811005,0x900cea80300e,0x2201202404809,0x700e0189d022,0x6c0d834804943,0x2a0080101533c,0x1000e51003807,0x500e04001803,0x1000e01ca2007,0xe00000007010,0x702a01002015,0x101c01c0700e,0x407001,0xb0160080a801,0x1501c0000000e,0x300e05402004,0x100200c03803,0x100801000803,0x902a0400a815,0x1101001c03807,0x502a02005808,0x700e00c01808,0x500a05404008,0x400e01c09805,0x1500201c03804,0x302a01402807,0x3802ba8,0x150080100a80e,0x300600c03807,0x100200c03807,0x100600c00803,0x1000201c03801,0x1000a00400815,0x775a00c00801,0xe29200402be8,0x701c03800975,0xb00e00407001,0x500204801809,0x300200404807,0x101c03807013,0x201c03803816,0x700e01c0381d,0x1b00600c0f007,0xe00203c0701b,0x16600380700a,0x70020380d00e,0x39a016005ca001,0xc00453401801,0x700a03402805,0x700e01c02805,0x700e03403807,0xe01c00401803,0x900201c00807,0x1006089fe001,0x100701800009,0x500a01400805,0x1f06a01402805,0x500c07c02004,0x504200c01821,0x2100a01402806,0x300200400801,0x100200c01803,0x300600c00801,0x500600c01803,0x600401402805,0x300600c03002,0x300600c01803,0x300a01402805,0x300600c01803,0x14e00600c01803,0x14f00600c01803,0x600400c01846,0x300600c01006,0x500a01402803,0x300600c01803,0x500a00c01803,0x100200402805,0x300600c01801,0x100600c01803,0xb05c00400801,0x500e01c02001,0x900a0bc02004,0x1800e1b802809,0x2f05e06001803,0x70dc01c18030,0x2f00e0600c007,0x302a9fc14008,0x33603254004a86,0x3601001000815,0x90ca00d4c00e,0x301c0001b151,0x501c00002800,0xe06c02002000,0x362b456c04aef,0x3c0120f002000,0x100e0380080e,0x90260380d007,0x3101202c04834,0x2200600c02805,0x901202c05822,0x300e03a0c80e,0x10303e0380d3fa,0xb01c02c05800,0xb00602cb000b,0x500a5740180b,0x1d800600c1f1d7,0x222c002c0580b,0xb2c208811022,0x90000380180e,0x90000383c003,0x1622c61e007003,0xb01c0000000e,0x30341340180b,0xe00e00400807,0xb01603802004,0xb1ae02c0580b,0x210423ec1080b,0xe01c02c05800,0x801200007005,0x1a01c0c04580e,0x16b01c0c003822,0x222d00c01800e,0x2200e0c018022,0x300880c003822,0x220880c01116c,0x1691245a87e167,0xe01c03807030,0xe01c0380700e,0xe01c0380700e,0x300600880700e,0x700e01c03822,0x44088110038fd,0x700e01c03844,0x706008818022,0x1c01c03807,0x100e01c07000,0x401c0040d04d,0x30065cc07004,0x700e088113f5,0x17400e01c0380b,0x401ca3002093,0xe7260380180e,0xb01cfd002004,0xe00a01c04805,0x700201c073be,0x101c04c0700a,0xa00e0040380e,0x21701202c0180e,0xb0063601e00a,0xe00e0f005009,0xb00a00003807,0xb01c0140200e,0xb01c0100580e,0x17e01c02c07004,0xe00a5fc04808,0xe00001c0700b,0x3d0160140480b,0x1f02601c09005,0xe0160380580e,0x774201c0700b,0x901636407000,0xb01c0141e80b,0xe01c0000380e,0x41600e01c0700b,0x6c01c000038ac,0x403e0d4bf8da,0x709c1b00f804,0x304201c56c15,0x6c0d85fc10803,0x210423b43606c,0x300657c02805,0x100a01403392,0xaa83a5dc02801,0x500a01802bf0,0xe2f601402805,0x32f002c0700b,0x5012021f9003,0x30420140297c,0x500a01810803,0x8500200400805,0x3006085f7005,0x500a01802821,0x504208402805,0xb01c01410821,0xb00e0040380e,0xe00c0380280e,0x500003805807,0xe01c02c05807,0x901000007005,0xe06003007009,0x1b0140301803c,0x302460c018007,0x3c060038c400e,0x440600c006030,0x70600c0c4830,0x1b06001c1801b,0x301fc61c18186,0x440600c018123,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x300360380700e,0x700e01c0d830,0x4408801c7f807,0x700e01c22044,0x300360c00d807,0xe00e01c03807,0x80600c00700b,0x70100c004008,0x4406001c02805,0x8060020cf030,0x94320014c7808,0xe01603818008,0x700e02c0580b,0x701002004008,0x500e01403807,0x19c088110c8807,0x700e01c04008,0x812a64803805,0x3001c02c07007,0x300880c018008,0x500e0201819a,0x801002003805,0x800a014c9830,0xe01002018008,0xb01602c0700b,0x833211022191,0x700e02004008,0x700e01c03807,0x700e258cb805,0x400e01c04008,0xb01c0100700b,0xe0140700b]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_2 : List (List Nat) := [[w60,w107,w265,w285,w297,w360,w406],[w60,w107,w265,w297,w360,w406],[w60,w214,w243,w265,w297,w406],[w60,w214,w264,w265,w297,w360,w406],[w60,w214,w265,w297,w360,w406,w408],[w60,w243,w265,w297,w406],[w60,w264,w265,w285,w297,w360,w406],[w60,w264,w265,w297,w360,w406],[w60,w265,w285,w297,w360,w406,w408],[w60,w265,w297,w349,w360,w406],[w60,w265,w297,w355,w360,w406],[w60,w265,w297,w360,w406],[w60,w265,w297,w360,w406,w408],[w60,w265,w297,w360,w406,w409],[w60,w265,w297,w360,w406,w410],[0xaaaaaaa0aaaaaaa,w265,w297,w360,w406],[w61,w214,w265,w297,w360,w406],[w62,w167,w214,w265,w297,w360,w406],[w62,w208,w214,w265,w297,w360,w406],[0xc000c0c0c000c0c,w214,w244,w265,w297,w360,w406],[w63,w67,w214,w265,w297,w360,w406],[w63,w67,w214,w297,w360,w406],[0xc00cccc0c00cccc,w214,w265,w297,w360,w406],[w64,w66,w214,w265,w297,w360,w406],[w64,w214,w265,w297,w316,w360,w406],[0xc040c040c040c04,w214,w254,w265,w297,w360,w406],[w65,w67,w214,w294,w297,w360,w406],[w65,w67,w214,w297,w360,w406],[w65,w195,w214,w265,w297,w360,w406],[w66,w67,w214,w294,w360,w406],[w66,w67,w214,w297,w316,w360,w406],[w66,w67,w214,w297,w360,w406],[w66,w69,w214,w265,w297,w360,w406],[w66,w72,w214,w265,w297,w360,w406],[w66,w75,w214,w265,w297,w360,w406],[w66,w76,w214,w265,w297,w360,w406],[w66,w82,w195,w214,w265,w360,w406],[w66,w91,w214,w265,w297,w360,w406],[w66,w97,w214,w265,w297,w360,w406],[w66,w103,w214,w243,w265,w360,w406],[w66,w103,w214,w265,w360,w406],[w66,w122,w208,w214,w297,w360,w406],[w66,w122,w214,w297,w360,w406],[w66,w123,w214,w265,w297,w360,w406],[w66,w137,w214,w265,w297,w360,w406],[w66,w141,w214,w265,w297,w360,w406],[w66,w143,w214,w265,w297,w360,w406],[w66,w144,w214,w265,w297,w360,w406],[w66,w147,w214,w265,w297,w360,w406],[w66,w151,w167,w214,w265,w360,w406],[w66,w151,w214,w265,w360,w406],[w66,w153,w214,w265,w297,w360,w406],[w66,w161,w214,w265,w297,w360,w406],[w66,w167,w182,w265,w297,w360,w406],[w66,w167,w190,w265,w297,w360,w406],[w66,w167,w214,w243,w297,w360,w406],[w66,w167,w214,w265,w334,w360,w406],[w66,w182,w208,w265,w297,w360,w406],[w66,w182,w214,w297,w360,w406,w408],[w66,0xa200a200a200a200,w214,w265,w297,w360,w406],[w66,w188,w214,w265,w297,w360,w406],[w66,w190,w195,w265,w297,w360,w406],[w66,w190,w208,w265,w297,w360,w406],[w66,w190,w214,w265,w294,w360,w406],[w66,w190,w214,w297,w360,w406,w408],[w66,w194,w214,w265,w297,w360,w406],[w66,w195,w214,w243,w265,w297,w406],[w66,w195,w214,w265,w294,w360,w406],[w66,w195,w214,w297,w360,w406,w408],[w66,w196,w214,w265,w297,w360,w406],[w66,0xaa08aa08aa08aa08,w214,w265,w297,w360,w406],[w66,w200,w214,w265,w297,w360,w406],[w66,w208,w214,w265,w297,w316,w360],[w66,w214,0xae0cae0cae0cae0c,w265,w297,w360,w406],[w66,w214,w219,w265,w297,w360,w406],[w66,w214,w243,w265,w285,w297,w406],[w66,w214,w243,w265,w297,w312,w406],[w66,w214,w243,w265,w297,w365,w406],[w66,w214,w243,w265,w352,w360,w406],[w66,w214,w244,w297,w360,w406],[w66,w214,w250,w265,w297,w360,w406],[w66,w214,w254,w265,w297,w360,w406],[w66,w214,w265,w292,w360,w406],[w66,w214,w265,w293,w360,w406],[w66,w214,w265,w294,w312,w360,w406],[w66,w214,w265,w297,w310,w360,w406],[w66,w214,w265,w297,w316,w356,w360],[w66,w214,w265,w297,w360,w363,w406],[w66,w214,w265,w297,w360,w364,w406],[w66,w214,w265,w297,w360,w366,w406],[w66,w214,w265,w297,w360,w371],[w66,w214,w265,w297,w360,w374,w406],[w66,w214,w285,w297,w360,w406,w408],[w66,w214,w296,w360,w406],[w66,w214,w297,w312,w360,w406,w408],[w66,w214,w297,w317,w360,w406],[w66,w214,w297,w356,w360,w408],[w66,w214,w297,w360,w365,w406,w408],[w66,w265,w297,w312,0xfbaafbaafbaafbaa,w360,w406],[w67,w82,w214,w297,w360,w406],[w67,w167,w214,w297,w360,w406],[w67,w189,w214,w265,w297,w360,w406],[w67,w189,w214,w297,w360,w406],[w67,w195,w214,w265,w297,w360,w406],[w67,w195,w214,w297,w360,w406],[w67,w208,w214,w297,w360,w406],[w67,w214,w243,w297,w360,w406],[w67,w214,w265,w297,w311,w360,w406],[w67,w214,w294,w297,w316,w360,w406],[w67,w214,w297,w311,w360,w406],[w67,w214,w297,w316,w360,w406],[w67,w214,w297,w356,w360,w406],[w67,w214,w297,w360,w406],[w68,w214,w265,w297,w360,w406],[w69,w214,w265,w297,w360,w406],[w70,w72,w214,w265,w297,w360,w406],[w70,w91,w214,w265,w297,w360,w406],[w70,w214,w265,w285,w297,w360,w406],[w70,w214,w265,w297,w360,w406],[w71,w82,w214,w265,w297,w360,w406],[w71,w214,w265,w297,w360,w406],[0xccc0c0c0ccc0c0c,w214,w265,w297,w360,w406],[w72,w82,w214,w265,w297,w360,w406],[w72,w91,w214,w265,w297,w360,w406],[w72,w167,w214,w265,w297,w360,w406],[w72,0xa222a222a222a222,w214,w265,w297,w360,w406],[w72,w208,w214,w265,w297,w360,w406],[w72,w214,w265,w297,w313,w360,w406],[w72,w214,w265,w297,w360,w406],[w72,w214,w285,w297,w360,w406,w408],[w72,w214,w297,w360,w406,w408],[w72,w265,w297,w341,w360,w406],[w73,w214,w265,w297,w360,w406],[w73,w214,w297,w360,w406],[w74,w214,w265,w297,w360,w406],[w75,w214,w265,w297,w360,w406],[w76,w214,w265,w297,w360,w406],[w77,w167,w214,w265,w297,w360,w406],[w77,w208,w214,w265,w297,w360,w406],[w79,w107,w214,w265,w285,w297,w406],[w79,w107,w214,w265,w360,w401,w406],[w79,w122,w214,w265,w297,w360,w406],[w79,w156,w214,w265,w297,w360,w406],[w79,w166,w214,w265,w297,w360,w406],[w79,w167,w208,w265,w297,w360,w406],[w79,w168,w214,w265,w297,w360,w406],[w79,w211,w214,w265,w297,w360,w406],[w79,w212,w214,w265,w297,w360,w406],[w79,w212,w265,w297,w360,w406],[w79,w214,w264,w265,w285,w297,w406],[w79,w214,w264,w265,w360,w401,w406],[w79,w214,w265,w285,w297,w406,w408],[w79,w214,w265,w360,w401,w406,w408],[w80,w167,w214,w265,w297,w360,w406],[w80,w208,w214,w265,w297,w360,w406],[w81,w214,w265,w297,w360,w371],[w81,w214,w265,w297,w360,w371,w406],[0xf0500000f050000,w214,w265,w297,w360,w374,w406],[0xf080f080f080f08,w167,w214,w265,w297,w360,w406],[0xf0a0f000f0a0f00,w208,w214,w265,w297,w360,w406],[w82,w86,w214,w265,w297,w360,w406],[w82,w88,w214,w265,w297,w360,w406],[w82,w91,w214,w265,w297,w360,w406],[w82,w92,w214,w265,w360,w406],[w82,w97,w214,w265,w297,w360,w406],[w82,w98,w214,w265,w297,w360,w406],[w82,w99,w214,w265,w360,w406],[w82,w103,w214,w243,w265,w360,w406],[w82,w103,w214,w265,w360,w406],[w82,w116,w214,w265,w297,w360,w406],[w82,w123,w214,w265,w297,w360,w406],[w82,w126,w214,w265,w297,w360,w406],[w82,w127,w182,w214,w265,w360,w406],[w82,w127,w214,w265,w297,w360,w406],[w82,w127,w214,w265,w360,w406],[w82,w132,w208,w214,w265,w360,w406],[w82,w132,w214,w265,w360,w406],[w82,w133,w214,w265,w360,w406],[w82,w137,w214,w265,w297,w360,w406],[w82,w141,w214,w265,w297,w360,w406],[w82,w145,w214,w265,w297,w360,w406],[w82,w153,w214,w265,w297,w360,w406],[w82,w157,w214,w265,w360,w406],[w82,w158,w214,w265,w297,w360,w406],[w82,w161,w214,w265,w297,w360,w406],[w82,w167,w182,w265,w297,w360,w406],[w82,w167,w182,w265,w360,w406],[w82,w167,w184,w265,w297,w360,w406],[w82,w167,w214,w265,w360,w401,w406],[w82,w180,w214,w265,w297,w360,w406],[w82,0xa000aa00a000aa00,w214,w265,w297,w360,w406],[w82,w182,w195,w265,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_2 : LevelN true n26_T 6 n26_d6_2 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x708867403864,0xe01603803805,0x300101102200b,0x508801c04030,0x700e11002805,0x4408811022044,0x4508a11022044,0x400e01c03807,0x1202601400804,0x1300e01c03807,0x1200a04809812,0x1302404c02813,0x301c01403812,0xe0160380580e,0xb0080100700b,0x80160380580e,0x700e01403994,0x1302404c03807,0x502604802812,0x702404c09013,0x700e01c02807,0x700e01c03807,0x4400a63c22005,0x4400a11022044,0x4400e1a0c9805,0xe32e11003991,0x4408802c0700b,0x70100c018008,0x4408801c02805,0x4408811022044,0x4401662c3a844,0x19800e11003992,0xb00a01cca808,0xb01c02c0700b,0x700e01c04008,0x4400e01403807,0x801002004044,0x500e01c03807,0x4408801c02807,0xe06003822044,0xb06002c07030,0x80100c004008,0x4408801422008,0x700e0c018008,0x700a01402805,0xe06011018044,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x701002004008,0x700a01c03807,0x708811022044,0x801001c03807,0x700e01c04008,0xb01c11007007,0x440161100580e,0x4408811022190,0x808811022044,0x300100c004044,0x708c118cb044,0x500e01403844,0xb08811002844,0xb01c02c0700b,0x4408811002807,0x701011022044,0x801002004008,0x700e01c03808,0xe00e01c03807,0xb01c0c007030,0x4400a11005830,0x801011018030,0x706002018008,0x801001403805,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x80100200400e,0x500e01c03807,0x4408811022007,0x800e01c03807,0x700e02004008,0x3803807,0x391008010b980e,0xe00202804801,0xe00e00c0183b,0xb01601c0380e,0x720001c03807,0x1c01c0383b,0xe01c00007000,0xe00003803b7b,0x900a021af003,0x302801400805,0x15d00a01403805,0x1a400672c0580b,0x300a014ed005,0x307c014d1003,0x500a014eb003,0x500a014d09a2,0x38029a3,0x50060140280e,0x300601c01805,0x700801003807,0x2500a01402805,0x100600c03825,0x900e69c01809,0x1a500602400803,0x5010698a4807,0x300600c02809,0xb0160f801803,0x3e00600c019ca,0x307c75002805,0xe07c00c01803,0xe00003804806,0x301602c01803,0x300a01401803,0x300800c01803,0x3e00600c04003,0x300600c02003,0xb01600c0183e,0x500600c0580b,0x300601402805,0x300600c01803,0x300601002003,0x40600c01800e,0x800802000808,0xd00200c02803,0x40026d4021f3,0x3c0120b02a808,0x1102a00c08803,0x970066d402247,0xe00a02c07008,0x700e01c0c80e,0xb01602029009,0x1500e01c04008,0x1501001002015,0x29701c0380700e,0xe01c03804004,0xe3581d807008,0x1ae00600c01803,0x1ad35e0214e003,0x7635601002008,0x900600c6d876,0xe00c0200700e,0x95a201c04009,0x700403801007,0x91b800d5d81e,0xe00c01804ad3,0x103401cd9004,0x1a00601d68000,0x45a40d000003,0x360060d0019b1,0x33620116b834,0x901c03807008,0x801c03804035,0x400801402808,0x6c0d81b008,0xe0b001c0d005,0xe01202007004,0xe01002407019,0xe0120101b000,0x50120100001a,0xe01c3740d00b,0xe06c0200000e,0x1ab006c881a009,0x3606001804036,0x901c00004004,0x3401203800005,0x90126b001b2e,0x96f403805835,0x33702c0380100e,0x1900e008d8004,0x3d01216c02013,0x900c03802855,0x601c0380300e,0xe01c01807000,0xe00c03804806,0x365c1e004809,0xe00c0380d1ae,0x2a00201c04004,0x500e0240218f,0x5008024b3801,0x700e02403801,0x101002003804,0x300602000801,0x800600c00801,0x4008020029b7,0x401001c01803,0x801c03802808,0x801602c04009,0x100202015008,0x3001a02002004,0x80100381800e,0x1b3002004041b8,0x500a0200400b,0x1b6008010059b4,0x1a9010260dc805,0x150a45a405805,0x3010010b881a,0x520a00c04809,0x1500e00c0a803,0x73763d4023e8,0x302000c04004,0xf5008fa40800d,0x62be020019bc,0x300601597806,0x500200402803,0x57c42c20f045,0x10600600c01803,0x9842024d4005,0xc7008fa80c3e3,0x77054024041bd,0xb01602c04190,0x50080100200b,0x300601402805,0x801002001803,0x500a01402808,0x800600c01803,0x300602004008,0x300600c01803,0x52d41de19003,0x6700801002004,0x400800c01c32,0x300601002004,0x30066e801803,0x300600cdd003,0x14e00600c01803,0x1bb00a00c01803,0x3007001c03003,0x300600c01803,0xb0160f801803,0x500600c0580b,0x301001402805,0x500602c05808,0x300600c04008,0x1002c02803,0xb01000005800,0x300671c00000,0x1c601002c05808,0x300671402805,0x2204408801803,0xe00000c01822,0x800600c0400b,0x16001602c059c7,0xb2c002c0580b,0x1c801000c01808,0x339270c02805,0x600c038e2003,0x338c0040380e,0x15d00a734e0003,0x5342720aa1cf,0x500a02002805,0x339801405808,0x500a014e1003,0x1d007c02c02805,0x3016584e4952,0xb01000c019ce,0x500a7300400b,0xb01600c059c1,0x300600c0d80b,0x800a02c0180b,0x800201400801,0x1c63a200400805,0x539a02cdf80b,0x53b4014e9008,0x300600c04005,0x500a00c01803,0x500e00401803,0x8006020b700b,0x3006014e8803,0x500a00c0183e,0x1c800a014029a2,0x16f2da02ced80b,0x800602005970,0x33a6014d1003,0x3e00600cdf003,0xb39200c01803,0x300673805962,0x3e00600c01803,0x3e34a014029d3,0x1d907c00cea803,0x300a68ce98b1,0xb1de02ce61d5,0x300a02002808,0x300600c02803,0xb01602c02803,0x300600c0180b,0x300a01402805,0x801000c01803,0x500a01404008,0x300600c01805,0x301002004008,0x300600c01803,0x3801803,0x401c0200400e,0x100201c07004,0x3e500600cee007,0x5010020059de,0xe2d6264ef805,0xe0000c00000e,0xe01001002008,0xe03802004,0x300678003800,0x500a22cf13e3,0x1e411678c02805,0x1e801a7b401805,0x9a3ce03523004,0x1c644f4803,0x101a79c07000,0x300e00401803,0xd01a7a003803,0x40020140180d,0xd44000c01808,0xe000000071ea,0x300600403807,0x700801003801,0x300600c0680d,0xd00e01c069eb,0x1c0340380d,0x101002007000,0x300e00402004,0x300603403803,0xd01a0200400d,0x150a400c06808,0x22000600c04004,0x1101a020f7052,0x24602201402003,0xe13601cf6852,0xe00003800000,0x37c01c02c07000,0x300003807156,0x1e80067b02935d,0xe13801c2900d,0x700e03800000,0x700201002001,0x301a01c02004,0x701002006803,0x1f000803429007,0x701001c03992,0x1ef01a03402004,0x5201014829052,0x4608c14804008,0x5200e01c29007,0x800e01c2900d,0x160200d008,0x700e01c05800,0x4390ea1d4f4807,0x701602c04008,0x1c274f8007,0x800e01c07000,0x400e02002004,0x400803403804,0xb01602c0580d,0x701002004008,0xd01a01c03807,0xb01602c0680d,0x80100200400b,0x1e600e01c03807,0x80107c40680d,0x700e01c04008,0xb01602c05807,0x800e01c03807,0x700e02004008,0xe01c59803807,0xe00000005800,0x100e01002007,0x701200402004,0x700801002804,0x801a00c0180d,0xd0a401429008,0x3804008,0xd0080100680e,0x700200c01801,0x700e01c01803,0xe00e01c06807,0x401003800000,0x400800404004,0x700600c03801,0xd00e00c01807,0x500a03402805,0x1c01d8e80e,0x1cc080200e,0x501c00007000,0x500e01002007,0x701c19402807,0xe0c801403805,0x6801c01c0280e,0xe0440380d80e,0xe00e01407026,0x700a03807064,0x501c0383280e,0x660cc03807007,0xe2aedb00700e,0x1f80c601002063,0x304c044fb823,0x1243f07dc13003,0x700801002125,0x1f600e02cfb805,0x500e01004808,0x1fb00201c031f8,0xe00e01407001,0xe04400c07000,0xe00003803805,0x17703601403803,0x308aca403006,0x500a7f5c7003,0x1fc00600c01805,0x500a015ea805,0x500a6a00297b,0x300a014fe805,0x50120140400d,0xe00a02402808,0xe00003803805,0x501c08802809,0xe01c00007007,0x3006003802809,0x106000c04030,0x800600c04005,0x801000c04001,0x801001402808,0x3c2b06101e183,0x300600c0680d,0x25201c03406803,0x803203807009,0x60381e009,0x301203829804,0x3c01400c0183c,0x901002004008,0x30060140280a,0x700a01405021,0xd02a02403807,0x1502a02c05808,0x801002003807,0x800a0540400b,0x100601c01803,0x301201d47004,0x955e02402803,0x901003803006,0x80d001a01,0x901000d53034,0x350060f004034,0x35520d41b004,0x3606802004008,0x901002101034,0x500a02004034,0x340680f001803,0xe01c0d01a034,0x806800c0480e,0x30100200700e,0x800a0d804003,0x20706c0d801803,0x500a003807008,0x801002003807,0x800a82c0400b,0xa80c01803,0xe00401c05005,0x801200c03802,0xe0124986f204,0x901c0180400e,0x101401d03008,0x801201d6a000,0x5800e0257c007,0x900601c0100e,0x80100d904008,0x3401002804008,0x3400600c04005,0xe0060201b034,0xe03203804b1c,0x901c0f004009,0x2201202401836,0x90780241e009,0x340680881e036,0x2080780d005009,0x20a0780d01a034,0x30000240703c,0x3012c781a009,0x801c0f00283c,0x80060c003003,0x900c02402a0f,0x3c00a01402806,0x500a01402809,0xa4020f002805,0x54188181e005]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_3 : List (List Nat) := [[w82,w182,w208,w265,w297,w360,w406],[w82,w182,w208,w265,w360,w406],[w82,w182,w214,w221,w265,w360,w406],[w82,w182,w214,w234,w265,w360,w406],[w82,w182,w214,w243,w265,w360,w406],[w82,w182,w214,w265,w290,w360,w406],[w82,w182,w214,w265,w356,w360,w406],[w82,w184,w195,w265,w297,w360,w406],[w82,w184,w208,w265,w297,w360,w406],[w82,w184,w214,w233,w265,w360,w406],[w82,w190,w214,w265,w360,w406],[w82,w194,w214,w265,w297,w360,w406],[w82,w195,w214,w233,w265,w360,w406],[w82,w195,w214,w243,w265,w297,w406],[w82,w196,w214,w265,w297,w360,w406],[w82,0xaa0aaa00aa0aaa00,w214,w265,w297,w360,w406],[w82,w197,w214,w265,w360,w406],[w82,w200,w214,w265,w297,w360,w406],[w82,w205,w214,w265,w360,w406],[w82,w205,w265,w360,w406],[w82,w208,w214,w265,w297,w356,w360],[w82,w208,w214,w265,w344,w360,w406],[w82,w208,w214,w265,w360,w401,w406],[w82,w214,0xaf0faa00af0faa00,w265,w297,w360,w406],[w82,w214,w221,w265,w360,w406],[w82,w214,w229,w265,w297,w360,w406],[w82,w214,w233,w265,w290,w360,w406],[w82,w214,w238,w265,w360,w406],[w82,w214,w243,w265,w285,w297,w406],[w82,w214,w243,w265,w290,w297,w406],[w82,w214,w243,w265,w297,w368,w406],[w82,w214,w243,w265,w352,w360,w406],[w82,w214,w243,w265,w360,w401,w406],[w82,w214,w249,w265,w297,w360,w406],[w82,w214,w250,w265,w297,w360,w406],[w82,w214,w250,w265,w360,w406],[w82,w214,w254,w265,w297,w360,w406],[w82,w214,w261,w265,w360,w406],[w82,w214,w265,w269,w297,w360,w406],[w82,w214,w265,w286,w360,w406],[w82,w214,w265,w290,w297,w356,w406],[w82,w214,w265,w297,w356,w368,w406],[w82,w214,w265,w297,w360,w366,w406],[w82,w214,w265,w297,w360,w371],[w82,w214,w265,w297,w360,w374,w406],[w82,w214,w265,w356,w360,w398,w406],[w82,w214,w265,w356,w360,w401,w406],[w82,w214,w265,w360,w362,w406],[w82,w214,w265,w360,w365,w406],[w82,w214,w265,w360,w386,w406],[w82,w214,w265,w360,w390,w406],[w82,w265,w290,w297,0xfaaaffaafaaaffaa,w360,w406],[w84,w182,w214,w265,w360,w406],[w84,w183,w214,w265,w360,w406],[w84,w195,w214,w265,w297,w360,w406],[w84,w195,w214,w265,w360,w406],[w84,w214,w265,w285,w360,w406],[w84,w214,w265,w287,w360,w406],[w84,w214,w265,w360,w369,w406],[0xf0ff0f00f0ff0f0,w214,w265,w297,w360],[w85,w214,w265,w297,w360,w406],[w86,w214,w265,w297,w360,w406],[0xfcf00000fcf0000,w214,w265,w297,w360,w406],[w88,w214,w265,w297,w360,w406],[w90,w214,w265,w297,w406],[w90,w214,w265,w360,w406],[w91,w167,w214,w265,w297,w360,w406],[w91,0xa000aaaaa000aaaa,w214,w265,w297,w360,w406],[w91,w208,w214,w265,w297,w360,w406],[w91,w214,w230,w265,w297,w360,w406],[w91,w214,w243,w265,w297,w406],[w91,w214,w264,w265,w285,w297,w360],[w91,w214,w264,w265,w297,w360],[w91,w214,w265,w297,w360,w406],[w91,w214,w265,w360,w401,w406],[w91,w265,w297,w341,w360,w406],[w92,w214,w265,w297,w360,w406],[w93,w214,w265,w285,w297,w360,w406],[w93,w214,w265,w297,w360,w406],[w94,w214,w250,w297,w360,w406],[0x222a222a222a222a,w214,w261,w265,w297,w360,w406],[w95,w214,w250,w265,w297,w360,w406],[w96,w114,w214,w265,w297,w360,w406],[w96,w214,w243,w265,w297,w360,w406],[0x22aa222222aa2222,w214,w244,w265,w297,w360,w406],[w97,w103,w214,w265,w297,w360,w406],[w97,w114,w214,w265,w297,w360,w406],[w97,w167,w243,w265,w297,w360,w406],[w97,w208,w243,w265,w297,w360,w406],[w97,w214,w233,w265,w297,w360,w406],[w97,w214,w265,w294,w297,w360,w406],[w97,w214,w265,w297,w352,w360,w406],[0x22f222f222f222f2,w214,w265,w297,w360,w406],[0x2a2a00002a2a0000,w118,w214,w265,w297,w360,w406],[w98,w214,w234,w265,w297,w360,w406],[w99,w214,w243,w265,w297,w360,w406],[w99,w214,w265,w297,w356,w360,w406],[0x2aaa2aaa2aaa2aaa,w265,w297,w360,w406],[w101,w214,w265,w343,w360,w406],[w102,w114,w214,w265,w297,w360,w406],[w103,w114,w214,w265,w297,w360,w406],[w105,w205,w265,w297,w360,w406],[w106,w138,w265,w297,w360,w406],[w106,w205,w265,w297,w360,w406],[w107,w133,w214,w265,w297,w360,w406],[w107,w138,w265,w297,w360,w401,w406],[w107,w146,w214,w265,w297,w360,w406],[w107,w181,w214,w265,w297,w360,w406],[w107,w182,w195,w265,w297,w360,w406],[w107,w182,w214,w265,w297,w356,w360],[w107,w187,w214,w265,w297,w360,w406],[w107,w197,w214,w265,w297,w360,w406],[w107,w205,w214,w265,w297,w360,w406],[w107,w205,w265,w297,w360,w401,w406],[w107,w205,w265,w297,w360,w406],[w107,w214,w261,w297,w360,w401,w406],[w107,w214,w261,w297,w360,w406],[w107,w214,w265,w285,w297,w401,w406],[w107,w214,w265,w285,w360,w401,w406],[w107,w214,w265,w293,w297,w360,w406],[w107,w214,w265,w297,w301,w360,w406],[w107,w214,w265,w297,w323,w360,w406],[w107,w214,w265,w297,w343,w360,w406],[w107,w214,w265,w297,w356,w360,w398],[w107,w214,w265,w297,w356,w360,w401],[w107,w214,w265,w297,w360,w362,w406],[w107,w214,w265,w297,w360,w366],[w107,w214,w265,w297,w360,w374],[w107,w214,w265,w297,w360,w386,w406],[w107,w214,w265,w297,w360,w393],[w107,w214,w265,w297,w360,w393,w401],[w107,w265,w285,w297,w341,w360,w406],[w108,w214,w261,w265,w297,w360,w406],[w108,w214,w265,w297,w360,w401,w406],[w108,w214,w265,w297,w360,w406],[w109,w214,w254,w265,w297,w360,w406],[w109,w214,w265,w297,w360,w406],[w110,w214,w265,w297,w360,w406],[0x33cc33cc33cc33cc,w214,w297,w360,w406],[0x33f033f033f033f0,w214,w265,w297,w360,w406],[w111,w214,w250,w265,w297,w360,w406],[w111,w214,w265,w297,w360,w406],[w112,w214,w265,w297,w360,w406],[w114,w162,w214,w265,w297,w360,w406],[w114,w182,w214,w265,w297,w360,w406],[w114,w214,w231,w265,w297,w360,w406],[w114,w214,w265,w297,w320,w360,w406],[w114,w214,w265,w297,w352,w360,w406],[w114,w214,w265,w297,w360,w401,w406],[w115,w214,w265,w297,w360,w406],[0x3c3c3c3c3c3c3c3c,w214,w297,w360,w406],[0x3f0000003f000000,w118,w214,w265,w297,w360,w406],[w116,w214,w234,w265,w297,w360,w406],[w117,w167,w214,w265,w297,w360,w406],[w117,w208,w214,w265,w297,w360,w406],[0x3f3300003f330000,w214,w265,w297,w360,w406],[w118,0x8080aaaa8080aaaa,w214,w265,w297,w360,w406],[w118,w195,w214,w265,w297,w360,w406],[w118,w214,w232,w265,w297,w360,w406],[w118,w214,w265,w297,w356,w360],[0x3fff00003fff0000,w214,w265,w297,w360,w406],[w119,w122,w214,w265,w297,w360,w406],[w120,w122,w214,w265,w297,w360,w406],[w120,w208,w214,w265,w297,w360,w406],[w122,w132,w214,w265,w297,w360,w406],[w122,w137,w214,w265,w297,w360,w406],[w122,w182,w265,w297,w360,w406],[w122,w214,w222,w265,w297,w360,w406],[w122,w214,w227,w265,w297,w360,w406],[w122,w214,w265,w285,w297,w360,w406],[w122,w214,w265,w297,w322,w360,w406],[w122,w214,w265,w297,w344,w360,w406],[w122,w214,w265,w297,w360,w373,w406],[w122,w214,w265,w297,w360,w387,w406],[w122,w214,w265,w297,w360,w401,w406],[w123,w182,w265,w297,w360,w406],[w123,w214,w233,w265,w297,w360,w406],[w123,w214,w265,w294,w297,w360,w406],[w124,w214,w265,w297,w360,w406],[0x4c004c004c004c00,w127,w214,w265,w297,w360,w406],[0x4c444c444c444c44,w214,w265,w297,w360,w406],[w125,w127,w214,w265,w297,w360,w406],[w125,w147,w214,w265,w297,w360,w406],[w125,w182,w214,w265,w297,w360,w406],[w125,w214,w265,w297,w360,w406],[w126,w214,w265,w297,w360,w406],[w127,w147,w214,w265,w297,w360,w406],[w127,w182,w214,w297,w360,w406,w408],[w127,w208,w265,w297,w360,w406],[w127,w214,0xb300b300b300b300,w265,w297,w360,w406],[w127,w214,w225,w265,w297,w360,w406],[w127,w214,w243,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_3 : LevelN true n26_T 6 n26_d6_3 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x900600007036,0x90780d805809,0x3401600005000,0x900600c01834,0x340788501a034,0x340680f001803,0x340680290203c,0x90120d106834,0x80140d004808,0x21b07802901036,0x20c0140f066008,0x3c0148740421f,0x3c4420211180c,0x901c0010680a,0xe00002402805,0x80120d00180a,0x90680d81e003,0x90120d004809,0x300a0141a008,0x540780d01a003,0x90100381a034,0x80120380100e,0x70040201603c,0x20c40600c09819,0x601c0240300e,0xe00a0240400e,0xe00c03800006,0xb00a01404009,0x80100f00583c,0x50160f004008,0x500a00c01805,0x900c03816210,0x80120380300e,0x90120d01b005,0x500a01404809,0x800a0b01e005,0x3c0480f001803,0x5100a0141e051,0x90a20f01203c,0x901202404809,0x500a02404809,0x3c00a01402809,0x50780b01e024,0x3c0480f028805,0x2400a0150902c,0x21304809012024,0xb00a01412005,0xe01c03906805,0x500600c04000,0x301c00c1e205,0x3c01202404808,0x301002004008,0x3601200c01836,0x3606c15d07836,0x300a0141b036,0x34000280a803,0x800661805008,0x30060240521e,0xa01402005809,0x901237c0500a,0x1500600c02805,0x900e05401993,0x1501200cc3801,0x1501201c04809,0x20e00e00c03807,0x1542400c0a808,0x700805401815,0x501000dc5815,0x2a01a01015003,0x801002001b8c,0x842c05406815,0x154120f01e008,0x300a01404008,0x2704e01402803,0x9712025df809,0x901200c01808,0x3c00a01404809,0x800a0140283c,0x1400a01401803,0x1001000c03814,0x801000400808,0xd01a02005808,0x300600c01805,0x900601403801,0x701201c00805,0x62f002001808,0x300600d94006,0x500a00c01803,0x3d500a87000801,0x100200404005,0x32f801402808,0x22201001402803,0xe01c01402808,0x700e02004808,0x701084401807,0x1042600c03807,0x501201404805,0x801601405805,0x500a86002a17,0x30060c802805,0x3c00a01404805,0x802a0140a805,0x3800600c02805,0x21f00a87402838,0x3c0a282804008,0x501201402805,0x5142801402809,0x22101002002a1a,0x300a00c02805,0x800600d0f005,0x50280141e008,0x301002002809,0x3807001c03003,0x8106c0e01800b,0x800002400009,0x406a02404808,0xcd4628a41a804,0x3400600c1a228,0x340da8ac1a835,0x6d0121b41b034,0x90680d004809,0x350080101a809,0x3444e3451922a,0x3506a0d001803,0xe0680d036a2c,0xe00003804806,0x22b44c02404a29,0x22a0128bc0486d,0x5505e3811606d,0x610da15402004,0x6d02c00c01816,0x550aa1b47006d,0x9002025e8809,0x6d4661b514801,0x520da658ca994,0x520a401029004,0x300604404809,0x3d3012f4c04811,0x2340da8a804809,0x6d31c634c606d,0x5200814802052,0x302202404852,0x901202408803,0x500af4c04bd3,0x2a0da34436a2d,0x40540101502a,0x300604004809,0xb01602c05810,0x300600c01803,0x500a00c01803,0x300600c02805,0x801002004003,0x300a01402805,0x300600c01803,0x801002001803,0xe00000007008,0xe714010021dc,0x100e03801803,0x23501002003801,0x1a901002c0400b,0x513c8dc02a36,0x500a02004008,0x3000003807188,0x400877407000,0x22400603802b89,0xe03801803,0xe01c02003800,0x500a0311c008,0xc00a0140283c,0x1aa00a0311c805,0xe00a01402a3a,0x401a03800000,0x300600406804,0x700600c03801,0x801602004008,0x80100200280d,0x701c0000000e,0x100a01c02004,0x100600c06803,0x800e01002007,0x500600c01805,0xd00a5f402808,0xd00a01402805,0x500a01402805,0x500a01402805,0x700e00400805,0xb00a01402805,0x801002c0580b,0xb01602c04008,0x80100200400b,0x847a27d20a3f,0x500a02004008,0x500a01402805,0x100201402805,0x500a01400801,0x600401801005,0x200200400801,0x100201801006,0xa048490000801,0x100200400a3e,0xe01c5718f80e,0xe01603800000,0xe00003800000,0xd3ce01003805,0x1302691008807,0x100801001803,0x500e01c03805,0xd00e01c03807,0x300e0140280d,0x12800e01ccba48,0x700801002007,0x114880100200d,0x700e02004011,0xe2509140680d,0x401a03800000,0x300600406804,0x700600c03801,0xd00a01c03807,0x801001c03811,0x500e01c03807,0x500a01c03805,0x701001c50a45,0x733d201402807,0x80100221a873,0xb00000005808,0x700e01c03807,0xa249001403807,0x800e01c03808,0x700e02c05808,0xb00003807185,0x401a03800000,0x300202006804,0x300e00401809,0x300601c03803,0x501001406807,0x801002004008,0x100802cc5809,0x19849800403809,0xe01c628fb12a,0xe000000ac800,0x11f00e01002007,0x400804402001,0x1100801cfa001,0x300e01c02004,0x520a414803803,0x1f625492d25011,0x60160a823046,0x100202004006,0xb00000013827,0x403800015,0x24e01603805801,0x1701c0a142800,0x201c00000804,0x2540000380c80e,0xe10c0380c808,0x28500600007003,0x1300001007019,0x601c0380e,0xe00e01c07013,0xe0320200706b,0x8010039f000e,0x2f07a0380c809,0x1c014049bf,0x1901c21c0280e,0xe00000007007,0x700200000001,0x100801c02004,0x300605402001,0x1501600805815,0x1c02c05800,0xe00c0382980e,0xe09600403807,0x701c02c07005,0xe01c0380704b,0xe01c0380700e,0xe01c0380700e,0x80100380700e,0x700e01c04008,0x4408811022007,0x800e01c03807,0x700e02004008,0x501c03803807,0x700e02402809,0x500a0142e805,0x30120242e805,0x801094d42283,0x28400602401803,0x605c03804255,0xe01c0b803002,0x500a01400801,0x2405c00417005,0x10020b81202e,0x200009002801,0x7200200400002,0x100212c02805,0x6f0de1c000801,0x500a00801071,0xe0e01c400801,0x100203803006,0x100a01402805,0x2404800400801,0x500c01812024,0x2404800400805,0x401201400801,0x50010020022e1,0x10021c003805,0x2590e0960122c2,0x700801402071,0xe008e0002045,0xe00411003805,0x26500a09017005,0xe008e0c02045,0x400c0100700b,0x6008cf40080e,0x600c03807004,0x3500020041200e,0x244ba0912d864,0x2401c0180300e,0x501202402824,0x2405c0040082e,0x2404809012024,0x104897012024,0x12c0089612d801,0x97740b40a262,0x1405a00400809,0x26000605001a5f,0x144c20500a12c,0x23e47a981dd801,0x47cc0100700b,0x3a0002021ec008,0x900801404844,0x47ec01002804,0x4508801c02807,0x401201004805,0x500699012398,0x25c0024201fa5a,0x102a00d3083f,0x3a3008004023a1,0x30b02a00d33033,0x1501002008010,0x102a05400801,0x1502a05400801,0x31ec0540a815,0xe03006007003,0x10020600c018,0xe01c0380c018,0x180300600c018,0x31900600c018,0x100803803003,0x44bc091db004,0x2304600d34265,0x1400200404809,0x1402800400801,0x30062c80a014,0x2594ba00400801,0x43a00e00c0a262,0x4400e01403873,0x144dc0b400803,0x2d00200c0226f,0xe0289c53626d,0x400203800000,0x901201000804,0x400200402004,0x2700280500a26e,0xe0309d401814,0x401c03800000,0x901202007004,0x400200402008,0x2760300600c275,0xe00000007018,0x801c0100200e,0x802004809,0xe01c0a002000,0x60040600c018,0x500a01401006,0x400801002005,0x500600c01803,0x100201402805,0x300600c00801,0x100200400803,0x300600c01803,0x1c00c01803,0x400800407000,0x700801003801,0x1500800400804,0x100205401803,0x302a01400801,0xa302a9e000827,0x101c0000000e,0x14f201002027,0x800801004001,0x27800800400804,0x2702a09c0a815,0x380aa7a,0x10080100080e,0x400e01002007,0x302a01000801,0x1504e09c0a803,0xe05003800015,0xe00003926b84,0x94a654004009,0x301001404808,0x30509f801809,0x100605401a86,0x35120a140003,0xe01c0000000e,0x900803802004,0x100201c0200a,0xb01602c05807,0xb0420847080b,0xb0160854680b,0x40080100580b,0x500a01402804,0x800600c01803,0x500a02004008,0x300600c02805,0x801002004003,0x300600c01803,0x500200c01803,0xf300e00403805,0x1c01c0280e,0xe00e0140700e,0x3807000,0x70080100380e,0x700801402804,0x500a01c02004,0x500a01412825,0xe01603800005,0x700203803006,0x800694005805,0x3006a3c01808,0x800200400808,0x351e00400805,0x801000c01803,0x3801803,0xd0080100680e,0x701000c01808,0x700e01c01803,0x70100200680d,0x8520a5804807,0x29252a0380b801,0xe00005c71007,0x301004c09807,0x85660d802009,0xe01ca5801836,0x200800401807,0x2950060380b807,0xe01c0380700e,0x5c0b804809,0x3601c03807000,0x343560d00729e,0x80120d01a034,0x135a03801951,0x701c00c5f007,0x100e01cab3ec,0x2903d800c07065,0x1af00603804009,0x9294a6c07003,0x30120100400b,0x292006a601b00e,0x38500201803801,0xe00600402007,0x294006a680b80e,0x6501ce1c00801,0x901c0380700e,0x32300400000009,0x2e01c0180300e,0xe0108042f82e,0x801002407009,0x9010020033ed,0x1c00aa17dc3003,0xe01c0000000e,0x80120240400e,0x600e01002007,0xe01c05802004,0x1601c01c2080e,0x1602c01c039b0,0xe00e01402801,0xe01c03800000,0x700001402800,0x354401c00000,0xe01c039c1003,0x2a5068a9c0186b,0x35480d16b004,0x380000e,0x30000d15200e,0x100201c00003,0x340680d152807,0xe01c0000000e,0x600c0000e,0x3400e00400807,0xe01c0d000000,0x340680d01a00e,0x3406801001835,0x3454e0d40d2d6,0xe0080200700e,0xe01c0200700e,0x1c0000000700e,0xe01c00c0181c,0x3406802c0d00e,0x70020d01a034,0x2a50060380d005,0x71480381a834,0x70020380080e]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_4 : List (List Nat) := [[w127,w214,w265,w294,w360,w406],[w127,w214,w265,w297,w356,w360,w406],[w127,w214,w297,w360,w406,w408],[w128,w214,w265,w297,w360,w406],[w128,w214,w297,w360,w406],[w129,w214,w265,w297,w360,w406],[w131,w212,w265,w297,w360,w406],[0x5050f0505050f050,w210,w265,w297,w360,w406],[w132,w137,w214,w265,w297,w360,w406],[w132,w167,w265,w297,w360,w406],[w133,w214,w243,w265,w297,w406],[w133,w214,w264,w265,w297,w360,w406],[w133,w214,w265,w297,w360,w406,w408],[w133,w214,w265,w355,w360,w406],[0x5450545054505450,w243,w265,w297,w352,w360,w406],[w135,w213,w265,w297,w360,w406],[w136,w212,w265,w297,w360,w406],[w137,w182,w265,w297,w360,w406],[w137,w208,w214,w265,w285,w297,w406],[w137,w208,w214,w265,w297,w356,w406],[w137,w214,w233,w265,w297,w360,w406],[w137,w214,w265,w294,w297,w360,w406],[w137,w214,w265,w297,w344,w360,w406],[0x5550505055505050,w265,w297,w356,w360,w398,w406],[w138,w261,w265,w297,w360,w406],[w138,w264,w265,w297,w360,w401,w406],[w138,w265,w297,w360,w393,w406],[w138,w265,w297,w360,w401,w406,w408],[w140,w208,w214,w265,w297,w360,w406],[w140,w214,w265,w297,w360,w406],[w141,w182,w265,w297,w360,w406],[w141,w214,w233,w265,w297,w360,w406],[w141,w214,w243,w265,w297,w406],[w141,w214,w265,w294,w297,w360,w406],[0x5700570057005700,w193,w265,w297,w360,w406],[w144,w214,w265,w297,w360,w406],[0x5f0000005f000000,w147,w214,w265,w297,w360,w406],[w146,w214,w264,w265,w297,w360,w406],[w146,w214,w265,w297,w360,w406,w408],[0x5f5500005f550000,w214,w265,w297,w360,w406],[w147,w159,w214,w265,w297,w360,w406],[w147,w167,w265,w297,w360,w406],[w147,0xa000ff00a000ff00,w214,w265,w297,w360,w406],[w147,w214,w243,w265,w297,w360,w406],[w147,w214,w265,w297,w356,w360,w406],[w148,w182,w214,w265,w297,w360,w406],[w148,w214,w265,w297,w360,w406],[w149,w214,w265,w297,w360,w406],[0x7050705070507050,w171,w265,w297,w360,w406],[w150,w156,w214,w265,w297,w360,w406],[w151,w153,w214,w265,w297,w360,w406],[w151,w156,w214,w265,w297,w360,w406],[w151,w167,w214,w265,w360,w401,w406],[w151,w208,w265,w297,w360,w406],[0x70f070f070f070f0,w214,w265,w360,w406],[w152,w156,w214,w265,w297,w360,w406],[w152,w167,w214,w265,w297,w360,w406],[w153,w156,w214,w265,w297,w360,w406],[w153,w167,w214,w243,w265,w297,w406],[w153,w182,w265,w297,w360,w406],[w153,w214,w233,w265,w297,w360,w406],[w153,w214,w265,w294,w297,w360,w406],[w153,w214,w265,w297,w334,w360,w406],[w155,w167,w214,w265,w297,w360,w406],[w155,w214,w265,w297,w360,w406],[w156,w160,w214,w265,w297,w360,w406],[w156,w164,w214,w265,w297,w360,w406],[w156,w167,w214,w265,w297,w356,w360],[w156,w182,w265,w297,w360,w406],[w156,w214,w265,w285,w297,w360,w406],[w156,w214,w265,w297,w328,w360,w406],[w156,w214,w265,w297,w334,w360,w406],[w156,w214,w265,w297,w356,w360],[w156,w214,w265,w297,w360,w379,w406],[w156,w214,w265,w297,w360,w382,w406],[w156,w214,w265,w297,w360,w401,w406],[0x77ff000077ff0000,w214,w265,w297,w360,w406],[0x7f7f00007f7f0000,w214,w265,w297,w360,w406],[w158,w214,w234,w265,w297,w360,w406],[w159,w182,w214,w265,w297,w360,w406],[w159,w214,w265,w297,w360,w406],[w161,w214,w233,w265,w297,w360,w406],[w161,w214,w265,w294,w297,w360,w406],[0x8800888888008888,w214,w244,w265,w297,w360,w406],[w162,w214,w243,w265,w297,w360,w406],[w163,w214,w265,w297,w360,w406],[w164,w167,w214,w265,w297,w360,w406],[0x8808880888088808,w214,w250,w265,w297,w360,w406],[w165,w214,w261,w265,w297,w360,w406],[w166,w214,w265,w285,w297,w360,w406],[w166,w214,w265,w297,w360,w401,w406],[w167,w173,w214,w265,w297,w360,w406],[w167,w174,w214,w265,w297,w360,w406],[w167,w175,w214,w265,w297,w360,w406],[w167,0x8f008f008f008f00,w214,w265,w297,w360,w406],[w167,0x8f888f888f888f88,w214,w265,w297,w360,w406],[w167,w179,w214,w265,w297,w360,w406],[w167,w180,w214,w265,w297,w360,w406],[w167,w182,w243,w265,w297,w360,w406],[w167,w182,w265,w294,w360,w406],[w167,w182,w265,w297,w356,w360,w406],[w167,w208,w265,w285,w297,w360,w406],[w167,w208,w265,w297,w360,w401,w406],[w167,w214,w233,w265,w334,w360,w406],[w167,w214,w235,w265,w297,w360,w406],[w167,w214,w243,w265,w285,w297,w406],[w167,w214,w243,w265,w297,w382,w406],[w167,w214,w250,w265,w297,w360,w406],[w167,w214,w250,w297,w360,w406],[w167,w214,w261,w265,w297,w360,w406],[w167,w214,w265,w290,w297,w360,w406],[w167,w214,w265,w294,w360,w401,w406],[w167,w214,w265,w297,w303,w360,w406],[w167,w214,w265,w297,w305,w360,w406],[w167,w214,w265,w297,w306,w360,w406],[w167,w214,w265,w297,w312,w360,w406],[w167,w214,w265,w297,w326,w360,w406],[w167,w214,w265,w297,w328,w360,w406],[w167,w214,w265,w297,w329,w360,w406],[w167,w214,w265,w297,w330,w360,w406],[w167,w214,w265,w297,w332,w360,w406],[w167,w214,w265,w297,w333,w360,w406],[w167,w214,w265,w297,w352,w360,w406],[w167,w214,w265,w297,w360,w366,w406],[w167,w214,w265,w297,w360,w371],[w167,w214,w265,w297,w360,w380,w406],[w167,w214,w265,w297,w360,w381,w406],[w167,w214,w265,w297,w360,w393,w406],[w167,w214,w265,w297,w360,w398,w406],[w167,w214,w265,w334,w360,w401,w406],[w167,w265,w293,w297,w360,w406],[w167,w265,w297,w360,w374,w406],[w167,w265,w297,w360,w386,w406],[w167,w265,w297,w360,w387,w406],[w168,w214,w265,w285,w297,w360,w406],[w168,w214,w265,w297,w360,w401,w406],[w171,w265,w297,w335,w360,w406],[w171,w265,w297,w360,w401,w406],[w172,w208,w214,w265,w297,w360,w406],[w172,w214,w265,w297,w360,w406],[w173,w214,w265,w297,w360,w406],[w174,w214,w265,w297,w360,w406],[w175,w214,w265,w297,w360,w406],[0x8a0a8a0a8a0a8a0a,w214,w243,w265,w297,w360,w406],[w177,w214,w265,w297,w360,w406],[w178,w208,w214,w265,w297,w360,w406],[w178,w214,w265,w297,w360,w406],[w179,w214,w265,w297,w360,w406],[w180,w214,w265,w297,w360,w406],[w181,w214,w264,w265,w297,w360,w406],[w181,w214,w265,w297,w360,w406,w408],[w182,w185,w214,w265,w297,w360,w406],[w182,w195,w243,w265,w297,w406],[w182,w195,w264,w265,w297,w360,w406],[w182,w195,w265,w297,w360,w406,w408],[w182,w208,w243,w265,w297,w360,w406],[w182,w208,w265,w294,w360,w406],[w182,w208,w265,w297,w356,w360,w406],[w182,w214,w225,w265,w297,w360,w406],[w182,w214,w226,w265,w297,w360,w406],[w182,w214,w234,w265,w297,w360,w406],[w182,w214,w242,w265,w297,w360,w406],[w182,w214,w243,w265,w297,w356,w406],[w182,w214,w245,w265,w297,w360,w406],[w182,w214,w265,w278,w297,w406],[w182,w214,w265,w297,w316,w360,w406],[w182,w214,w265,w297,w347,w406],[w182,w214,w265,w297,w356,w360,w408],[w182,w214,w265,w297,w357,w360,w406],[w182,w214,w265,w297,w359,w360,w406],[w182,w214,w265,w297,w359,w406],[w182,w214,w265,w299,w360,w406],[w182,w214,w265,w300,w360,w406],[w182,w265,w334,w360,w406],[0xa0a0aaa0a0a0aaa0,w214,w265,w300,w360,w406],[w184,w214,w234,w265,w297,w360,w406],[w184,w214,w243,w265,w297,w360,w406],[w184,w214,w265,w290,w297,w360,w406],[w184,w214,w265,w297,w356,w360,w406],[w184,w214,w265,w297,w360,w368,w406],[w185,w214,w265,w297,w360,w406],[w186,w214,w265,w297,w360,w406],[w187,w214,w264,w265,w297,w360,w406],[w187,w214,w265,w297,w360,w406,w408],[w188,w214,w265,w297,w316,w360,w406],[w190,w214,w243,w265,w297,w360,w406],[w190,w214,w265,w294,w360,w406],[w190,w214,w265,w297,w312,w360,w406],[w190,w214,w265,w297,w316,w360,w406],[w190,w214,w265,w297,w356,w360,w406],[w190,w214,w265,w297,w360,w365,w406],[w191,w214,w243,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_4 : LevelN true n26_T 6 n26_d6_4 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x30100201a009,0x300601402803,0x80680d01a03d,0x340100d01a008,0x700e2fe10007,0x10906ae0401801,0x34068010022aa,0xe0680d01aaa8,0x3406a03807035,0x350100d404034,0x3506a0d155035,0x381a834,0x40100380700e,0x100201c04004,0x340080101a007,0x801c0380700e,0x500a02004008,0x340680d002805,0xe01c03807034,0x501002004008,0x3454601402805,0xe01c03955834,0xe01c0380700e,0x801c0380700e,0x801002004008,0x500a01404008,0xe00000007005,0x40080200700e,0x700801003808,0xe6fe00c01aad,0x700e0200400e,0x3601cac852aae,0xe01c0d802004,0x366d6305baab0,0x3601c0d801803,0xe01c0395900e,0xe0360d8072b1,0xe06c00c01836,0x70380700380e,0xe06c00c01836,0xe01c06c07036,0x706c0381b80e,0x206e01c00802,0xe010ad007007,0x40080380700e,0x440880700e,0x3606c0d807000,0x400e01c09801,0x37d00a01c03804,0x700a01c09805,0x20300a01428007,0x5063400c01808,0x4010c6c02008,0x5000c039bf004,0x800a01d13008,0x5001c14004050,0x80100180700e,0x500a014002850,0x5000e01403807,0xb0120dc17050,0xe0360081b837,0xb03c00c0181e,0xe01c02c04809,0xe03c00c0180b,0xe01c06c07037,0x1e03c07896ab8,0x40c20395c81e,0x1576e2ac030804,0x303c0380732d,0xe5620380f003,0xe05c038072b9,0x31405c0380743b,0x1c03804809,0x1c01c0dc07000,0x1b0360380700e,0x10360b90201b,0x101c0380700e,0x301c03807000,0x1b01001de0007,0x800efc400003,0x1e03606c04009,0x3803a008039c1,0x100e02c0480e,0xe06e03805807,0x906e0b801007,0x20000080000b,0x4b00200401002,0x10021c802805,0x6f0deb0000801,0x100201402a6c,0x10020152c2c1,0x2c004802402801,0x715821c400801,0x200400001000,0x701661c160002,0x500a0152cac4,0x100201402805,0x100200400801,0x586801812001,0x6f58800561809,0x10021bc00ac6,0xe0de1bc0000e,0xe00000001000,0xe61801002294,0x101c03803807,0x300600007001,0x1b03600966000,0x1d0de0080e01c,0xe01c81566802,0x60120197d802,0xe01c00000009,0xe00c0380300e,0x2060bc0096780e,0x67820201702e,0x300604c00808,0x700a01402004,0x259e01c03807,0x800c01c09813,0x80120380480e,0x700c7080b05e,0x400813407022,0x4d0120242684d,0x30060780700e,0x2201c0880701e,0x380700e,0x340000001a00e,0x700000c01800,0xe01c01c00801,0x101c0381a00e,0x300e01c02805,0x400801c02803,0x22801002c07005,0x1c01403846,0x4008a8807000,0xa014002fa,0xe00e00000007,0xe01c03c0700e,0xe01c0d152004,0x2200000002004,0x3401c03807022,0x500e0041a022,0x70100d007034,0x700201d26bc2,0x101c00407007,0x3802007,0xe2f41b4bf035,0xe0000001a800,0x6d01c0100200e,0x40080d402000,0x700200403800,0x3501c00c0180e,0x6d2fc1b436835,0x340680d036ad8,0xe00000007034,0x85f2010022ad,0x300e02001803,0xe01c03803803,0xa65b20140380e,0x2200e01c04008,0x360080101b00e,0x2204401c0700e,0x3600600c1b007,0xe0440381b00e,0x3601c0880700e,0x2206c0d81b036,0x2ed0c800c04822,0x200eb6c042dc,0x700408803801,0x801c0216e80e,0x306c02401803,0xe010b78392ed,0xe01c0380480e,0xe0000000700e,0x300602c0e00e,0x1b06c0d83900e,0xe01c0380700b,0x701002004008,0x801001c03807,0xe01c03804008,0xe01c0380700e,0x701c0380700e,0x500a001c03807,0x700e01c28050,0x301c05c00807,0x1700eb8976064,0x700001002000,0xe02e00401803,0x100e00976003,0xe01c03800004,0xe01d0f00702e,0xe01202400000,0x2201cc641700e,0x220440b807022,0x77f000002208,0x77f201c0184b,0x6104402004808,0xb012038269c5,0xe01601c00807,0x100401c1100e,0x40e01c000004,0x400000001000,0xe00001002000,0x101c03803807,0x3006b9807001,0x220441c00130d,0x9004ba411022,0xc200e004ad808,0xe5bebd007003,0xe01c00d75803,0xe01c4280700e,0x15a012b6c00000,0xe05c0b804809,0xe5ec0d80700e,0x2ee0680d01a034,0x72b8fdc03834,0x8012b7007064,0x80160240180e,0xe01c00c04803,0x300600d77836,0xe0020380080e,0x2ee5d600400af0,0xf001c0fc0703f,0x300600c7183f,0x300600c8610b,0x2f000e00571003,0x2fc0020180180e,0xe00600401807,0x8006bc807017,0x2fe00200573009,0xe006bcc3200e,0x400c03800000,0x90120200b004,0x700600c03808,0x70500380700e,0x1602c0380700e,0x3803807,0x340080101a00e,0x701000c01808,0xe01c01c00801,0x80680d00700e,0x2a600001402808,0x306803807053,0x7206803800004,0x3953834,0x30960d15200e,0x100201c39003,0xe00801007007,0xe0680d0d8834,0x801202007009,0x901003a0100e,0x38c15411008,0x301c03801006,0x2800e00c0000e,0x380980e,0x90100180300e,0x300601c04009,0xe00801007007,0x16004008012fb,0x1602c018031b2,0x1c00c0180e,0x75f802d8200e,0xb010ea803000,0x50120180000e,0xe7fe03807002,0xe0d001c00807,0xe00203804009,0x40021a0072ea,0x1e01c00002000,0xe5d80780080e,0xe00001000800,0x700a01c07005,0xe03807000,0x901c0d807004,0x5da0d81e008,0x3c0780241e00e,0x407800c02000,0x30605cc900000e,0x3d0120d00980e,0x2264c0881e834,0x3406808811022,0x2200000011034,0x220680881a022,0xe64e00c1a022,0x30801cc297702e,0xe6c604486835,0x1b04608807307,0xe5980397480e,0x1c0380400e,0x39c01c0000000e,0xe00801009807,0xe0080380380e,0x875400007000,0xb0540a807000,0x200000800,0x101002d81808,0xb00009c13801,0x220440880024e,0x20901602d80022,0x90000380000e,0x40101c03800005,0xe0140380e,0x886200c0600e,0x900a0f40283d,0x220e40382680e,0x40401c0100000e,0xe0000380280e,0x1c01407009,0xe0380300e,0x101cb740480e,0x90000380100e,0x301c00c072de,0xe0160380000e,0xe00001dfd807,0xe1cc0706e,0x3101c0241e804,0x3d5de0c40400e,0xb0ca0100000e,0x407a0201e83d,0x900600002000,0x7201c01407005,0xe00800007087,0x2f1020b8c07424,0x3006c0407000,0x15f80601401806,0x200200401005,0x35ca3120f845,0x2204401801803,0x2004bfc11022,0x1701c43c01803,0x5e405c0380e,0xe1940200e,0x42e01c00002004,0xe5e608d7300e,0x50122d002000,0xe5d00380480e,0xe01c03804000,0x2201c02c0700e,0xe0440380700e,0x2f501c0880700e,0x30536608802004,0x3807022,0xe0440891a822,0xe01c03807018,0x180080100c018,0x8811018,0xe01c03811022,0xe88208807006,0xe01c0880700e,0x45ec0381100e,0x8811004,0x30801c03905022,0x601c08984822,0x220080100700e,0xe01c08811022,0xe00000011017,0xe0c801c07400,0xe00203804009,0xe01c190072e7,0x220440381100e,0x409c1382700e,0xe09c1380204e,0x2200e4c98900e,0x30060c403822,0x2201c08989031,0x220b00381100e,0x405a08803858,0x2200e01c02022,0x1404401c03807,0x300605011007,0x400207807022,0x1e0c800c0000e,0xe08e11c03a95,0x700e03800000,0xe01002404808,0x1e03c03802004,0x1e5c800c01803,0x4700e01c46314,0x1e00e01c72007,0x1e00e4cc0381e,0x2200001002311,0x400800002000,0x701c03803800,0x31501c0040080e,0x22044b8c01803,0xe004c5c11022,0x403c03800000,0x90120200f004,0xe00600c07008,0x711ec6403807,0x700e07803807,0x220000100201e,0x400800002000,0x801202404000,0x701c00c0180e,0x2204401c0700e,0x1e03c07811022,0xb01c0780101e,0x700201c0000e,0x1c0140700b,0xe01002007000,0xe01001002050,0x70020040380e,0x85c000c01b1a,0xa763602004050,0x906c03905808,0x6400603800004,0x394b036,0x401c0200400e,0x100201c07004,0x3600600c1b007,0x806c0d804008,0xe00000007036,0xe06c01002036,0x100e03801803,0x801002003801,0x800a0d80400b,0x1004008,0x801000004,0x306c00c0703c,0x100201c07003,0x801c03804007,0x3606c0d81e03c,0xe0884d18f036,0x2d9006ab407003,0x401cab802044,0x80160396d004,0x601403a29,0x10260001a00e,0x500a01417005,0x1302600000005,0x559e04c02813,0xe04883002805,0xe5b003812002,0x505c8ac02802,0xe026039b1003,0x30060d00982e,0x680d004803,0x1b00000c00003,0x3d00600c1a03d,0x90160001a034,0x3407a06c1e800,0xb0680d005834,0x36401cd9401834,0xe41a0b80000e,0x2d606801007035,0x803807000,0x3600800c0700e,0x3401c00154803,0xe00e039e380e,0x500e01de4000,0xe7940381a813,0x1c33803807,0x406a04c0282e,0x578a01c1a804,0x300a01402807,0x1306a0d41a003,0x500a0140982e,0xe0680141a034,0x2d70060d807003,0x8010c8807000,0x406a02402809,0x700a0141a804,0x300a01c02c10,0x906a0d41a003,0x2e05c01402805,0x30680141a034,0xe00a11a09aaa,0x782801c07427,0xe8520380000e,0x719f06003807,0x17f05c0b80000e,0x350080101a81f,0xd282e01c1b06c,0x3400600c1a007,0x17f0d81b01a835,0x340680b81706c,0x340120241a034,0xd08600d83e834,0x680d001803,0x7e64200004809,0x50100201a034,0x3400600c02809,0x500a01c1b005,0x3400600c02807,0x90120001a034,0x3406801402800,0xe01c03804008,0xe0120380700e,0xe01c03a2080e,0x4d01c0380700e,0x4c6480242684d,0x8e09823826022,0x90120240484c,0x901202592809,0x2211c08993809,0x30060d004809,0x500e0d815834,0x300601403805,0x90120d01a034,0x3405c0b815809,0x301c0d01a034,0xa54c00c00004,0x701cf240700e,0x1301403800807,0x50000380280e,0x3401803805007,0xe00e0380300e,0x1cb500080a,0xa01c1640500e,0x3401c0000000e,0x30000d002004,0x100201c00003,0xe00801007007,0x680381a034,0x3401c5e400000,0x340000d002004,0xa00c01803,0xe00e03807007,0x3406803801803,0x500a0140282b,0x3400a0d01a005,0xe00603802834,0x401c02c072a2,0x50160396a804,0x2ac00601403809,0x1c901c1e169000,0x700e0380300e,0x902606807001,0x300602004009,0x3400600c02805,0xb07a0f405834,0x90160d01a034,0x1c06807034,0xe01c06803805,0x2d200600007003,0x34016cb80701a,0x701d0a807009,0x3503403803801,0x1cb4000910,0xe0340380d00e,0x700e00007005,0x2e01c21c07001,0x4c09887]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_5 : List (List Nat) := [[w191,w243,w265,w297,w352,w360,w406],[w191,w243,w265,w297,w360,w406],[w191,w265,w297,w360,w406],[w193,w265,w285,w297,w360,w406],[w193,w265,w297,w360,0xffa8ffa8ffa8ffa8,w406],[w194,w214,w233,w265,w297,w360,w406],[w194,w214,w265,w294,w297,w360,w406],[w195,w214,w233,w243,w265,w297,w406],[w195,w214,w234,w265,w297,w360,w406],[w195,w214,w243,w265,w294,w297,w406],[w195,w214,w265,w296,w360,w406],[w195,w214,w265,w297,w299,w360,w406],[w195,w214,w265,w297,w316,w360,w406],[w195,w214,w265,w297,w318,w360,w406],[w195,w214,w297,w354,w360,w406],[w196,w214,w243,w265,w297,w406],[0xaa0a0000aa0a0000,w214,w265,w297,w360,w366,w406],[0xaa0a0a0aaa0a0a0a,w214,w265,w297,w356,w360,w406],[w197,w214,w243,w265,w297,w406],[w197,w214,w264,w265,w297,w360,w406],[w197,w214,w265,w297,w360,w406,w408],[w198,w214,w265,w297,w360,w371],[w198,w214,w265,w297,w360,w371,w406],[w199,w214,w265,w297,w356,w360,w406],[w201,w214,w265,w297,w360,w393,w406],[w203,w214,w265,w297,w356,w360,w406],[w203,w265,w297,w356,w360,w398,w406],[w203,w265,w297,w356,w360,w406],[w203,w265,w297,w360,w406],[w205,w214,w264,w265,w297,w360,w406],[w205,w214,w265,w294,w360,w406],[w205,w214,w265,w297,w360,w406,w408],[w205,w243,w265,w297,w360,w406],[w205,w261,w265,w297,w360,w406],[w205,w264,w265,w297,w360,w401,w406],[w205,w264,w265,w297,w360,w406],[w205,w265,w294,w360,w406],[w205,w265,w297,w356,w360,w406],[w205,w265,w297,w360,w393,w406],[w205,w265,w297,w360,w401,w406,w408],[w205,w265,w297,w360,w406],[w205,w265,w297,w360,w406,w408],[0xaaa0aaaaaaa0aaaa,w265,w297,w360,w406],[0xaaa2aaa2aaa2aaa2,w265,w297,w360,w406],[w208,w214,w216,w265,w297,w360,w406],[w208,w214,w217,w265,w297,w360,w406],[w208,w214,w219,w265,w297,w360,w406],[w208,w214,0xaf000f00af000f00,w265,w297,w360,w406],[w208,w214,0xafaa0f00afaa0f00,w265,w297,w360,w406],[w208,w214,w227,w265,w297,w360,w406],[w208,w214,w235,w265,w297,w360,w406],[w208,w214,w240,w265,w297,w360,w406],[w208,w214,w243,w265,w285,w297,w406],[w208,w214,w250,w265,w297,w360,w406],[w208,w214,w257,w265,w297,w360,w406],[w208,w214,w261,w265,w297,w360,w406],[w208,w214,w265,w277,w297,w360,w406],[w208,w214,w265,w282,w297,w360,w406],[w208,w214,w265,w285,w297,w387,w406],[w208,w214,w265,w290,w297,w360,w406],[w208,w214,w265,w294,w344,w360,w406],[w208,w214,w265,w294,w360,w401,w406],[w208,w214,w265,w297,w303,w360,w406],[w208,w214,w265,w297,w305,w360,w406],[w208,w214,w265,w297,w306,w360,w406],[w208,w214,w265,w297,w312,w360,w406],[w208,w214,w265,w297,w316,w360],[w208,w214,w265,w297,w322,w360,w406],[w208,w214,w265,w297,w324,w360,w406],[w208,w214,w265,w297,w336,w360,w406],[w208,w214,w265,w297,w339,w360,w406],[w208,w214,w265,w297,w352,w360,w406],[w208,w214,w265,w297,w356,w387,w406],[w208,w214,w265,w297,w360,w366],[w208,w214,w265,w297,w360,w366,w406],[w208,w214,w265,w297,w360,w371],[w208,w214,w265,w297,w360,w393,w406],[w208,w214,w265,w297,w360,w398,w406],[w208,w254,w265,w297,w360,w406],[w208,w265,w293,w297,w360,w406],[w208,w265,w297,w360,w382,w406],[w208,w265,w297,w360,w386,w406],[w210,w265,w297,0xfafaf0fafafaf0fa,w360,w406],[w210,w265,w297,w360,w401,w406],[w211,w214,w265,w285,w297,w360,w406],[w211,w214,w265,w297,w360,w401,w406],[w212,w214,w265,w285,w297,w360,w406],[w212,w214,w265,w297,w360,w401,w406],[w212,w265,w285,w297,w360,w406],[w212,w265,w297,w345,w360,w406],[w212,w265,w297,w360,w388,w406],[w212,w265,w297,w360,w401,w406],[w213,w265,w285,w297,w360,w406],[w213,w265,w297,w360,0xffaaffa0ffaaffa0,w406],[w214,w216,w265,w297,w360,w406],[w214,w217,w265,w297,w360,w406],[w214,w219,w265,w297,w360,w406],[w214,w220,w265,w297,w360,w406],[w214,w224,w265,w297,w360,w406],[w214,w225,w265,w297,w360,w406],[w214,w226,w265,w297,w360,w406],[w214,w228,w265,w297,w360,w406],[w214,w229,w234,w265,w297,w360,w406],[w214,w230,w265,w285,w297,w360,w406],[w214,w230,w265,w297,w360,w406],[w214,w233,w243,w265,w352,w360,w406],[w214,w233,w265,w334,w360,w406],[w214,w233,w265,w352,w360,w406],[w214,w234,w265,w285,w297,w360,w406],[w214,w234,w265,w290,w297,w360,w406],[w214,w234,w265,w297,w360,w368,w406],[w214,w234,w265,w297,w360,w391,w406],[w214,w236,w265,w297,w360,w406],[w214,w238,w243,w265,w297,w360,w406],[w214,w238,w265,w297,w356,w360,w406],[w214,0xc4c4ccccc4c4cccc,w265,w297,w360,w406],[w214,0xc4ccc4ccc4ccc4cc,w265,w297,w360,w406],[w214,w239,w265,w297,w360,w406],[w214,w240,w265,w297,w360,w406],[w214,w242,w265,w297,w360,w371],[w214,w243,w250,w265,w297,w360,w406],[w214,w243,w258,w265,w297,w406],[w214,w243,w261,w265,w297,w360,w406],[w214,w243,w265,w266,w297,w406],[w214,w243,w265,0xce0ace0ace0ace0a,w297,w360,w406],[w214,w243,w265,w268,w297,w360,w406],[w214,w243,w265,w269,w297,w360,w406],[w214,w243,w265,w274,w297,w360,w406],[w214,w243,w265,w279,w297,w360,w406],[w214,w243,w265,w282,w297,w360,w406],[w214,w243,w265,w286,w297,w406],[w214,w243,w265,w293,w297,w406],[w214,w243,w265,w294,w352,w360,w406],[w214,w243,w265,w297,w309,w360,w406],[w214,w243,w265,w297,w320,w360,w406],[w214,w243,w265,w297,w325,w360,w406],[w214,w243,w265,w297,w334,w360,w406],[w214,w243,w265,w297,w344,w360,w406],[w214,w243,w265,w297,w350,w360,w406],[w214,w243,w265,w297,w351,w360,w406],[w214,w243,w265,w297,w360,w366,w406],[w214,w243,w265,w297,w360,w371],[w214,w243,w265,w297,w360,w374,w406],[w214,w243,w265,w297,w360,w393,w406],[w214,w243,w265,w297,w362,w406],[w214,w243,w265,w297,w365,w406],[w214,w243,w265,w297,w366,w406],[w214,w243,w265,w297,w368,w406],[w214,w243,w265,w297,w374,w406],[w214,w243,w265,w297,w382,w406],[w214,w243,w265,w297,w390,w406],[w214,w244,w265,w297,w353,w360,w406],[w214,w246,w265,w297,w360,w406],[w214,w247,w250,w265,w297,w360,w406],[w214,w247,w265,w297,w360,w366,w406],[w214,w247,w265,w297,w360,w406],[w214,w248,w265,w297,w356,w360,w406],[w214,w248,w265,w297,w360,w406],[w214,w249,w265,w297,w360,w406],[w214,w250,w265,w294,w360,w406],[w214,w250,w265,w297,w356,w360,w406],[w214,w250,w265,w297,w360,w366,w406],[w214,w250,w265,w297,w360,w406],[w214,w250,w297,w360,w406,w408],[w214,w251,w265,w297,w360,w406],[w214,w251,w297,w360,w406],[w214,w252,w254,w265,w297,w360,w406],[w214,w252,w265,w297,w360,w374,w406],[w214,w252,w265,w297,w360,w406],[w214,w253,w265,w297,w356,w360,w406],[w214,w253,w265,w297,w360,w406],[w214,w254,w265,w297,0xfcf4fcf4fcf4fcf4,w360,w406],[w214,w254,w265,w297,w356,w360,w406],[w214,w254,w265,w297,w360,w374,w406],[w214,0xcc44cccccc44cccc,w265,w297,w360,w406],[w214,w255,w265,w297,w360,w406],[w214,w256,w265,w297,w360,w406],[w214,w257,w265,w297,w360,w406],[w214,w259,w261,w265,w297,w360,w406],[w214,w259,w265,w297,w360,w393,w406],[w214,w259,w265,w297,w360,w401,w406],[w214,w259,w265,w297,w360,w406],[w214,w260,w265,w297,w356,w360,w406],[w214,w260,w265,w297,w360,w406],[w214,0xccc0cc00ccc0cc00,w265,w297,w360,w406],[w214,w261,w264,w297,w360,w401,w406],[w214,w261,w264,w297,w360,w406],[w214,w261,w265,w285,w297,w406],[w214,w261,w265,w294,w360,w406],[w214,w261,w265,w297,w356,w360,w406],[w214,w261,w265,w297,w360,w393,w406],[w214,w261,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_5 : LevelN true n26_T 6 n26_d6_5 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x2e04402417037,0xe6660389a82e,0x1302621c1702e,0x901208811022,0x2405c0b817022,0x220440913f02e,0x20e6644d41702e,0xe01c038a682e,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x2e01202404809,0x240480b811022,0x901202412024,0x9012cd004809,0x2e0440b804809,0x4d04413407022,0x2209a0381100e,0x220a401029004,0x2201202404822,0x901203401803,0x2200c03804822,0x2201c0380700e,0x4d02e0381100e,0x909a01026804,0x1701c0380484d,0x3c301c08801803,0xe0120380400e,0x1607a02004808,0x700401c011cc,0x601c01807004,0x500a01403803,0x539a15403b3a,0x550080102a805,0xb01001402808,0x1600600c0b005,0x500a01402805,0x50aa0140280b,0xe0120395a809,0xe00003990806,0x366e01807006,0x901c01c00805,0x50000380300e,0x43300a17004005,0x5501002002805,0x501615402004,0x502c00c01816,0x500a02c2a805,0x550aa01405805,0x300600400805,0x700a01402004,0x500a04c01007,0x10020040b013,0xe016018002bc,0xb0000380580e,0x130040040080e,0x1300e01c02004,0x500a04c01002,0xe42004800801,0x401c01807003,0x800c03803004,0x218a0059f22e,0x554000c01845,0x3004014bbc0d,0x2ff00c01801003,0x1c03806c0d802,0xc31401006,0x301c03801006,0x4100e00c00004,0xe0040180000e,0x10000380280e,0x2e01c10807007,0xe03602417037,0x2e6900b807349,0x2e05c4441202e,0x9036969a3901,0x2e422d140481b,0x2403606c0d82e,0xe01c0380d82e,0xe01c0380700e,0xe01c0380700e,0x90120380700e,0x1b0360b804809,0x240480901202e,0x901202404809,0x901202404b46,0xe0360b80d82e,0x601c01807003,0x3d00a0140300e,0x80100140285b,0x3d0160f401803,0x500a0140280b,0x3d00a01402805,0x500a02c1e80b,0x400803804805,0x601c01807006,0xe002d3404805,0x102601807006,0x500a01400801,0x2405c00417005,0x10020054002e,0x21200a0040282e,0xe00c0380082e,0x100201803006,0x100a01402805,0x2469c00400801,0x100a01536824,0x100a96da7801,0x169c1a004805,0xe048d3c12001,0x2404801807006,0x2e00a02404805,0x240480b800801,0x2404809012024,0x5b07a0901e824,0x500a01402805,0x2407a01402805,0x500a0142d83d,0x500a01402805,0x2404809002805,0x500a01402824,0x500a02402805,0xe00c03802805,0x2405c0b800806,0x3510020b817112,0x500a01402a5c,0x10020b909805,0x105c00400801,0x600c0380300e,0x2416a091a7006,0x50020052eb54,0x500a01402805,0x900a01402809,0x100200400809,0x6f00200400801,0x35201201403344,0x16ac091aa001,0xe01c03800824,0xe01c0380700e,0xe01c0380700e,0x500a0380700e,0x100200402805,0x2404809012001,0x500200400801,0x900a01402805,0xe00200400801,0x601c01807024,0x240ce09001024,0x2404809012024,0x504801412024,0x904802402809,0x3530480b812351,0x104800417001,0xe01c03812024,0xe01c0380700e,0xe01c0380700e,0x500a0380700e,0x100200402805,0x2404809012001,0x500200400801,0x100201402805,0xe01c03800801,0xe01c0380700e,0xe01c0380700e,0x500a0380700e,0x100200402805,0x2404809012001,0x500200400801,0x900a01402805,0x100200400801,0x1c01801047,0x100000c01847,0x900000c0000e,0xe00000c07000,0x700a01c07005,0xe02c07000,0x401c00c0700e,0xe01c00003b85,0x1c014073c4,0x310100101880e,0x779600007298,0xe00604c09807,0x299054a4c073cc,0x1701cc0007000,0x1353405c03804,0xe02603800001,0x1ca50073cd,0x1300e00007008,0x302603800013,0xe01c01c0700e,0x700a01c07006,0xe00603007000,0x50060380400e,0xe0120381eacd,0x30000380d805,0x380000e,0x501c0240700e,0xe81e0380000e,0xe00001c02807,0x29700600c01803,0x120254e003,0x33700002400009,0x7864400c01abb,0x7800058c3c000,0x2b3012738018e5,0xe0060380200e,0x2b4012009af800,0x2b0040380080e,0xb01c0380000e,0xf0140380e,0xe00001c3a80e,0xe01203802809,0x300003843ab7,0x1001c01c0700e,0x80100540a80b,0x57400400802,0x30100000400001,0x1c01602c0580b,0x35c00034c05800,0x1caf000802,0x1001c0000000e,0x300600c01803,0x52f103802803,0x200400400802,0x200000800,0x1b03600c01806,0xc60040000e01c,0x1c00007000,0xe00a03807000,0xe01c0000700b,0xb01c0380c80e,0x30060000000b,0xe53a0380e01c,0xe0600380700b,0x2bd06e0380700e,0xb3bc02c0580e,0xe01c06db01b4,0x1c00600c00000,0x601c0380700b,0xb0000000e017,0x30060380700b,0xe01c0e14f00e,0xe01c0700700e,0x36100c0380e00e,0x2c0581c,0x36401c0390a01b,0xe01c00c0181c,0x380360380d80e,0x306200c1880e,0x1c03801c0700e,0x3100600c18807,0xe0380380e00e,0x30280a40e029,0x1c00e01c0181c,0x2303601c03807,0x300608c0e007,0x701d0200701c,0xe01c19403801,0x6501cb2c07001,0xe00e03a0480e,0x101c19807066,0xe0cc0396400e,0x43f86edcc07066,0x52560038c580e,0x520a401029004,0x1104c7dc08137,0x36f6dc04401803,0xe01c038fb937,0xe880ac8072b2,0xe0081380204e,0x157298dd9b900e,0xe06200c01831,0xe01c03a20006,0xe5720395c80e,0x402e0100b806,0xe3fc305bb370,0x1700600c0b80e,0xe6ec039a200e,0x405ab2964ac7,0x1396dedb80202d,0x230467e0131f8,0x300608c9c810,0x5601615807023,0x1b0160380580e,0x301a00c05ab8,0x901202c0d80d,0x1100600c05809,0xb01202c04809,0xe07005c07009,0xe0360380700e,0x302e0180701b,0xb03606c0181b,0x1703602405809,0x1703605c0700e,0x1e01c02c01803,0x1c0000380000e,0x203606c0f01e,0x61cc0700101c,0x700801003806,0x4701002404808,0x40080780200e,0x30060780000e,0x26ee00003003,0xe6cc0380f01e,0xb01600007000,0x46260700580b,0xe01c01d49804,0xe00200407007,0xb00000c01800,0x1c00007215,0x40080201b036,0xe00801007008,0xe00400807,0x3606c00001803,0x80000380000e,0x2910080118d00b,0x701c00c0180e,0x801001c00801,0xe01002002b7d,0x16401c0001a800,0x500a0d41a800,0xe0680d002805,0x400003802004,0xe01c01c00004,0x3400600c1a007,0xe0000381a005,0x40080d007000,0x4010038072ab,0x100201c04004,0x340680d152807,0xe068e041a034,0x3406800007000,0x1c0100200e,0x100e00002004,0xe01c0d003801,0x340680d01a834,0x3230000380000e,0x600c00801002,0x801c0100200e,0x400e02004809,0x1600c01803804,0x16004059c3016,0x33d400528853,0x19986a01dc4015,0xd00800c08807,0x1c000071ed,0x3006020069e7,0x700600c03808,0xd00e01002007,0x700e034069b5,0x901c03804007,0x901208811009,0x400c0180481f,0x500c02418804,0x501201404809,0x1400a01c03809,0x1400a02402004,0x300e66829809,0x533dc00c02015,0x400200c03989,0x33d400c03805,0x100801d47001,0x171000dc5803,0x1c00007007,0x400e01c12b02,0x400e01004809,0x400801403804,0x700e02404805,0xe701c12c12825,0x101c00407007,0x42b00e03825807,0xe51a00c0380b,0xe01c00007000,0xe01c14c0480e,0x40120240200e,0xb00e00400807,0x901202c02004,0xe00003810821,0x901c03807000,0x401c03807007,0x400e01004809,0x3006e4c03804,0x700e02404a8b,0x90000380000e,0x901208811009,0xe01c03804804,0x100201c0205d,0x28a00600dcb007,0x3970ba02404809,0x1c00007009,0x91d023404809,0x401c03802009,0x3100e00400807,0x90120c401803,0x24f00c11404831,0x41100a00c22806,0x300600c02845,0x4500600c01803,0x400200400803,0x400e04c03807,0x1700e01002007,0x1702e60044017,0x400200400801,0x1702e01402804,0x1300800400801,0x153e04d87b0e,0x500e00400801,0x1400801002004,0x101c0500a014,0x900605401804,0x500600542015,0x1900601000809,0x150a06000003,0x2e05c0b817003,0x401c0040200e,0x100204c02801,0x400ae6801803,0x700e00400804,0x30506e0dc06805,0x500e01403812,0x502601402807,0x39d00200409360,0x5008015cd805,0x136c01402005,0x76648d802801,0x500e74804007,0x700001d2a009,0x25501200403819,0x500601c01807,0xe01600c03804,0xb00f048038e9,0x32401c13400807,0x701602475004,0x727401400005,0xeb00603805801,0x701201c05809,0x500600403a56,0x450c05004003,0x800a004018b6,0x300201000804,0x28702005001810,0x200200401801,0x300401801006,0x500600400802,0x300601402805,0x500600c01803,0x300200c01803,0x300201422803,0x1700606001803,0x100600544018,0x1500608c01801,0x316c01144823,0x1301c03800801,0x500a00400801,0x40640c800a57,0x21700a00403804,0x100204c00b9e,0x105a01402801,0x500201c02004,0x130260040a815,0x150020040ab5c,0x4008a040a814,0x500e01c0a815,0x600c00400805,0x500200400813,0x1502a0040a005,0x1500201c02004,0x700e0600c001,0x1800200409813,0x4008a080c017,0x100a0140c018,0x400803807001,0x2f0020040b817,0x100a01002001,0x100204c00817,0x105402004001,0x500801002004,0x266a0040a014,0x336e02004805,0x1c00401801,0x100204c0000e,0x703401403801,0x3a200803807004,0x10029f401803,0x151f000d0c005,0x154f6011d2278,0xe000039d38f7,0x300e0547b800,0x100200c03803,0x2702a0553c003,0x902a00c0a827,0x11402a9e801804,0x1c000073a8,0x400801c04008,0x300200401807,0x802a00c01815,0x1501009c13808,0x20000380000e,0x300e00400802,0x100201003803,0x1500600c0a804,0x2700200402805,0x3d07a0040a827,0x30100200580b,0x300601402803,0x2700a01404008,0x2a00605404027,0x27a00600c02014,0x157560048a82a,0x1000800c08015,0x3ac1f00a800a7b,0xe00003804015,0x100202c05800,0x400e01002007,0x302a01000801,0x10100200a803,0x1501009c13801,0x2704edb413b68,0x2704ee9002004,0x2704e09d3e027,0x2701002013808,0x100209c13bab,0xe04e09c00827,0x601600007000,0x80020040300b,0x100802002004,0x400805402001,0x801002004015,0x1500200400801,0x601605413827,0x80100200300b,0x100200400808,0x800c02c0300b,0x100202004008,0x2704ee9400801,0x100200400a79,0x101002004008,0xca00600400801,0x184ee0113a818,0x1c000070c9,0x90120200c0c9,0x300000001808,0x303006014275,0x27600601000018,0xe0000388b018,0x1801c03807000,0x90120200700e,0x300000001808,0xe05000000018,0x2f01002402819,0x402e0bc01801,0x11705e9d801803,0xe0320380c001,0x40060bc0c018,0xca05e0053b818,0xe0000380000e,0x50100380700e,0x100201004005,0x280080100c004,0x1800200402805,0x1c00007018,0xe0160380700e,0x80080100400e,0x3b000800400804,0x80109cc01803,0x8150ec400801,0x1c00007219,0x1004d8400813,0x7200e01c25801,0x3b200803807004,0x500a9c801803,0x54bced000801,0x176a86802801,0x130000380000e,0x501000400801,0xe01c01004005,0x1700600c0b804,0x1700201400801,0x26e0282e001801,0xb70289c40225f,0x1c00d6034e,0x30282dc0000e,0x100600c03807,0x140289b801801,0x401001401814,0xe23005138003,0x901200007000,0x300801c03804,0x302800c00801,0x140120240a003,0x1c00007009,0x300200400802,0x100800c03807,0x300605002001,0x100a00400814,0x1582d3c00814,0x127600400804,0x1400200c01803,0x90129bc01803,0x3b905a0b400801,0x500a0500a13b,0x700a01400801,0x500a01402807,0x3d002005303b9,0x500a0140283d,0x500600c04008,0x1402801402805,0x1505a00c04805,0x2d4e000c01804,0x2302898400919,0x2d4e208c02003,0xe012015310b8,0x100200007000,0x400801c03804,0x302801000801,0x100a0140a003,0x100a0b40a001,0x4805]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6_6 : List (List Nat) := [[w214,0xccc0ccccccc0cccc,w265,w297,w360,w406],[w214,w262,w265,w297,w360,w401,w406],[w214,w262,w265,w297,w360,w406],[w214,w263,w265,w297,w360,w406],[w214,w264,w265,w285,w297,w401,w406],[w214,w264,w265,w285,w360,w401,w406],[w214,w264,w265,w293,w297,w360,w406],[w214,w264,w265,w297,w301,w360,w406],[w214,w264,w265,w297,w323,w360,w406],[w214,w264,w265,w297,w343,w360,w406],[w214,w264,w265,w297,w360,w362,w406],[w214,w264,w265,w297,w360,w386,w406],[w214,w265,w266,w297,w360,w406],[w214,w265,w268,w297,w360,w406],[w214,w265,w269,w297,w360,w406],[w214,w265,w274,w297,w360,w406],[w214,w265,w275,w297,w360,w406],[w214,w265,w277,w297,w360,w406],[w214,w265,w279,w297,w360,w406],[w214,w265,w282,w297,w360,w406],[w214,w265,w285,w289,w297,w360,w406],[w214,w265,w285,w297,w313,w360,w406],[w214,w265,w285,w297,w314,w360,w406],[w214,w265,w285,w297,w316,w360,w406],[w214,w265,w285,w297,w401,w406,w408],[w214,w265,w285,w308,w360,w406],[w214,w265,w285,w360,w401,w406,w408],[w214,w265,w288,w297,w360,w406],[w214,w265,w289,w297,w360,w406],[w214,w265,w293,w297,w360,w406,w408],[w214,w265,w294,w343,w360,w406],[w214,w265,w294,w344,w360,w406],[w214,w265,w294,w352,w360,w406],[w214,w265,w294,w356,w360,w398,w406],[w214,w265,w294,w360,w398,w406],[w214,w265,w297,w301,w360,w406,w408],[w214,w265,w297,w302,w356,w360,w406],[w214,w265,w297,w304,w356,w360,w406],[w214,w265,w297,w307,w360,w406],[w214,w265,w297,w310,w316,w360,w406],[w214,w265,w297,w312,w316,w360,w406],[w214,w265,w297,w313,w360,w406],[w214,w265,w297,w314,w360,w406],[w214,w265,w297,w316,w356,w360],[w214,w265,w297,w316,w360,w365,w406],[w214,w265,w297,w316,w360,w404,w406],[w214,w265,w297,w319,w360,w406],[w214,w265,w297,w323,w360,w406,w408],[w214,w265,w297,w323,w406,w411],[w214,w265,w297,0xf500ff00f500ff00,w406],[w214,w265,w297,w325,w356,w360,w406],[w214,w265,w297,0xf5ff0000f5ff0000,w360,w406],[w214,w265,w297,w327,w360,w406],[w214,w265,w297,w330,w360,w406],[w214,w265,w297,w332,w360,w406],[w214,w265,w297,w333,w360,w406],[w214,w265,w297,w334,w356,w360,w406],[w214,w265,w297,w334,w360,w382,w406],[w214,w265,w297,w339,w360,w406],[w214,w265,w297,w342,w360,w406],[w214,w265,w297,w343,w360,w406,w408],[w214,w265,w297,w344,w356,w360,w406],[w214,w265,w297,w344,w360,w387,w406],[w214,w265,w297,0xfc0cfc0cfc0cfc0c,w360,w406],[w214,w265,w297,w348,w360,w406],[w214,w265,w297,w350,w360,w406],[w214,w265,w297,w351,w360,w406],[w214,w265,w297,w356,w360,0xff0a0a0aff0a0a0a,w406],[w214,w265,w297,w356,w360,w364,w406],[w214,w265,w297,w356,w360,w366,w406],[w214,w265,w297,w356,w360,w371],[w214,w265,w297,w356,w360,w381,w406],[w214,w265,w297,w356,w360,w384,w406],[w214,w265,w297,w356,w360,w389,w406],[w214,w265,w297,w356,w360,w393,w406],[w214,w265,w297,w356,w360,w398,w408],[w214,w265,w297,w356,w360,w401,w408],[w214,w265,w297,w356,w368,w406],[w214,w265,w297,w356,w386,w406],[w214,w265,w297,w356,w387,w406],[w214,w265,w297,w356,w400,w406],[w214,w265,w297,w358,w401,w406],[w214,w265,w297,w359,w399,w406],[w214,w265,w297,w359,w401,w406],[w214,w265,w297,w360,w361,w406],[w214,w265,w297,w360,w362,w406,w408],[w214,w265,w297,w360,w363,w406],[w214,w265,w297,w360,w364,w406],[w214,w265,w297,w360,w366,w406],[w214,w265,w297,w360,w366,w408],[w214,w265,w297,w360,w367,w406],[w214,w265,w297,w360,0xff0ff000ff0ff000,w406],[w214,w265,w297,w360,w371],[w214,w265,w297,w360,w371,w403],[w214,w265,w297,w360,w371,w403,w406],[w214,w265,w297,w360,w372],[w214,w265,w297,w360,w372,w406],[w214,w265,w297,w360,w374,0xfff5f0f0fff5f0f0,w406],[w214,w265,w297,w360,w374,w408],[w214,w265,w297,w360,w375,w406],[w214,w265,w297,w360,w376,w406],[w214,w265,w297,w360,w377,w406],[w214,w265,w297,w360,w378],[w214,w265,w297,w360,w378,w406],[w214,w265,w297,w360,w380,w406],[w214,w265,w297,w360,w381,w406],[w214,w265,w297,w360,w383,w406],[w214,w265,w297,w360,w384,w406],[w214,w265,w297,w360,w386,w406,w408],[w214,w265,w297,w360,0xffc00000ffc00000,w406],[w214,w265,w297,w360,w389,w406],[w214,w265,w297,w360,w393,w401,w408],[w214,w265,w297,w360,w393,w406],[w214,w265,w297,w360,w393,w408],[w214,w265,w297,w360,w394,w406],[w214,w265,w297,w360,w395,w401,w406],[w214,w265,w297,w360,w395,w406],[w214,w265,w297,w360,w396,w406],[w214,w265,w297,w360,w397,w401,w406],[w214,w265,w297,w360,w397,w406],[w214,w265,w297,w360,w402],[w214,w265,w297,w360,w402,w406],[w214,w265,w297,w360,w405,w406],[w214,w265,w297,0xff0aff00ff0aff00,w406],[w214,w265,0xf8f0f8f0f8f0f8f0,w360,w406],[w264,w265,w285,w297,w341,w360,w406],[w265,w285,w297,w341,w360,w406,w408],[w265,w297,w341,w349,w360,w406],[w265,w297,w341,w360,w406,w409]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_6 : LevelN true n26_T 6 n26_d6_6 :=
  levelStep_fast (nl := 945) (nx := n26_x5) (hintWords 2048 5 [0x10000380000e,0x400a01402001,0x1400800400804,0x500a05002004,0x35002805000801,0x1c4f0022c2,0x40080040000e,0x400e01c02001,0x1400800400804,0x13c77605001803,0xe0000380a014,0xe01c03807000,0x400801402804,0x377801000801,0x100a01535003,0x900a98dde801,0xe48a9011fbb9,0x1dc0060202200b,0x300a8dc01803,0x300e11001809,0x2400e01401973,0x9006e5802809,0x37440cc00803,0x2400c03801801,0x3b400600401bb2,0x1cc4007004,0x10000080000e,0x100e01000804,0x700e01000801,0x100201003804,0x300605002001,0x100200403814,0xe0000380a005,0x402a02c05800,0x1502a02002015,0x700600c03815,0x800600400803,0x500a02004008,0x10000380000e,0x1502a01000804,0x400e00c01807,0x301001000801,0xe02a05404003,0x1c00007018,0x180000600700e,0x90100600c000,0xc04009,0x205a03807003,0x1c0017e80e,0x100000400002,0x400e01c02000,0x1400800400804,0x202405001803,0x3102805001002,0x1c0c407031,0xb01602c0000e,0x90080240d80b,0xe00802c18804,0x100201c0200e,0x600c00007,0xe10ec1818831,0x1c00007333,0x500a0140302e,0x36200a01402813,0x400201000887,0x3c500001c03800,0xe00a03802004,0x24d00600de3004,0x3c843601402805,0x1c05c0b805,0x102604c0000e,0x901001000804,0x400805c04009,0x80380980e,0x13e79600001803,0x33370e00b817,0x700e6721c940,0x24601a01001852,0x433b0e803801,0x833c1e003801,0x302a00c01807,0xb6dc01c00a47,0x901092803a41,0xe01603800bcf,0x520080100700b,0x901202405852,0x10020240680b,0x7484019b7809,0x17a400403a4b,0xe00002c0000e,0xd01604400182,0xd01a01006804,0x700203807001,0xe01c0700e,0xb05802c03800,0x1c0000700b,0xd0080340200d,0x100600c0080d,0x700e00c01807,0x1407a801c02004,0x1df00802c07044,0x23b008010041b9,0xe002f5d18008,0x500a0140280e,0x50ba01402805,0x972e01402c33,0x500e01c04805,0x300602004009,0x301200c0700e,0x3103602c04803,0x90160241880b,0x300a01404809,0x907a01403003,0x500a02404b34,0x500a76802814,0x500e01c04805,0x800a02004809,0x700ed1401803,0x3460120f404007,0x1400a01404809,0x900a01c03809,0x301002004805,0x50ce02c07003,0x900801002809,0x728e02400bdd,0x14801201c01000,0x700e00c02007,0x1c02c29003,0x2ca0380000b,0x100001c00007,0x400e01000804,0x300603403804,0x1f20065c83c00d,0x77c27cc009d3,0x7152014b6078,0x1f300600401803,0xe00003803805,0x400e035ae800,0x400e7c40380d,0x801a0340680d,0x22001a01004004,0x1e800e01002007,0x1c1142280d,0x700801c0000e,0xd0a414829004,0x700800402001,0x301a01c02004,0x33708a11406803,0x33aa00c018f1,0x323a00c01803,0x101202404803,0x17ce02400801,0x500600cd3001,0x734e00404805,0x37d000c00803,0x3e700e005f0805,0xe00003801809,0x400a095af000,0x304a09402005,0x901202401809,0x700e00c01807,0xe08801c03807,0x900a5d00200b,0x4634001002007,0x700a01402807,0x507403807007,0x707601c02805,0xe01c01c03805,0xe01c0380700e,0xe01c0240700e,0xe01c03807007,0x90120380700e,0x700e01c04809,0x3a0760ec1d007,0x900e01c03807,0x700e02404809,0x701c02c03807,0x70020380080e,0xe0000380480e,0xe01c03803800,0x300857802393,0x901202401809,0xe00e00c01807,0x901c01c0380e,0x780000380000e,0x40160380700e,0x30420840200b,0x901202401809,0xe00e00400807,0x73016085fd00e,0xb00001011022,0x220001cc02000,0x400002db1822,0x1204e7002000,0x600c0380080e,0x3fe00e03807007,0x907a57001803,0x1c02404b25,0x311d82400000e,0x406201018809,0x31062010a9831,0x901c00c07003,0x100e02404943,0x3101202403801,0x3d64c0881e80b,0x80c402022,0x2204408800004,0x620c418831,0xb00001018804,0xe0060c401804,0xb8620f407003,0x900e00400807,0x364e0240700e,0x923c1380704d,0x72960240380b,0xb09a0380700e,0x1016005fd809,0xb016c1c03801,0x160000700b,0x1b0160003a80e,0x156008e543a80b,0xe00203800804,0xe03807007,0x907a00001803,0xe00003804809,0x472c06c0d800,0x34c902802155,0x90120380180e,0x900e00400807,0x5d00c03812009,0x40c00702804805,0x500e02402004,0x500e03805803,0x3801c03800005,0xb0030140480b,0x801201c00801,0x80000380000e,0x400201000808,0x102a0a80282a,0x801001000804,0x400802404808,0x1500800402801,0x2f05e05401803,0x66203802805,0x50000bc0000e,0x1803001437005,0xe00803817805,0x501c01417804,0x40080bc0280e,0x1800800002800,0x1c06001803,0x140120500000e,0xba0280100a004,0x70060500a004,0x301202403803,0x901200c00801,0x33a0000380000e,0x400205002805,0x400a00402005,0x300e00c02805,0x402801402807,0x400201400804,0x1401200c01809,0x301203819005,0x300200400801,0x300c00803002,0x300600c01803,0x500a01401803,0x300600c01805,0xe00600c01803,0x2e05c0b800803,0x301000c0080e,0x300200400801,0x35100a53c20347,0x600c00408040,0x50020540a815,0x100200411805,0x5004c2001803,0x2e01c0b807005,0x3b5004d9000801,0x801099609801,0x100235510805,0x1702e00c01801,0x500205c0700e,0x10020040c005,0x1400400801803,0x102002004001,0xe00600c00801,0x1400403807002,0x701001c03802,0x704608c03807,0x34b69400c01802,0x2bf0d82b43634c,0x405a0101686c,0x700e51003807,0x14400e08c11807,0x34d04600c01823,0x6c1581b1a9b52,0x2d0080b4362c3,0x701001c03804,0x704608c03807,0x2300600c11945,0x39e0000380000e,0x41f4011d1001,0x700a01d3341a,0xe00203801805,0x100203819003,0xe00200400832,0x41606402402806,0x483800e0d001,0xe00003800804,0x402a0040a800,0x702a05402015,0x100600c03803,0x100200400803,0x1c00007001,0x80080200a815,0x400e01003804,0x300200c0a815,0x100600c00801,0xb0000380000e,0x402a0040a80b,0x702a04002015,0x801000c03803,0x100200c00803,0x106d200400801,0x1bc02a04008374,0x1574e0540a815,0x100100400a815,0x300604004008,0x102000400810,0xe00003808146,0x40020a815000,0x1f985ef4002001,0x7008f38039fa,0x1002001008004,0x400201008004,0x30060045d801,0x1c00007001,0x1500805402815,0x300202004004,0x301002001801,0x300200401801,0x300600c00803,0x500a01402803,0x200200400801,0x300601801006,0x300600c01803,0x300600c01803,0x500200400801,0x300601402805,0x3586b2d5c01803,0x259c01855006,0x50062c001bb8,0x1fd00a7f402805,0x500200c00803,0x900a009ad005,0x300202111005,0xb00c02c00803,0x801002004006,0xb00200400801,0x801001805806,0x100200404008,0x151f2055d3001,0x800200400801,0x100202004008,0xe00003800801,0x601601805800,0x1500805402015,0x30100540a815,0x801002001808,0x100600401808,0x100200400801,0x900a06007001,0x1801c0600c008,0x1bd0300600700e,0x180300600c018,0x30060600c018,0x103000400818,0x6c05e0bc0c0f2,0x6c0d81b19d981,0x1c0019c00e,0x2f0300600002f,0x401c0100702f,0x401202004808,0x80000202f,0xe00600c0706c,0x500a0140c018,0xe000ce407005,0x180300000c000,0x1800806002818,0x501c01407004,0xe00000c00003,0xb01c03801803,0xe0000380000e,0x4760005cf80e,0x84cf088020c3,0x801000c04003,0x100200c00803,0xe01c03807001,0xe01c0380700e,0xe01c0380700e,0x501c0380700e,0x100201402805,0xcb030eb800801,0x100200400818,0x100a01402805,0x1c00400801,0xe01c0380000e,0x40300100c00e,0x80300600c018,0x500a01404005,0x300200c02805,0x100200400801,0xe0000380700e,0x402e0040b800,0x802e05c02017,0xe00601404005,0x100200407003,0x800002001,0x2e05c0b817,0x901001000004,0x301c00c04808,0x101c0380080e,0xe00003801309,0x4180011d9000,0x800e02134425,0xe00601402807,0x100200407003,0x500a10985001,0xe69203802805,0x36505c00007000,0x417e011d9842,0x500e00003800,0xe00603801a23,0x2400203807001,0x4134620200300e,0x42800709400c18,0x1c00402004,0x140020500000e,0x140280100a004,0x300e00c03803,0x100200401801,0xe00003800801,0x502801402800,0x400802402009,0x1400a01c02007,0x100200c00803,0x2c46a800401803,0x100200c00809,0x140000380000e,0x140460100a004,0x500e00c03803,0x100600401805,0x2300200400801,0x1402819c0a023,0x901208c11814,0x2300600c04823,0xbc00208c00801,0x1cd0807023,0x140000080000e,0x140460100a004,0x300e00c00801,0x500e01c01807,0x100600401823,0x300600400801,0x7010b15aa801,0x1c00007003,0x140080501f03e,0x2302808c11804,0x300e00c03803,0x400200401801,0x68203800804,0x230000080000e,0x40280100a002,0xe00e0380380e,0x200407001,0x35600cd1000800,0x73f601c042c6,0x34301c010a0801,0x2be0000380000e,0x400219c16800,0x3cf04608c02001,0x230087eca0bd2,0x1f500e01003804,0x404601011823,0x124000402001,0x600400401803,0x500a01403002,0x100200400805,0x500c00803002,0x100201402805,0xb9028edc00801,0x100200400814,0x100a01402805,0x1c00400801,0x200c0080000e,0x40280100a006,0x30280500a014,0x500a01401805,0x300200c02805,0x100200400801,0xe00003800801,0x477803807000,0x34d30b0020ab,0x500a01401805,0x100200c00803,0xe01c03807001,0xe01c0380700e,0xe01c0380700e,0x501c0380700e,0x100201402805,0x320640cc00801,0x100200400833,0x100a01402805,0xe01c00400801,0xe01c0380700e,0xe01c0240700e,0xe01c03807007,0x90120380700e,0x700e01c04809,0x5d0ba1742e807,0x900e01c03807,0x700e02404809,0x1e90e801c03807,0x734901d022007,0x70ea01c221f0,0xb86c8cc0424c,0xb01002002807,0x700e01c0380b,0x80e81cc03805,0x700e06804008,0x700002c0000b,0x700a01c03807,0x730ea1d43a007,0x750ea1d03a874,0x801002004073,0xb01602c04008,0x700e00005800,0x700e01c03807,7]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6 : List (List Nat) := ((n26_d6_0 ++ (n26_d6_1 ++ n26_d6_2)) ++ ((n26_d6_3 ++ n26_d6_4) ++ (n26_d6_5 ++ n26_d6_6)))
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := (LevelN_append (LevelN_append n26_l6_0 (LevelN_append n26_l6_1 n26_l6_2)) (LevelN_append (LevelN_append n26_l6_3 n26_l6_4) (LevelN_append n26_l6_5 n26_l6_6)))
def n26_x6 := toC16 n26_d6
theorem n26_len6 : 1281 = n26_d6.length := by decide +kernel
def n26_d7_0 : List (List Nat) := [[w0,w28,w214,w265,w297,w360,w406],[w0,w79,w214,w265,w297,w360,w406],[w0,w214,w265,w285,w297,w360,w406],[w0,w214,w265,w297,w360,w401,w406],[w1,w16,w214,w265,w297,w360,w406],[w1,w28,w214,w265,w297,w360,w406],[w1,w53,w214,w265,w297,w360,w406],[w1,w66,w214,w297,w360,w406],[w1,w79,w214,w265,w297,w360,w406],[w1,w182,w214,w265,w297,w360,w406],[w1,w195,w214,w265,w297,w360,w406],[w1,w214,w265,w285,w297,w360,w406],[w1,w214,w265,w297,w360,w401,w406],[w2,w82,w214,w265,w297,w360],[w2,w195,w214,w265,w297,w360,w406],[w3,w16,w214,w265,w297,w360,w406],[w3,w28,w214,w265,w297,w360,w406],[w3,w35,w214,w265,w297,w360],[w3,w53,w214,w265,w297,w360,w406],[w3,w182,w214,w265,w297,w360,w406],[w3,w214,w265,w297,w360,w401,w406],[w4,w214,w265,w297,w360,w401,w406],[w5,w214,w265,w297,w360,w406],[0xc000c000c000c,w214,w265,w297,w360,w406],[0xf0000000f0000,w214,w265,w297,w360,w406],[0x88008800880088,w214,w265,w297,w360,w406],[w13,w214,w265,w297,w360,w406],[w15,w214,w265,w297,w360,w406],[w16,w24,w214,w265,w297,w406],[w16,w53,w265,w297,w360,w406],[w16,w66,w214,w265,w297,w360,w406],[w16,w82,w214,w265,w297,w360,w406],[w16,w105,w214,w265,w297,w360,w406],[w16,w107,w214,w265,w297,w360,w406],[w16,w167,w265,w297,w360,w406],[w16,w195,w265,w297,w360,w406],[w16,w208,w265,w297,w360,w406],[w16,w214,w243,w265,w297,w360,w406],[w16,w214,w243,w265,w297,w406],[w16,w214,w254,w265,w297,w360,w406],[w16,w214,w264,w265,w297,w360,w406],[w16,w214,w265,0xcceecceecceeccee,w297,w360,w406],[w16,w214,w265,w297,w355,w360,w406],[w16,w214,w265,w297,w356,w360,w406],[w16,w214,w265,w297,w360,w374,w406],[w16,w214,w265,w297,w360,w406,0xffff00aaffff00aa],[w16,w214,w265,w297,w360,w406,w408],[w16,w214,w265,w297,w360,w406,w410],[w18,w214,w265,w297,w356,w360,w406],[w18,w214,w265,w297,w360,w406],[w20,w214,w265,w297,w360,w406],[0xcc000000cc0000,w214,w265,w297,w360,w406],[w24,w28,w214,w265,w297,w406],[w24,w35,w214,w265,w297,w406],[w24,w53,w214,w265,w297,w360,w406],[w24,w66,w214,w265,w297,w360,w406],[w24,w82,w214,w265,w297,w360,w406],[w24,w105,w214,w297,w360,w406],[w24,w167,w214,w265,w297,w360,w406],[w24,w195,w214,w265,w297,w406],[w24,w208,w214,w265,w297,w360,w406],[w24,w214,w243,w265,w297,w360,w406],[w24,w214,w243,w297,w360,w406],[w24,w214,w265,w285,w297,w406],[w24,w214,w265,w297,w356,w360,w406],[w24,w214,w265,w297,w356,w406],[w24,w214,w265,w297,w360,w371],[w24,w214,w265,w297,w360,w371,w406],[w24,w214,w265,w297,w360,w406],[w24,w214,w265,w297,w360,w407],[w25,w214,w265,w297,w356,w360,w406],[w25,w214,w265,w297,w360,w406],[w26,w214,w265,w297,w360,w406],[w28,w66,w214,w265,w297,w360,w406],[w28,w79,w214,w265,w297,w406],[w28,w79,w214,w265,w360,w406],[w28,w82,w214,w265,w297,w360,w406],[w28,w82,w214,w265,w360,w406],[w28,w94,w214,w265,w297,w360,w406],[w28,w105,w214,w265,w297,w360,w406],[w28,w107,w214,w265,w297,w360,w406],[w28,w167,w214,w265,w297,w360,w406],[w28,w208,w214,w265,w297,w360,w406],[w28,w214,w243,w265,w297,w360,w406],[w28,w214,w243,w265,w297,w406],[w28,w214,w250,w265,w297,w360,w406],[w28,w214,w264,w265,w297,w360,w406],[w28,w214,w265,0xccfcccfcccfcccfc,w297,w360,w406],[w28,w214,w265,w285,w360,w406],[w28,w214,w265,w294,w360,w406],[w28,w214,w265,w297,w355,w360,w406],[w28,w214,w265,w297,w356,w360,w406],[w28,w214,w265,w297,w360,w366,w406],[w28,w214,w265,w297,w360,w406],[w28,w214,w265,w297,w360,w406,0xffff00f0ffff00f0],[w28,w214,w265,w297,w360,w406,w408],[w28,w214,w265,w297,w360,w406,w410],[w28,w214,w265,w297,w401,w406],[w31,w214,w265,w297,w356,w360,w406],[w31,w214,w265,w297,w360,w406],[w34,w214,w265,w297,w360,w406],[w34,w214,w265,w297,w406],[w35,w53,w214,w265,w297,w360,w406],[w35,w66,w214,w265,w297,w360,w406],[w35,w82,w214,w265,w297,w360,w406],[w35,w167,w214,w265,w297,w360,w406],[w35,w208,w214,w265,w297,w360,w406],[w35,w214,w243,w265,w297,w360,w406],[w35,w214,w243,w265,w297,w406],[w35,w214,w244,w265,w297,w360,w406],[w35,w214,w265,w297,w356,w360],[w35,w214,w265,w297,w356,w360,w406],[w35,w214,w265,w297,w360,w406],[w36,w214,w265,w297,w360,w406],[w36,w214,w265,w297,w406],[0xff00f000ff00f0,w214,w265,w297,w360,w406],[w42,w214,w265,w297,w360,w406],[w51,w214,w265,w297,w360,w406],[w52,w214,w265,w297,w360,w406],[w53,w82,w214,w265,w360,w406],[w53,w105,w214,w265,w297,w360,w406],[w53,w107,w214,w265,w297,w360,w406],[w53,w182,w265,w297,w360,w406],[w53,w214,w243,w265,w297,w360,w406],[w53,w214,w264,w265,w297,w360,w406],[w53,w214,w265,w294,w360,w406],[w53,w214,w265,w297,w356,w360,w406],[w53,w214,w265,w297,w360,w392,w406],[w53,w214,w265,w297,w360,w406,w408],[w53,w214,w265,w297,w360,w406,w411],[w54,w214,w265,w297,w360,w406],[w60,w214,w265,w297,w360,w406],[w60,w265,w285,w297,w360,w406],[w60,w265,w297,w360,w406],[w62,w214,w265,w297,w360,w406],[w65,w214,w265,w297,w360,w406],[w66,w82,w214,w265,w360,w406],[w66,w101,w214,w297,w360,w406],[w66,w167,w214,w265,w297,w360,w406],[w66,w182,w214,w265,w297,w360,w406],[w66,w190,w214,w265,w297,w360,w406],[w66,w195,w214,w265,w297,w360,w406],[w66,w208,w214,w265,w297,w360,w406],[w66,w214,w233,w265,w297,w360,w406],[w66,w214,w233,w297,w360,w406],[w66,w214,w243,w265,w297,w360,w406],[w66,w214,w265,w285,w297,w360,w406],[w66,w214,w265,w294,w297,w360,w406],[w66,w214,w265,w294,w360,w406],[w66,w214,w265,w297,w312,w360,w406],[w66,w214,w265,w297,w316,w360,w406],[w66,w214,w265,w297,w356,w360,w406],[w66,w214,w265,w297,w360,w365,w406],[w66,w214,w265,w297,w360,w406],[w66,w214,w297,w360,w406,w408],[w67,w214,w265,w294,w297,w360,w406],[w67,w214,w265,w297,w360,w406],[w67,w214,w294,w297,w360,w406],[w67,w214,w297,w360,w406],[w72,w214,w265,w285,w297,w360,w406],[w72,w214,w265,w297,w360,w406],[w77,w214,w265,w297,w360,w406],[w79,w94,w214,w265,w297,w360,w406],[w79,w107,w214,w265,w297,w360,w406],[w79,w167,w214,w265,w297,w360,w406],[w79,w208,w214,w265,w297,w360,w406],[w79,w214,w264,w265,w297,w360,w406],[w79,w214,w265,w285,w297,w406],[w79,w214,w265,w297,w360,w406],[w79,w214,w265,w297,w360,w406,w408],[w79,w214,w265,w360,w401,w406],[w80,w214,w265,w297,w360,w406],[0xf0c0f0c0f0c0f0c,w214,w265,w297,w360,w406],[w82,w167,w214,w265,w297,w360,w406],[w82,w182,w214,w265,w297,w360,w406],[w82,w182,w214,w265,w360,w406],[w82,w184,w214,w265,w297,w360,w406],[w82,w195,w214,w265,w297,w360,w406],[w82,w208,w214,w265,w297,w360,w406],[w82,w214,w233,w265,w297,w360,w406],[w82,w214,w233,w265,w360,w406],[w82,w214,w234,w265,w297,w360,w406],[w82,w214,w243,w265,w297,w360,w406],[w82,w214,w265,w285,w297,w360,w406],[w82,w214,w265,w290,w297,w360,w406],[w82,w214,w265,w294,w297,w360],[w82,w214,w265,w294,w297,w360,w406],[w82,w214,w265,w297,w356,w360,w406],[w82,w214,w265,w297,w360,w368,w406],[w82,w214,w265,w297,w360,w406],[w82,w214,w265,w360,w401,w406],[w84,w214,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_0 : LevelN true n26_T 7 n26_d7_0 :=
  levelStep_fast (nl := 1281) (nx := n26_x6) (hintWords 2048 5 [0xb0200380080e,0xb01c02c071b6,0x1001604000801,0x100100540802a,0x8016024d8809,0x700200403808,0x3803006,0x1500600c0580e,0xb00402c0580b,0xb00600c0180b,0x600c04048810,0xb0160080a80b,0xe02002c0100b,0x500a09807007,0x704c0380280e,0x6304c18813007,0x901202012826,0x500209803808,0xb00e01c13001,0xe0000000700b,0x204a00c01825,0x304c02c05802,0xb01609813003,0x201600805826,0x110a404405811,0x1101c01c0700d,0xe01603a9600b,0x901001c0380b,0x100201c04009,0x1c02c05807,0xe0160380000b,0xb01602c08800,0xd0060340180b,0x2601602c0580d,0xb02200c0180b,0x204602c05802,0x802808c16823,0x2301202404823,0x100401c02808,0x56200e08c00801,0x10040380100e,0x2301c00407001,0xe00c01ac3002,0x1c00007002,0x600c08c00002,0x300400c0a002,0x2600402c0100b,0xb01608c11802,0x300400c01823,0x12d1c60600700e,0xe03000c0c003,0x600700e,0x1801c0380c000,0x503044002818,0x2f00e00400807,0x40300584b02f,0x9217e24c0c004,0x303005c328be,0x650300600c003,0x650ca1944b094,0x1812a0600c018,0x1805e0bc0c018,0x16502000c00803,0x10006040019b7,0x600c04000801,0x1001005408196,0x8020024d9009,0x700200403808,0x650ca24c08010,0x40080540a8b7,0x9b1760544d004,0x302008c4e011,0x1512e05408003,0x1005404008015,0x101322604e09b,0x2101c03801810,0x301600c0580b,0x1c03807021,0x804208407000,0x2101202404821,0x500a08405808,0x3413c07c0f9ff,0x6504201002021,0xc01243084e831,0x9e04200c01821,0x940ca19432865,0x1f03e0841f021,0x300608410821,0x3006a0518003,0x300600c01803,0x300600c01803,0x301000c01803,0x400800c01803,0xa307c1d81f004,0xa807c01002004,0x300600c5303e,0x314e00c01803,0xa40ec0f81f0a2,0x30061d84a876,0x9707c29401803,0x300600c0183e,0x300600c01803,0x2600601c01803,0x300a00c02805,0xb04c01c03826,0x804a0995180b,0x100e02004809,0x9d04c09803801,0x404a2d832865,0xab0462b012804,0x2600600c13011,0x6304c0981f03e,0x991302b055826,0x42806803807003,0x340060d001c45,0x680380700e,0xe01c0d000000,0x90680201a034,0x80100d01a43c,0x3587201402834,0x340680844f035,0x3415e01002004,0xc31680d8328b0,0x30060d059893,0x650ca0d01a034,0x340ca2d43289e,0x350682881a034,0x30680d01a035,0x200c0580700e,0xe02c00c03003,0xe0000000700e,0x168b80140b016,0x700200403805,0x160302582a855,0xc116805802004,0x1603c1945889d,0x6516a05801803,0x160ca25832865,0x5502c0580b0a4,0xb0160440b055,0x700603408ca5,0x3a5b49408803,0x700e04401811,0x701002404808,0x1102201c00801,0x9f0ca310328b4,0x401a194508a0,0xaa1520340200d,0xd01a29406804,0x9b02214808811,0x1102209855810,0x1115a00c01803,0xab1362f45e0ae,0x2394c01803023,0x901208c04014,0x700a02011809,0x2300601c00801,0x300200411803,0x585b0808c01801,0xba1722e011823,0x6516419449065,0x140080501f03e,0x2305a08c11804,0x261582705e8bc,0x9c02008c118ac,0x304600c01823,0x3006c3004803,0x300600c01803,0x301000c01803,0x901200c01803,0x300600c04809,0x500600c01803,0x300601402805,0x801002001803,0x500a01402808,0x300600c01803,0x801000c01803,0xe01c00c04008,0x500600803005,0xe01c03802803,0x5500a03800000,0x700a0140b005,0x1600a01c00801,0x300605802805,0x800a01404016,0x30060580280b,0x500a01402816,0x500a05805805,0x100e05802805,0x1c07020,0x701c03803800,0x700e0600382f,0x500e01c8c005,0x100200403805,0x300600403801,0x500201400818,0x300600400801,0x500a0600c018,0x700201c00801,0x1800201c0c018,0x100e01c00818,0x1bd00201c00801,0x701601803807,0x2a00e65401007,0x500e01c0a807,0x801001c039b3,0x100200400807,0x300200800802,0x100e0040a803,0x1000600c00801,0x1000201c03801,0x100e00400815,0x100201c08005,0x1d200200c01801,0x300600c01803,0x300600c01803,0x300600c01803,0x100200c01803,0x300600400801,0x100600c01803,0x300600400801,0x300600c01803,0x100a01402805,0x300600400801,0x300600c01803,0x100200400803,0xb04203807003,0x2100602c0180b,0x420380700e,0xe01c08400000,0x804207c0f821,0x2101202404821,0x504008405808,0x304201402805,0x706200810803,0x1d0023180081d,0x300608403807,0x500400802821,0x2104208402805,0x2100a01410821,0x506803807003,0x500601401c46,0x680380700e,0xe01c0d000000,0x80680d41a834,0x500b0f402834,0x500a0d004008,0x300a08402805,0x700a0141a003,0x300a01c00801,0x20680d01a003,0x500a01402805,0x50680d01a034,0x500a0141a034,0x700401803807,0x2d00f29001007,0x500e01c0a007,0x501001c03809,0x58300201c00807,0x200201c00801,0x200200462801,0x100605014801,0x100e05011803,0x500201c00801,0x100e00400823,0x300608c00801,0x200c01801001,0x802808c16823,0x500e02402809,0x100200402808,0x1b0200411801,0x119000401001,0x1418e00401001,0x1404600c00803,0x500200400805,0x900a01402801,0x100200400809,0x100600c00823,0xe01c03800801,0x401c03807479,0xea280380200e,0x101c0380280e,0xe0060380700e,0xe01d62c0700e,0xe01c0380700e,0xe01c0380700e,0x501c0380700e,0x100201402805,0x9219632800801,0x1002004008c9,0x500a01402805,0x100200400809,0x200407001,0x100200000800,0x5100020063e00e,0x100201400801,0x100200400801,0x100600401803,0x6005626c5001,0x500a01403002,0x100200400805,0x500c00803002,0x100201402805,0x1405a05000801,0x10020140082d,0x500a01400801,0x100202402805,0x101c00400801,0x200000001,0x18f603800801,0x400201000801,0x500200688801,0x100200400801,0x600401801581,0x100a01402805,0x600400400801,0x500a01403002,0x100200400805,0x102808c11814,0x500a00400801,0x100200402805,0xe01c03807001,0xe01c0380c80e,0x801c03807005,0xe01c0040700e,0xe00600c0700e,0x577af00380700e,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x500a2080700e,0x100200402805,0x2f0300bc0c001,0x500200400801,0x100201402805,0xe01c03800801,0xe0080380700e,0xe01d40007004,0xe00203807008,0xe01c00c0700e,0xe01c03abb00e,0xe01c02c0700e,0xe01c03807008,0x101c0380700e,0xe01c0380700e,0x80100200400b,0x10020046f001,0xdd1263806f801,0x800200400801,0xdc01002004008,0xe00200400801,0xe01c0380700e,0x4ff01c01007004,0xe00a0380700e,0xe01c0200700e,0xe04003807001,0x201c0380700e,0xe01c0380700e,0xe01c0380700e,0x500a0140700e,0x100238800805,0x1803006000801,0x100200400818,0x100a01402805,0x100200400801,0x400200002000,0x8200200400001,0x100800400801,0x100200400804,0x100a00400801,0x15300200400801,0x100000400801,0x100200400800,0x100200400819,0x100200400801,0x8200c39041001,0x500a01441006,0xe510401402805,0x510401841006,0x2f03001402805,0x500a01417818,0xe01c03807005,0xe01c0380721c,0xe01c0380700e,0xe01c0380700e,0x400e,0xe01c0380700e,0x11901c0380700e,0xe01c00000000,0xe01c0380700e,0xe01c03807007,0x500a0148d00e,0x500a3a402805,0x941d63a802805,0x500a014028e8,0x500a01402805,0x500a014028e7,0x23100a0380280e,0x501c01407283,0x503401404809,0x501098802004,0x800a01404805,0x300a0680d264,0xe01c0c136003,0xe0000000d000,0x700a0bc25805,0x181d801c00801,0x1a0343b888818,0x1a03406802805,0x505e0140d0ef,0x951e201478005,0xe00a03876805,0x501cc3958805,0x50120240280e,0x2f500600c0284f,0x500a37004005,0x500a02004805,0x305fa00c01805,0x600000700e,0x2f05e3b007000,0x100e0140c10a,0xf200a01403801,0x50780140284f,0x5014014028e7,0xf41da014278f3,0x1800a01402805,0x1900e00402805,0x400800403801,0x50020140082f,0x300600400801,0x1c07018,0x101c03803800,0x500e01403801,0x1800e06400807,0x505e0bc0c007,0x100e00400805,0x100201c0c018,0xfc00801007001,0xe05e039ad02f,0x551f00100202f,0xdd05e0100202f,0x170c8d2064b49,0x300600c0c018,0x2f01cd400c0fa,0xe05e00000000,0x11200a0bc1780e,0x105e01c0282f,0x10e00e0bc00801,0x6405e0bc0c02f,0x640c81907c0e8,0x2f05e0bc0c018,0x181f20601782f,0x40080380700e,0xe01c0380200e,0x401c0100700e,0xe01c0380700e,0x104c0700e,0xe01c03807000,0x20a00e,0xe01c46c0700e,0xe01c0380700e,0xe00e0380700e,0x10101c0380700e,0x1020443b817822,0x2f1c808811103,0x2205e06017818,0x1804408811022,0x1804441079022,0x22,0xe01c0380700e,0x501c0380700e,0xe01c00000000,0xe01c0380700e,0xe01c0080700e,0x1c03807005,0xe01c03800000,0x500a0080700e,0x100e00402805,0x10620a00400801,0x10020047c096,0x500a01402801,0xe00200400801,0xe0060380700e,0xe01c0380700e,0xe93e0380700e,0x4a001c0380700e,0xe01c00000000,0xe01c0380180e,0xe01c0380700e,0x11c01c0387f80e,0xe01c0380700e,0xe01c0380700e,0x80007,0x1070363bc0c01b,0x181ca0700e108,0x1b0300600c018,0x1803606c0e01c,0x180384247981b,0x700201c0081c,0x1900801000858,0x100a00402801,0x4df00600c00801,0xe0000380380e,0x1920400003800,0x700201c02805,0x10700e00403801,0x500e00400819,0x700201c02807,0x10023f803818,0x700e00400801,0x100e01c00801,0x700e01c00807,0x2f0033282c10b,0x103201000804,0x4d400a004028de,0x10d00206071001,0x3201c03ce5,0x1300e00003813,0x1903204c0c903,0xe90260640c805,0x1303242009805,0x10020040c819,0x700a01c86007,0x2f00a3f403818,0x1805e060028f0,0xf400a0600282f,0x405e0380700e,0xe05e0380700e,0xe00a0380700e,0x1801c00407005,0xe01c03a7f00e,0x3200007000,0x1901c0380700e,0xe01c03807005,0xe01c06407001,0x1900a01402805,0x20000c801,0x1803043c00800,0x10020040c8fb,0x1801c05882801,0xe00600c0c00e,0x4f903043c07003,0xdf03001002018,0x170d145c65518,0xe03000c01818,0x1c00007018,0x6803006000018,0x680d01a0828ea,0x50300600c018,0x100e01476018,0x1805e0bc03801,0x2f03006017818,0xe01c0380700e,0xe05e0100200e,0xe00a0380c82f,0x301c00407005,0xe01c0380c00e,0xe01c0381780e,0x5e00007000,0xe01c03807005,0xe01c06007001,0x10020040082f,0x2f00a01402805,0x20000c801,0x1805e06000800,0x400a1340282f,0x500a02017804,0x501c01407008,0x400803802004,0x500b54417805,0x2f03000c01805,0x2f01c0140284d,0x4d0000380000e,0x509a01402800,0x2f00a01426818,0x505e01439005,0x2f05e0680c02f,0x100a00489807,0x1805e06003801,0x300201c0082f,0x100a0067e803,0x105201c00805,0x2000600c00801,0xe00a01401104,0x1c00007007,0x700200400007,0x2f00e00884801,0x11400201c038e6,0x700a014038f9,0x100200400807,0xe01c00403801,0xe9fc0380c00e,0x101c01407005,0xe01c00c0c00e,0xe01c0380c00e,0xe01c0140100e,0xe01c0040700e,0x20000380000e,0xe01c03807000,0x2f21e00486802,0x51f4458178d9,0x201402805,0xe00200400001,0x301c0380700e,0xe00a0380c00e,0xe01c00407005,0x1801c0380700e,0x1801c0800c00e,0xe01c03807005,0xe01c03807001,0x1c03807018,0x180000600000e,0x2f0300600c001,0x500a01417818,0xf503001402805,0x100000400801,0x5520c03807000,0xe005e0100202f,0x170cd4b865d34,0x300600c0c018,0x2f01d5cc0c116,0xe0080101780e,0x57405e45c02004,0x1061d61981782f,0x1803019833066,0xe0000381780e,0xf105e00017800,0x2f0300bc1782f,0x2f00a0bc1782f,0x2f1ec01417805,0x2f00e0608a0f7,0x2f00201c00915,0x1600a0bc0c001,0x803000c01805,0x500a02002805,0xe03000c01805,0x300601407005,0x1800a0380180e,0x500a0600c575,0x1800a02c02805,0x1c06007018,0x180000600000e,0x2f0300bc0c005,0x503001402805,0x100e00403818,0xd600e01c02805,0x53500b3e801803,0xe008028cc,0x100600400803,0x2024c08001803,0xe00e03891020,0x700e01c03802,0x1800e08093807,0x12b23c01c03920,0x72424b003925,0x700401c03807,0xe01c01c03818,0x401c0380700e,0xe9f60380200e,0xe01c0240700e,0xe01c0380400e,0x301c00007000,0xe0000380700e,0xe01c08007000,0xe0400380700e,0xe01c0381000e,0xe01c0380700e,0xe01c03807007,0x1230304a01000e,0x20304a403818,0x180300600391f,0x700400803818,0x72480600c12a,0xe00200803818,0x100000400001,0x19e60040080e,0x100200404001,0x300200400801,0x100200c00803,0xb00c02eb8571,0x801002004006,0xb00200400801,0x801001805806,0x100200404008,0x2a02a0a80a801,0x800200400801,0x12e01002004008,0x100200400801,0x20000080e,0x300200c07001,0x100a00400801,0x300602000801,0x56d00600401803,0x500600c01803,0x100201402805,0x300600c00801,0x300600c01803,0x300600c01803,0x100200c01803,0x300600c00801,0x300600c01803,0x400201000801,0x100800400801,0x100200400801,0x5002004009a0,0x100200400801,0x100200400801,0x100200400801,0x400200400802,0x100200402001,0x100200402801,0x600454800801,0x500a01403002,0x600401801005,0x1500a01402805,0x500a0a80a82a,0x326a01402805,0x300800c02003,0x100201001803,0x300200c00801,0x300200400801,0x300600c01803,0x100200400803,0x300600800801,0x300800c02003,0x100200400801,0x300200c02801,0x500600c01803,0x300601402805,0x300600c01803,0x300600c01803,0x100600c01803,0xb0160140700e,0xe00a00402801,0xe0000000700e,0x500a0200c805,0xb01001402809,0x2100a01402805,0x20240601402a04,0x40084d802805,0x500e01403148,0x709000400801,0x14d00600c9b94c,0x8200a01403005,0x500a01402805,0x500a0140f805,0x100a4e49c005,0x29146401400805,0x900e00404001,0x25803406802807,0x500a02002005,0x26301001402809,0x300600c02004,0x26b00601401803,0x528a01803136,0x500e01002004,0x727a00400801,0x300600c0194b,0x40080140293c,0x400801002804,0x300a01401804,0x500200c01803,0x1620ac802801,0x901201400805,0x55c401405005,0x525c02002803,0x301002402805,0x300600c01803,0x1375f800c02803,0x400651003006,0x700600c01804,0x13f00200400805,0x5006014a5007,0x30060149f138,0x500600c01805,0x526a01402805,0x300600c01803,0x16b601000804,0x100200400801,0x400801000801,0x300600c01803,0x400801002001,0x400801002004,0x400201002004,0x500a01002004,0x100200402805,0x300600c01801,0x300200400801,0x300600c01803,0xe01c00401803,0x200000082,0xe01c03803800,0x200000000082,0xb0080080700e,0x400802c01401,0x300600c01803,0x400903401802,0x13629c01402006,0x100200803805,0x328401ca0801,0x400800c01803,0x8204408803004,0x31c808841022,0x400801001003,0x300450c01804,0x110600803003,0x600000400006,0x500201c03807,0x202c00402801,0x100200801001,0x700801803801,0x600a01c03004,0x14600e01402807,0x8200401803806,0x500a01841006,0x8200a01441006,0x5500a01841006,0x160aa0580293c,0x13e00a05802855,0x47d00403807001,0x200200800caf,0xe01c0700700e,0xe0000000e000,0x291e02c01802,0x300600c0180b,0x300400c01803,0x400600c01c9c,0x13729e01401804,0x128c01c23805,0x600e00400802,0x1b03600c01803,0xe50382080e082,0x200c00c01803,0x228e00c01803,0x103200401803,0x500201400802,0x300601002004,0x300200c01803,0x700401803cde,0x700c01002002,0x500e01403801,0x300601002004,0x500801401803,0x400801002004,0x300800c02004,0x300600403804,0x400200400801,0x100200002004,0x400801000801,0x100600401801,0x700e01c03801,0x100a01402805,0x100200400807,0x700c00c01802,0x400801c03807,0x700600c03804,0x100200403801,0x500600c02801,0x100600c03801,0x500201400801,0x500a01c03807,0x100a01400805,0x500a00402805,0x228601402801,0x500a01c01052,0x13b00a4e802805,0x500a01402807,0x700403401147,0x400e01402005,0xd00a01402805,0x100214806852,0x700a01403801,0x500a014a0005,0x200200800805,0x100a00401801,0x300600c01805,0x300600c01803,0x7aae00c00803,0x100e01c01006,0x300800c03801,0x300e00401804,0x700600c01803,0x100e01c02805,0x100600c03801,0x100600c01803,0x100400400803,0x100601c01802,0x300601400805,0x300600c01803,0x15000600c01803,0x500600c01803,0x14600e0149c802,0x300e47c8f002,0x300600c01803,0x400600c01803,0x300601001803,0x700600c01803,0x700a014a8805,0x300600c01803,0x100200401801,0x200200400802,0x100337800801,0x100200402801,0x300600c01805,0x300400c01803,0x500a01403003,0x100200800805,0x200c00800801,0x300a00c02806,0x300600c00801,0x13400652400803,0x100201400803,0x500a01400801,0x300254000805,0x100400401803,0x500200c00802,0x300600c02801,0x100600401803,0x300600c01803,0x600400401003,0x300600803002,0x300600c00806,0x300800c02003,0x100a00c01803,0x500a01402805,0x300601401803,0x300800c02003,0x32a000c00804,0x100200c00803,0x203800803,0x401c00400001,0x100200402001,0x800200400805,0x300601002004,0x300600c01803,0x56d00600401803,0x500801002004,0x8200201402805,0x300200400801,0x400800c01803,0x400201002004,0x400801002004,0x500201002004,0x300200400801,0x300600c01803,0x100600c01803,0x100200800801,0x300200c01001,0x100a00400801,0x300601400801,0x56d00600401803,0x500600c01803,0x200201402805,0x300200400801,0x300600c01803,0x300600c01803,0x300600c01801,0x300600c01803,0x100200402801,0x300600c01801,0x300600c01803,0x21ac00c01803,0x500601e34002,0x300601467d36,0x300600c01804,0x300600c01803,0x16000600c01803,0x700656aab803,0x15700601c90041,0x300601c03803,0x700e00c01803,0x300600c01803,0x1552c401cac803,0x300e00c01807,0xd500e00c01803,0x820002080e,0x300e00c0715d,0xce01257c04130,0x3006020af009,0x300800c02003,0x300600c01803,0x16100601001804,0x32b600eb6803,0x412b800c01803,0xe608201c20956,0x300600c01807,0x15800600c01803,0x300601c01803,0x300600c01803,0x300600c01803,0x300e550b1807,0x300600c01803,0x101c00401803,0xe00200000800,0x400200400801,0x100201000804,0x80020067b4f5,0x100200400801,0x601601805d69,0x101002004008,0x601600400801,0x80100200300b,0x100259000808,0x1002005400801,0x100200400815,0x101002004008,0x901000400801,0xb03406804297,0x84c201002008,0x301001404008,0x900c02535003,0x80120200400b,0x500202403809,0x1001201c00801,0x8012020d5009,0x972ce014b3008,0x800a02004008,0x31100a02004009,0x101000404001,0x700e02000808,0x800202000807,0x700a01c02807,0x500a01c02809,0x500e00400801,0xb01602c02807,0x80100200400b,0x801602c0580b,0x16c2d402004008,0x8010020b4098,0x31200e00400808,0x100200400801,0x100200400801,0x100200400801,0x700e01c03807,0x700201c03807,0x700e01c03801,0x200c00802807,0x100200400806,0x100c00803002,0x16d2d600400801,0x1002004b4899,0x863a02404001,0x301002c0400a,0x801002179803,0x2fb00600c04005,0x901602403009,0x80126680482a,0x800e00400807,0x801202404008,0x17301002404808,0x900a02004005,0x801002002808,0x17d2dc02004009,0x8016370042b4,0x1525c0217080b,0x900abd0bb008,0x800604004009,0x9016024bc803,0x17201205404970,0x17700a01403809,0x16f01002004007,0x505802c0a80b,0x100165c405805,0x500a5d4ba00b,0x100200540a935,0x5020014bc015,0x2a01601002001,0xb00202c00b2d,0x3802004,0x400802c0580e,0xb6400a805804,0x30160080580b,0x60160a80a803,0x801202404006,0x100200401007,0x100546a00382a,0x600c0a80a810,0xb0160081500b,0x102a02c0100b,0x10b0005ae007,0x2a00801000802,0x100200403801,0x700e05401803,0x200e01c05806,0x500e00400991,0x1a000201c04007,0x702a01c08007,0x100200400801,0x102a01400807,0x35f05461002004,0x405400415001,0x3400c81906e804,0x17f0540100202a,0x1502a0b4c1052,0x1530200c01803,0x18f00c0181534f,0x901202008010,0x10020a803808,0x2a34201c15001,0x100540a815015,0x1683045fc0802a,0x153000540a969,0x3ec01603807001,0xb00202c00c1d,0xe01c0880700e,0xe00000011000,0x40080100580b,0xb016ff5fe00b,0x300602c0100b,0x600c02c1540c,0x9368024c7008,0x100e0200400b,0x1002062c03801,0x605402c0318a,0x18c04408811022,0xb016008c680b,0x12de02c0100b,0x4b08fc02c0700e,0xe01600405801,0x1c0380580e,0xb01c0000000b,0xb01721801803,0x301602c0100b,0x49a93602c01803,0x2a05462c05810,0x801202404187,0x100200401007,0x600c62403988,0xb01602c0598c,0x602002c0301c,0xb01602c01193,0x190025c405802,0x51d00e00401001,0x199201002001,0x300200400807,0x200c01e6e803,0x700200403807,0x700a01c00801,0x1000e00403808,0x1002004c3007,0x100e01c00801,0x500201c00807,0x100e00403974,0x20020086f001,0x199869cce463,0x19b0080040202a,0x16400201c03807,0x79c667c00815,0x231a01cbf002,0x120040140102a,0x202a008c9805,0x19e00e00400801,0x700a02403809,0x2a00a61403815,0x1505405402966,0x502a6740282a,0x1016004ba973,0x10080a80080b,0x10020a800801,0x100202000801,0xb9e40040a801,0xb01601805806,0x801001c00801,0x1340004cd808,0x1a200200400801,0x801060c08010,0x10020040099b,0x80020044d1a3,0x681be5d804001,0x102a00632068,0x300200c01815,0x159d8054d1003,0xd34a05402004,0x30060540a1a6,0x602a018c5815,0x901202008010,0x700200403808,0x2a02a0541502a,0x1a634a0a808010,0x102a054b596a,0x100202c0080b,0x2a00801000801,0x80033cc15001,0x300600400801,0x2a01602c05815,0xb00c02c03190,0x80100040080b,0x10020040082a,0x80100200a82a,0x134000415007,0x1500200400801,0x10020a808010,0x102a02000808,0x100200400801,0x700200400801,0x100200400800,0x601600400801,0x700e01c0300b,0x100201c03807,0xb00c02c00801,0x700e01c03806,0x100200403801,0x17f1366a4d2801,0x700e00403801,0x12f801c03807,0x801000400801,0x801602004008,0x4f001002004008,0x300602004008,0x800e02001808,0x801002002808,0x801000c04003,0x801602c0580b,0x500a02004008,0xb01602c02805,0x80100200400b,0x533a01404008,0x1002a01402805,0x800e0200a810,0x701002004008,0x500a5e804008,0x809a02002805,0x2a0080100400b,0x55001202004008,0x300602002808,0x901602004815,0x900c02404992,0x80120200400b,0x2a00a0a804008,0x801002404015,0x901202002808,0x100a004d5807,0x1001205403801,0x200200800809,0x19e200c01801,0x1b0601c00807,0x55600600c00801,0x700e00803007,0x100e01caa02a,0x700e01cc01ac,0x700e01c04005,0x500201c00801,0x100200403978,0x100201c00801,0x1500202c0080b,0x101000679001,0x100604000801,0x100204000801,0x601601805801,0x1a200267c0580b,0x18135c0a89882a,0x700202000801,0x801002003808,0x8010020bd179,0x1002004bc808,0x100200400801,0x100000407001,0x100203800800,0x100800402001,0x100e00400cf3,0x100200400801,0x56900200c00803,0x800c02c0300b,0x100202004008,0xb00c02c00801,0x801002004006,0x1002004d0001,0x2a0200400a801,0x100200400801,0x801002000808,0x10025e804008,0x101600400801,0x1500600c0080b,0x100200404001,0x300600400801,0xbad204000810,0x63280400580b,0x1501602c0300b,0x1002a05408001,0x800200415010,0x801002004001,0x801002004010,0x12f404004007,0x100200400801,0x660cc38000801,0x40080a815465,0x1a99e80a8d1804,0x1002008cd8011,0x1035c00c01803,0x1000204000d6a,0x400800402004,0x1032f5ac081af,0x1000c04003198,0x2a05459c1500b,0x2a0200400802a,0x16d2d86c0d4810,0x802002008010,0x17b02002404009,0x1ad02001c081ac,0x102000403801,0x801602008010,0x1500600c0400b,0x800a02004008,0x901004001803,0x933202405d6c,0x1501602403009,0x2a0120240a805,0x800a02004008,0x901002404008,0x100e0040397a,0x100200404008,0x100200400801,0x100202000801,0x100200400001,0x601601805801,0x101002004008,0x100200400801,0x800c02c0300b,0x1a400202004008,0x1a600200400801,0x80026084e1b0,0x801002004001,0x100200404808,0x46200a00802801,0x79da00c01805,0x301201c02807,0x300200c00801,0x12101601eab003,0x72aa05403807,0x73746f002807,0x700e01403807,0x1b800a01c03807,0x700a01c03807,0xe01001c03805,0x800002000008,0x40100200400e,0x79dc02002008,0x800601c03807,0x300e00404001,0x800602000808,0xb0175a404003,0x80100200580b,0x700a01403808,0x801602c0580b,0x1bb00e02004008,0x1500e01402805,0x700e05408010,0x800e01c04008,0x1b901002004008,0x100a01c02807,0x20000080e,0x400801007001,0x400801002004,0x100a00400801,0x400801c00801,0x300600c01804,0x400600c01803,0x500a01002004,0x100400402805,0x200200400801,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x100200402801,0x300601400801,0x300600c01803,0x300600c01803,0x400400401001,0x500201002004,0x300600c02801,0x400801002003,0x300a02404805,0x400800c01803,0x400801002004,0x300600c01804,0xb00a03807001,0x50020140080b,0x380700e,0x1fb00a07c0280e,0x501001402808,0x500a08002805,0x639200c019bf,0x700200403805,0x539800c019c0,0x500a01402806,0x5382014029c2,0x500208402805,0x15328d002801,0x901201400805,0x34ac0680d005,0x500801002003,0x500a02130003,0x300a00c01808,0x5390018031bf,0x100e00c01803,0x300600c03801,0x300600c02803,0x300600c01803,0x300600c02803,0x2b300a00402801,0x700202000b1a,0x501401403809,0x300600c01adf,0x501201402808,0x3006be004005,0x600c70001805,0x300600c019c7,0x100a01c01803,0x1cb00e70c00801,0x338201401805,0x300600c01803,0x300601402805,0x300600c02803,0x3ee00403807001,0x200200800c1f,0xe01c0880700e,0xe00000011000,0xb00601002003,0x300602c01403,0x600600c01802,0x537e73402803,0x300e00400807,0x300600c01803,0x2204408803003,0x300600c01822,0x100600c01802,0x80700e,0xe00e00000001,0x80700e,0x301c03801000,0x49101600c01803,0x200600c05802,0x300600c01803,0x1c039c01401803,0x100200803805,0x638c01ce2801,0x1b03600c01803,0x300600c0e01c,0x300400c01806,0x103200401803,0x300600c01802,0x500200c02004,0x100600c02801,0x700401803803,0x100e00400807,0x500e01403803,0x300600c01803,0x100600c01803,0x100201c01801,0x300e00c00807,0x21c400401803,0x300718001001,0x300800c01803,0x52c800401804,0x700734c02801,0x738800803803,0x500600c01803,0x3006014e1002,0x300200c01803,0x300a01ce5007,0x300600c01803,0x300600c01803,0x300600c01803,0x100400401803,0x100800c01802,0x300600c00803,0x500201400803,0x200600401803,0x300201801006,0x300a01402805,0x300600c01803,0x300600c01803,0x300601401803,0x300600400803,0x100600c01801,0x300200400801,0x100200c01803,0x300600400801,0x300600c00003,0x500c00c01802,0x700e01402805,0x100200403807,0x300a00c02801,0x100601c01807,0x300200401807,0x100e01c03807,0x300600400801,0x200200800803,0x100600c01803,0x300601400805,0x700401803803,0x300c00c01802,0x300600c01803,0x700600c01803,0x300a01c02805,0x300600c02803,0x300600c01803,0x203800803,0x301c00400001,0x400601001803,0x100200401803,0x800200400805,0x100600c01803,0x300600c01803,0x100a01402805,0x300600400801,0x300600c01803,0x300600c01803,0x300600c01803,0x100200400803,0x300600c01803,0x300600c01801,0x203800803,0x401c00400001,0x400801002004,0x100200402004,0x800200400805,0x300601002004,0x300600c01803,0x400600401803,0x500a01002004,0x100400402805,0x200200400801,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x100200402801,0x300601400801,0x300200c01803,0x300600c019d0,0x200200c01803,0x400801001001,0x500201400804,0x300600c01803,0x4008010021d0,0x300a73c01005,0x400800c01803,0x400801002004,0x300600c01804,0x100000407001,0x300603800800,0x300800c02003,0x500200400803,0x300e00400801,0x300600c01803,0x300600c01803,0x500600c01803,0x100201402805,0x300600c00801,0x300600c01803,0x300600c01803,0x300600c01803,0x100200400801,0x300600c01805,0x300600c01803,0xe01c00c01803,0xe0960380700e,0xe01c0382680e,0x701c03807001,0xe0060380700e,0xe01d5140700e,0xe01c0380700e,0xe01c0680700e,0xe01c0380701a,0x90120380700e,0x13603e7740481a,0x1f04207c1081f,0x901202404809,0x9012024049de,0xe37e084109df,0xe01c0380700e,0x4c501c01007004,0xe01c0240700e,0x301c03807007,0xea880380700e,0xe01c0380700e,0xe00a0380700e,0xe01c0380380e,0x501c0380700e,0x700e01404809,0x9d3da7b003807,0x700e01c039eb,0x701201404805,0xe01c01c03807,0x401c0380700e,0xe9880380200e,0xe01c0380480e,0xe01d6300080e,0xea8401c0700e,0xe01c0380580e,0xe01c0380700e,0x4f01c0380480e,0xe01c0380700e,0x90120240700e,0x2126e084f7009,0x904208410821,0x901202404809,0x210427bc04809,0x3000024049c0,0x1400c04800,0x901213c04809,0x95d802404809,0x901202580009,0x900602404809,0xa01202404803,0x900002800009,0x901202404809,0x901202404809,0x210140f005809,0x3c09e0281e00a,0x210140f0050e7,0x21270084f800a,0x1f104208410821,0x401c70410821,0xe01607c05804,0x400807c0701f,0x400807c1a805,0x100e1382c01f,0x300608403801,0x7c07021,0x501c0380f800,0x801202404005,0x1f04207c0c81f,0x50b016002821,0x1f00a07c02805,0x401c08410805,0xe01607c05804,0x400807c0701f,0x400807c1a9f3,0x34e3d61383201f,0x3006085a50c9,0xe00000007021,0x90120200f81f,0x1fc00a0140f808,0x640c87cc1081f,0x1f03e3a032064,0x1f40420841081f,0x21,0xe01c0380700e,0xe0000000000b,0x501c0380700e,0xe01c0380700e,0xe01c0380700b,0xe01c00000000,0xe01c03807005,0x80100380700e,0x500a01404008,0x1f313c7dcfb005,0x801002004008,0x901002004008,0x500a01402805,0xb01c01c07005,0xe3a603805ccd,0x43ba01c0380b,0x703206661004,0x1200338400812,0x30067b803807,0x32000074d8,0x5000038f900e,0x50260140c819,0x500a3a402813,0x1f01002404808,0x1f5042084fc01f,0x1203e0140281f,0x1c23f47c0fc812,0xe0420381a1f6,0x301c00c0180b,0x210160840580e,0x310d008402004,0x21a3232a8d9ec,0x1c08401803,0x680d07d80000e,0x210423a834068,0x1f801002404808,0x1f03e08402805,0x2103e0841081f,0x901002004021,0xb016024059de,0x501202c0580b,0x901601402805,0xb0060240180b,0x80160f40583d,0x100f40000b,0x500a0140283d,0xb07a02c1e80b,0xb01602c05808,0x2100a014fc808,0x804208410821,0x901201404005,0x5042014fe809,0x300677c02805,0x701c008014c3,0xe0175500580e,0x700e02c070cc,0x1ef00e00400807,0x200b50c01803,0x2000003802802,0x1c48807000,0x15603e7e002805,0x1f43fc4e4fd01f,0x1fd01202004808,0x500a084109f1,0x500a08410805,0x1f0080100f835,0x100201c02806,0x501c01407007,0x400803802004,0x304202c0280b,0x500c01410803,0x1c01402805,0x500a07c0000e,0x50100140f805,0x504201402808,0x504201410805,0x400807c1a9f7,0x5663da1383301f,0x3006086a00cb,0x1f01c07c07021,0x400803802004,0x663ee02c0f80b,0xe1d619833066,0x1c0000701f,0x1f0ce07c0001f,0x1f03e07c0f821,0xb03e02010821,0x903e02404009,0x20103e800109fe,0x1cf03e0140f805,0x2100a0140f821,0x500c08401803,0x100200402807,0x304350403839,0xe00a03810803,0x301c00c01805,0x50160140580e,0x500a01402806,0x210000380000e,0x2100a07c02805,0x800a02c02808,0x2100a02402805,0x2100a01402805,0xe01c03807005,0x401c0100700e,0xe01c0380580e,0x301c00007000,0xe0020380700e,0xe01c01c0700e,0xe0000380000e,0xe01c0380700b,0xe01c0380700e,0xe00a03807008,0xe01c0380700e,0xb01002c0700e,0x500a8140400b,0x2104208410821,0x800a02002808,0x540c02c0400b,0xe01c03802821,0xe0080380700e,0xe01c02c07004,0xe0000380000e,0x1c03807008,0xe00e0380000e,0xe01c00c0700e,0xe01c0380580e,0xb01c0380700b,0xe0160380700e,0xe01c0200700e,0xe01c0380280e,0xb01c03807007,0x80160380700e,0x21300e0200580b,0x21400e4e802805,0x500e8404fa15,0x801602003808,0x500e0140380b,0x701602c0580b,0x80100000380b,0x700e01c04008,0xb01602c05807,0x743401c03807,0x801001c03a0d,0x700e01c04008,0x21942e01c02807,0x800e01d088a0,0x700e01c03807,0x700e01d0f007,0x700e02003a0f,0x801001c03807,0x700e01c04008,0xb01c02c07007,0xe0100380580e,0xb01c01c07005,0x20c4360200580e,0x500a85803808,0xa143a8600393b,0x701001403a12,0x741c0210f808,0xe00e01403805,0x700001c00007,0x700a01c0380e,0x700e01c04807,0x700601c03807,0x634454fc03803,0x901201435863,0x700e01c03805,0x50d609412a23,0x700e01404809,0x250c609403807,0x700e01c03863,0x501201403809,0x700e01c03809,0x900002407009,0x900603804800,0x900600c01803,0x101200404807,0x301200c03809,0x900600c01803,0x5a45a02404809,0x300600c2d0ec,0x300600c01803,0x300600c01803,0x300600c01803,0x301202404809,0x300600c01803,0x400600c01803,0x300600c02003,0x901202404804,0x301200d6d809,0x9012c0404809,0x300600c01809,0x901200c01803,0x300602404809,0x300800c02003,0x901202404809,0x300600c04803,0xed0a88d401803,0x300600c01854,0x300600c01803,0x300600c01803,0x400600c01803,0x9012d9c02009,0x400801004809,0x300a01402805,0x400800c01803,0x800801002004,0x400801002004,0x400801001804,0x501002004008,0x300601402805,0x801002001803,0x300600c01808,0x1a00600c01803,0x680700e,0xe0100000001a,0x680700e,0xb01c03923800,0x244401002004,0x300600e02002,0x403401002003,0x1a01202524808,0x548a90c04242,0x300600d22005,0x1a00801002003,0x31dc0680d246,0x400801005803,0x300601002248,0x909a02004803,0x340000700e,0x3509602007000,0x500a01402835,0x886c0d01a009,0x1a0080100401a,0x800a0200d01a,0x24100600c04005,0x80340680d246,0x1a4940680281a,0x24b0100d41a808,0x1a034024040a2,0x1a01c03804800,0xb0120680d01a,0x989e0241a835,0x44d0680d004c4c,0x40080200d009,0x1a0080100d01a,0x24d47e01402a4c,0x1a48e90001803,0x24f0349380481a,0x906a0d40481a,0x901294051a51,0x200c9680700e,0xe49802403009,0x680700e,0x501c03927000,0x100e1342a84b,0x1602c8b403801,0x448a06802c5d,0x90120211e004,0x34a40680d008,0x1a0340151f003,0x5500a0680281a,0x25527894c02855,0xe0128d52a0a4,0x99631fd2d80e,0xe01c934049d8,0xd00e,0x30160380724f,0x200488c01803,0x300600c01c92,0x392600d2c803,0x400800c01803,0x847600d1d004,0x54a402004809,0x30060691e805,0xef03406925003,0xb03400c01803,0x300600c01803,0x4b09602401803,0x50080100200b,0x300601402805,0xb03402001803,0xb0080100581a,0x501001002004,0x300600c02808,0x400801002003,0x500801402004,0x400601001804,0x901202401803,0x801002009,0x500a01002004,0x300602402805,0x801002004009,0x501002004008,0x301601402805,0x400801005803,0x801002004008,0x800600c01803,0x801002004008,0x901000c01808,0x1dd00a00c01805,0x70131280c819,0x59e732530807,0x700e02000801,0x700801002005,0x25d00338800a5e,0x300600c03807,0x1a46e06922803,0x51e094c02248,0x901297c04004,0x44720211c009,0x300600c01804,0x400801002005,0x300801002804,0x300600cb325c,0xb01202c04803,0x55001002404008,0x700e02404009,0x700a00402801,0x8a5002408809,0x80160680401a,0x80100240d20c,0x901001119004,0x26d00a97004008,0x5010020040a5,0x846c00c01808,0x901002004005,0x801602405809,0x300600c01803,0x500a01402803,0x800600c01803,0x90100680581a,0x300800c04009,0x446002001804,0x300602004003,0x300600c01803,0x800a02002808,0x501001404003,0x301000c01803,0x901677804809,0x301000e25a50,0x501200c01803,0x34ca01402805,0x300600c01803,0x800600c01803,0x54a80200580b,0x300600c05805,0x300800c01803,0x40068b801804,0x300600c01803,0x300600c01803,0x300a02002808,0x300600c01809,0x44c01222c04803,0x501202402805,0x700e02400805,0x901201404805,0x1a4994e40480d,0x1e83ce7980d273,0x50a40240281a,0x25d0088c802008,0x40102993793d,0x26501202402008,0x34cc02404809,0x90f002519803,0x300600c04c4d,0x53d01200c01803,0x90060269c809,0x24d00600c01803,0x34b2068f101a,0x300600c01809,0x22f00601001804,0x300600c02230,0x300600c53803,0x400601001804,0x900602401803,0x945001402a66,0x23be00d33803,0x300601627002,0x26900e01c04803,0x919e026b4555,0x100e01c03a66,0x300600c03801,0x53c00699c01803,0x503448c0d252,0x400600c01803,0x1582ae00c02003,0x300600c01804,0x901000c01a71,0x300600c04808,0x300600c02803,0x900c02402803,0x501201402c4f,0x100a02402809,0x700a02402801,0x257a7a0240a809,0x900a0680281a,0x26100a97802805,0xa84e401004004,0x800802002805,0x500a02402804,0x1a00a00c01a68,0x340000d00e,0x40100100701a,0x701201002004,0x900201400805,0x300600c01807,0x400600c01803,0x1a03401002004,0x1a0340680d01a,0x300600c0181a,0x400801004004,0x400801002004,0x400801002004,0x800a02002003,0x300600c01805,0x300600c01803,0x2510ce1dc33803,0x2720ce01002004,0x300600d37867,0x27000800c01803,0x770ce19d25804,0x30ee3c43ba55,0x400800c01803,0x26d00801002004,0x300619cb3867,0x400600c01803,0x40089b802008,0x27100601002004,0x400600c01803,0x400801002004,0xb01601001804,0x30060200580b,0x300600c02003,0x300600c01803,0x300a01402805,0x301600c01803,0xb01602005803,0x800602c04008,0x300600c01808,0x801000c01803,0x345c02001803,0x300601401805,0x300600c01803,0x800a02002808,0x300602002803,0xb01c78004003,0xe4ec00005800,0x300600c04003,0x300800c02003,0x100a01d12803,0x300e9f000805,0x400601001803,0x34ea00c01803,0xb00600c01803,0x27801002c05808,0x300602c02805,0x301000c01803,0x30068c001803,0x300600d3d803,0x300600c01805,0x300600c01803,0x501001404003,0x300600c01803,0xb01600c01803,0x300600c0580b,0x800600c01804,0x500a0140422e,0x27d00600d15805,0x801602004008,0x80100200400b,0x501002c04008,0x301601402805,0x300600c05803,0x800a02004008,0x801001404008,0x800a02004274,0x301000c04008,0x501002001803,0xb3c201401803,0x23000600d3b80b,0x27e00a01513008,0x84fe00c01a2c,0x54f20200580b,0x30069e805805,0x50100140400b,0x2804e800c01808,0xb01601401803,0x5200e01c0580b,0x801000402007,0x100e01c03808,0x28600e01400805,0xb00f49808811,0x20d00e02d4a007,0x5200e01c03807,0x801001c03807,0x700a01c03807,0x701001c54a92,0x28c00e03403807,0x1e500e01c03808,0x160000580e,0x700e01c0728e,0x23200814800808,0x700e02004004,0x700801402005,0x301aa1d42007,0x28da74a400180d,0xb01002c2900b,0x500a01c0400b,0xb01a02d47807,0x846414804008,0x500a01c03808,0x2930a403403807,0x500e1485500d,0x801a02003808,0x500e01403a8b,0x700001c07007,0x700e03803800,0x700801c02007,0x701201c03cc1,0x500e01c03807,0x501e09412a9a,0x700e01404809,0x2604ca6c03807,0x50120240280f,0x2500e01c03807,0x700e09413026,0x500e01c03807,0x700e02402809,0x400801c03807,0x6300e01431805,0xe00801002807,0x40c603800000,0xb00400831804,0x2500600c1280b,0x801602c31063,0x6301202404863,0x100201c02808,0x2504c09831807,0xb0c402c05863,0x400e00805802,0x700a18c02804,0x400801403863,0x6367e190321eb,0x2d53a18c02004,0x30060942929c,0x2a201602c31825,0x901202013026,0x700200403808,0x6304c18c12863,0x1692d0a754e026,0xe01c01c22845,0x1da00e015f8005,0xe01c03802807,0x2200000000022,0x40088880700e,0xb016008013f9,0x6380400c01a9a,0x901002c05862,0x100201c04009,0x29f04c09950007,0x2201618c3100b,0x6254208811022,0x700402c0100b,0x59020140700e,0xe00a01cec807,0x6c0700e,0x22301c0380d800,0x200520c01803,0x3006a6c0580b,0x6354009813490,0x90120214f063,0x700200403808,0x1b0c4a840580b,0x2601606c0d81b,0xb00402c05826,0x4470d01a0f6002,0x300a01c12807,0x500600c03803,0x400809402825,0xd54c05153825,0x2a004a00c01825,0x2604c02c1280b,0x701002404808,0x630c601c00801,0x2a60c609813063,0x700e5acb52a7,0x700e01c03807,0x700e01403807,0x800e01c00007,0xb00e01c03807,0x700e02c0580b,0x800e01c03807,0xb01602004008,0x700e01c0580b,0x801002004007,0x75382ad542a6,0x700e01c04007,0x801002004007,0x700001c07007,0x700e03803800,0x700801c02007,0x700200400805,0x700e01c03807,0x500e00c03803,0x801618805862,0x100e02002805,0x2601618803801,0x800a0140400b,0x2500e00400807,0x700e18c13026,0x101000400801,0x700a02002808,0x663da00403801,0x400818e24066,0x1155008d54863,0x704c00c01826,0x400801403826,0x2600a01002007,0xb54a09952005,0x630c409805826,0x2604c09831867,0x16c552aa013063,0x900a0980416d,0x4601209804808,0x100e09803846,0x2600a09800807,0x700e01c03826,0x100e01c03807,0x100e00400807,0x700e01c03800,0x200c00802807,0x100200400806,0x100200400801,0x600401801001,0x100200400801,0x2a954e00400801,0x10020054e8ac,0x100200400801,0xe00e00400801,0x700001c00007,0x400e01c0380e,0x700a01c02007,0x700201c03803,0x300601c03807,0x700e01c03807,0x700601c01807,0xb04a02d55005,0x701001402808,0x700a01c03807,0x801609805aab,0x700e02002805,0x2604c09403807,0x700e01c03825,0x800e01c04007,0x700e01404005,0x500a01c03807,0xa0000280e,0x400801007005,0x400801002004,0x700a01002004,0x500200400801,0x300600c01807,0x400600c01803,0x500a01002004,0x500a01402809,0x300601400801,0x400801001803,0x400801002004,0x400801002004,0x100200402804,0x300600c02801,0x300600c01803,0xe01c02401803,0x1dc013095f92ce,0xe01c03964009,0x2cc0000000004f,0x400800c0700e,0x253400c01803,0x300602dff802,0x807800c05003,0x90120f004ac7,0x2c600a01564808,0x300600c01803,0x2ca07802801803,0xf209e13c1e2cb,0x2cd00600c01803,0x300600c0596f,0xe01215804009,0x240000e,0x43106a0d40480e,0x500a01404034,0x901002004005,0x857c00c01808,0x501001404008,0x2ca09e00c01808,0x90120200500b,0x500a02004808,0x906802005ad1,0x501001404008,0x806802004008,0x90acba569808,0x901400005009,0x340680241e000,0x2d600a01404ad4,0x901202004008,0x8068b1c04009,0x30200a0215fabd,0x340100146e008,0x3c09e00c04003,0x4f0140d01a2cb,0xa00a0156803c,0x34068b481e04f,0x500ab542780a,0x340680d01a034,0xa00a0d002ad7,0xe01c0240000a,0x90120280480a,0x340691001a034,0x988402622009,0x35900240480b,0x4f0100f15e003,0x800600c1a003,0x858a01402acf,0x4f59813c01803,0x90120240483c,0x2da09eb6427ad8,0x340125c004809,0xe01c0241a009,0x6012008032e8,0xe01c03967809,0x2d80000000004f,0x550aa8b40700e,0x100e0580b459,0x500a01403801,0x2bb00600d64805,0x901202416008,0xa014b080402c,0x3c58800c01adc,0xa00a0f168005,0x2355ba02802805,0x50580b09f2de,0xe01205802816,0xa0000002780e,0xe01c02000000,0x2780e,0x3006038072d9,0x29b00600c01803,0x301723001002,0x300600c01803,0x9012b9804003,0x2dc58202160009,0x3014b0c02805,0x2d25a20f001803,0x31e613c2783c,0x300602801803,0xb2e2b9c01803,0x35ca00c01803,0x301612c25809,0x400800c01803,0x500a00c01803,0x800602002805,0xa0100200580a,0x300602004009,0x501001404003,0x300600c01803,0x301202001803,0x800a02002808,0x300600c04003,0x35b402805009,0x400600c01803,0x501200c02003,0x301000d75805,0x2b701602963808,0x300600c01808,0x301401402add,0x900600c01803,0x860601404003,0x300600c0292e,0x300600c01803,0x300600c01803,0x300600c01803,0x388002429809,0x900602402003,0x300600c01803,0x4be0132fc04803,0x2b6014b2001809,0x30120256a00a,0x300600c01803,0x55d400c01803,0x300600d5d005,0x900600c01803,0x17201200c01809,0x1ee00600c01809,0x70131040c819,0x9a3f33d7b807,0x700eba8049d6,0x300601002003,0x4e4002bbc03803,0x500e01d77001,0xa56a02964803,0x51e8b78f82d5,0x9012bc004003,0x35720215c009,0x300600c01803,0x500600c01803,0x1742e6bc576803,0x300600c02975,0x901602401803,0x4bd0121480480b,0x80135b004009,0x800e00400807,0x4f01002804008,0x80108380400b,0x351600c04009,0x800abb404808,0x800a020bd008,0x5010acc01803,0x801202004008,0x44201203004808,0x597c02406809,0x901202400805,0x501201403807,0xa59e01402809,0x20a41282027b04,0xc0180256b00a,0x2eb006a2001aea,0x90104fd77009,0x82ee00c01803,0x30100240497a,0x901202559803,0x501201404977,0x901270d7c811,0x300602404809,0x600c01809,0x500a00c01803,0x300602c02805,0x80100200400b,0x901002004008,0x500a01402808,0x801002001808,0x800602004003,0x500601401809,0x800600c01803,0x801002004008,0x901002004005,0x300602c0480b,0x300600c01803,0x800a01402805,0x90100200580a,0x301600c0180b,0x800600c01803,0x300600c01a74,0x300600c01803,0x501001404003,0x300600c04005,0x300a00c01803,0x20047bc02803,0x300600c01c43,0x700e02401803,0x100b5a6ab2fb,0x700e01c04001,0x2f900357800afa,0x2d700601403807,0xa2480296e1f1,0x300600c01ae5,0x300600c01803,0x2fe01202001803,0x93726e004009,0x3006014bc2ff,0x300a00c01803,0x900a00c01803,0x1501311004806,0x900a0265f809,0x100201404805,0x500e01404805,0x5900a02402805,0x501401402ae0,0x35e401577809,0x900a01401805,0x500602002805,0x32f401404003,0x500a01404805,0x35f60157d005,0xa01c02404003,0xe01200005000,0x300800c01803,0x300600c01804,0x100a01c04803,0x300e02400805,0x300600c01808,0x901413c04003,0x500a13c04009,0x300600c0180a,0x300600c01803,0x300600c01803,0x800600c01803,0x52f402004805,0x300600c04003,0x300600c01803,0x901202404803,0x901202404809,0x900a02402807,0x500e02403809,0x900602402803,0x2cd00a01402803,0x50581440a014,0x95c602428805,0x901201402ae4,0x5104608d73809,0x902801402af1,0x901201402af6,0x502808c11814,0x2300abfc0497a,0x300a02404805,0x900a00c04809,0x120000480e,0x400801007009,0x400801002004,0x701201002004,0x900202400809,0x300600c01807,0x400600c01803,0x30501201002004,0x901202404809,0x6d1ec1b58386d,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x901202584809,0x30060240497b,0x300600c01803,0x300600c01803]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7_1 : List (List Nat) := [[w84,w214,w265,w360,w406],[0xf0f0f000f0f0f00,w214,w265,w297,w360,w406],[w91,w214,w265,w285,w297,w360,w406],[w91,w214,w265,w297,w360,w406],[w94,w214,w265,w285,w297,w360,w406],[w94,w214,w265,w297,w360,w401,w406],[w97,w214,w243,w265,w297,w360,w406],[w97,w214,w265,w297,w360,w406],[w99,w214,w265,w297,w360,w406],[w101,w195,w214,w265,w297,w360,w406],[w103,w214,w243,w265,w297,w360,w406],[w103,w214,w265,w297,w360,w406],[w105,w182,w214,w265,w297,w360,w406],[w105,w214,w265,w297,w360,w401,w406],[w106,w214,w265,w297,w360,w401,w406],[w107,w182,w214,w265,w297,w360,w406],[w107,w195,w214,w265,w297,w360,w406],[w107,w214,w265,w285,w297,w360,w406],[w107,w214,w265,w297,w356,w360],[w107,w214,w265,w297,w360,w401,w406],[w114,w214,w243,w265,w297,w360,w406],[w114,w214,w265,w297,w360,w406],[w117,w214,w265,w297,w360,w406],[w118,w214,w233,w265,w297,w360,w406],[w118,w214,w265,w297,w360,w406],[w122,w208,w214,w265,w297,w360,w406],[w122,w214,w265,w297,w360,w406],[w123,w214,w265,w297,w360,w406],[w127,w182,w214,w265,w297,w360,w406],[w127,w214,w265,w297,w360,w406],[w132,w208,w214,w265,w297,w360,w406],[w132,w214,w265,w297,w360,w406],[w133,w214,w265,w297,w360,w406],[w137,w208,w214,w265,w297,w360,w406],[w137,w214,w265,w297,w360,w406],[w138,w265,w297,w360,w401,w406],[w141,w214,w265,w297,w360,w406],[w146,w214,w265,w297,w360,w406],[w147,w182,w214,w265,w297,w360,w406],[w147,w214,w265,w297,w360,w406],[w151,w167,w214,w265,w297,w360,w406],[w151,w214,w265,w297,w360,w406],[w153,w167,w214,w265,w297,w360,w406],[w153,w214,w265,w297,w360,w406],[w156,w167,w214,w265,w297,w360,w406],[w156,w214,w265,w297,w360,w406],[w157,w214,w265,w297,w360,w406],[w161,w214,w265,w297,w360,w406],[w166,w214,w265,w297,w360,w406],[w167,w182,w265,w297,w360,w406],[w167,w208,w265,w297,w360,w406],[w167,w214,w233,w265,w297,w360,w406],[w167,w214,w243,w265,w297,w360,w406],[w167,w214,w265,w285,w297,w360,w406],[w167,w214,w265,w294,w297,w360,w406],[w167,w214,w265,w297,w334,w360,w406],[w167,w214,w265,w297,w356,w360,w406],[w167,w214,w265,w297,w360,w382,w406],[w167,w214,w265,w297,w360,w401,w406],[w168,w214,w265,w297,w360,w406],[w171,w214,w265,w297,w360,w406],[w171,w265,w297,w360,w406],[w176,w214,w265,w297,w360,w406],[w181,w214,w265,w297,w360,w406],[0xa0a00000a0a00000,w214,w265,w297,w360,w406],[w182,w195,w265,w297,w360,w406],[w182,w208,w265,w297,w360,w406],[w182,w214,w243,w265,w297,w360,w406],[w182,w214,w264,w265,w297,w360,w406],[w182,w214,w265,w280,w297,w360,w406],[w182,w214,w265,w294,w360,w406],[w182,w214,w265,w297,w355,w360,w406],[w182,w214,w265,w297,w356,w360,w406],[w182,w214,w265,w297,w360,w406,0xffffa0a0ffffa0a0],[w182,w214,w265,w297,w360,w406,w408],[w182,w214,w265,w297,w360,w406,w410],[w184,w214,w265,w297,w360,w406],[w187,w214,w265,w297,w360,w406],[w190,w214,w265,w297,w360,w406],[w193,w214,w265,w297,w360,w406],[w193,w265,w297,w360,w406],[w194,w214,w265,w297,w360,w406],[w195,w214,w233,w265,w297,w360,w406],[w195,w214,w243,w265,w297,w406],[w195,w214,w264,w265,w297,w360,w406],[w195,w214,w265,w294,w297,w360,w406],[w195,w214,w265,w297,w355,w360,w406],[w195,w214,w265,w297,w360,w406,w408],[w195,w214,w265,w297,w360,w406,w410],[w196,w214,w265,w297,w360,w406],[w197,w214,w265,w297,w360,w406],[w200,w214,w265,w297,w360,w406],[0xaa88aa88aa88aa88,w214,w265,w297,w360,w406],[w205,w214,w265,w297,w360,w406],[w205,w265,w297,w360,w401,w406],[w205,w265,w297,w360,w406],[w208,w214,w233,w265,w297,w360,w406],[w208,w214,w243,w265,w297,w360,w406],[w208,w214,w265,w285,w297,w360,w406],[w208,w214,w265,w294,w297,w360,w406],[w208,w214,w265,w297,w344,w360,w406],[w208,w214,w265,w297,w356,w360,w406],[w208,w214,w265,w297,w360,w387,w406],[w208,w214,w265,w297,w360,w401,w406],[w210,w214,w265,w297,w360,w406],[w210,w265,w297,w360,w406],[0xaaaa0a0aaaaa0a0a,w214,w265,w297,w360,w406],[w211,w214,w265,w297,w360,w406],[w212,w214,w265,w297,w360,w406],[w212,w265,w297,w360,w406],[w213,w214,w265,w297,w360,w406],[w213,w265,w297,w360,w406],[0xaaaaaa00aaaaaa00,w214,w265,w297,w360,w406],[w214,0xc000c000c000c000,w265,w297,w360,w406],[w214,0xc0c00000c0c00000,w265,w297,w360,w406],[w214,w233,w243,w265,w297,w360,w406],[w214,w233,w265,w294,w360,w406],[w214,w233,w265,w297,w356,w360,w406],[w214,w233,w265,w297,w360,w406],[w214,w233,w297,w355,w360,w406],[w214,w234,w265,w297,w360,w406],[w214,0xc0c0f0f0c0c0f0f0,w265,w297,w360,w406],[w214,w235,w265,w297,w360,w406],[w214,w237,w265,w297,w360,w406],[w214,w238,w265,w297,w360,w406],[w214,w242,w265,w297,w360,w406],[w214,w243,w265,w285,w297,w406],[w214,w243,w265,w294,w297,w360,w406],[w214,w243,w265,w297,w352,w360,w406],[w214,w243,w265,w297,w356,w406],[w214,w243,w265,w297,w360,w401,w406],[w214,w243,w265,w297,w360,w406],[w214,w243,w297,w360,w392,w406],[w214,w244,w265,w297,w360,w406],[w214,w245,w265,w297,w360,w406],[w214,w250,w265,w297,w360,w406],[w214,w254,w265,w297,w360,w406],[w214,w261,w265,w297,w360,w401,w406],[w214,w261,w265,w297,w360,w406],[w214,w264,w265,w285,w297,w360,w406],[w214,w264,w265,w297,w360,w401,w406],[w214,w265,w267,w297,w360,w406],[w214,w265,w271,w297,w360,w406],[w214,w265,w273,w297,w360,w406],[w214,w265,0xf0000000f0000000,w297,w360,w406],[w214,w265,w285,w297,w349,w360,w406],[w214,w265,w285,w297,w355,w360,w406],[w214,w265,w285,w297,w360,w406],[w214,w265,w285,w297,w360,w406,w408],[w214,w265,w285,w297,w360,w406,w409],[w214,w265,w285,w297,w360,w406,w410],[w214,w265,w285,w297,w401,w406],[w214,w265,w285,w360,w401,w406],[w214,w265,w286,w297,w360,w406],[w214,w265,w290,w297,w360,w406],[w214,w265,w292,w297,w360,w406],[w214,w265,w293,w297,w360,w406],[w214,w265,0xf0c0f0c0f0c0f0c0,w297,w360,w406],[w214,w265,w294,w297,w356,w360,w406],[w214,w265,w294,w297,w360,w406],[w214,w265,w294,w297,w360,w410],[w214,w265,w294,w360,w401,w406],[w214,w265,w295,w297,w360,w406],[w214,w265,w295,w360,w406],[w214,w265,0xf0f03030f0f03030,w297,w360,w406],[w214,w265,0xf0f05050f0f05050,w297,w360,w406],[w214,w265,w296,w297,w360,w406],[w214,w265,w296,w360,w406],[w214,w265,0xf0f0f000f0f0f000,w297,w360,w406],[w214,w265,w297,w298,w360,w406],[w214,w265,w297,w299,w360,w406],[w214,w265,w297,w300,w360,w406],[w214,w265,w297,w301,w360,w406],[w214,w265,w297,w303,w360,w406],[w214,w265,w297,w305,w360,w406],[w214,w265,w297,w306,w360,w406],[w214,w265,w297,w308,w360,w406],[w214,w265,w297,w312,w360,w406],[w214,w265,w297,w315,w360,w406],[w214,w265,w297,w316,w360,w406],[w214,w265,w297,w318,w360,w406],[w214,w265,w297,w323,w360,w406],[w214,w265,w297,w325,w360,w406],[w214,w265,w297,w334,w360,w406],[w214,w265,w297,w343,w360,w406],[w214,w265,w297,w344,w360,w406],[w214,w265,w297,w347,w360,w406],[w214,w265,w297,w347,w406],[w214,w265,w297,w352,w360,w406],[w214,w265,w297,w356,w360,w398,w406],[w214,w265,w297,w356,w360,w401,w406],[w214,w265,w297,w356,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_1 : LevelN true n26_T 7 n26_d7_1 :=
  levelStep_fast (nl := 1281) (nx := n26_x6) (hintWords 2048 5 [0x460c02436809,0x30b01201002004,0x300600d85009,0x400801002003,0x30da3dc36b08,0x400800c01803,0x400801002004,0x300600c01804,0x500001407005,0x300603802800,0x300800c02003,0x500600c01803,0x100200400807,0x300600c03805,0x300600c01803,0x500600c01803,0x501201402805,0x300a00400805,0x300600c01803,0x300600c01803,0x300600c01803,0x100201401803,0x300601400801,0x300600c01803,0xb01600c01803,0x520a4a180580b,0x100601c08cb8,0x100e02004008,0x700e01c03801,0x7016c700380b,0x28c01a01c03a0f,0xad63001403807,0x700e5f004007,0x702201c03807,0x700e02003807,0x700e02004007,0xb00002c07207,0x28750a0398a000,0x3160080340200d,0x3022004044b9,0x701002001ab3,0x300a00c02807,0x700e01c03807,0x801603405b13,0x500e0200580b,0x11016c5403805,0x846c0340400b,0x14000a0158b807,0x11022c6406807,0x31b00a01c068ae,0x801001cbe008,0x756602004011,0x500e01c02807,0x401602c05852,0x53701614802007,0x701601005804,0x52a01214804007,0x701002005809,0x5200201400852,0x1102214803807,0xb01602c2900d,0xe00002c0000e,0x40160000700b,0xb0a414802052,0x30161880580b,0xb00402c06803,0x600c0081680b,0x701002404808,0x200801c00801,0x400200401004,0x5210040b402001,0x2d02808c1182d,0x201c00803006,0x20000380000e,0x400401016800,0x6200402c0100b,0xb0160500a002,0x700400c01814,0x100001c0c807,0x4d600a06402004,0x400801c029d3,0x403200409801,0xe9a000c01b24,0x700e06407007,0x1f203206594007,0x702601c03807,0x700401c0cb29,0x700ec9803b2c,0x2f64e01c0c007,0x17e00e01c03807,0xe01c038e2007,0xe0000380700e,0xe01c06407000,0xe01c0380480e,0x1c01007008,0xe0080380000e,0xe01c00c0700e,0xe01c03a9000e,0xe01c0640700e,0xe01c03807019,0x701c0380700e,0xe01c0380700e,0x2f46e0bd95019,0x1800e00817807,0x200e0bc0c02f,0x18030cac03802,0x200e06003ab5,0xe01c0380700e,0xe0000380000e,0x1c0100704b,0xe0080380000e,0xe01c0040700e,0xe01c0380380e,0xb01c03807003,0xe01c0380700e,0xe01c0380704b,0x4b01c0382580e,0xe01c0380700e,0xb03e12c0700e,0x1f00a01598008,0x803e0840f821,0xb01001404005,0x33156e02c0400b,0xe00801410805,0x400401802804,0xe01c01402005,0x501c0000000e,0x500e12c0284d,0x700a00401001,0x1600a05802807,0x400815439005,0x33300a22404055,0x7201002002805,0x1600600c0b072,0x50e41c839005,0x50aa01402872,0x503201402855,0x101201c02c20,0x700f32402004,0x500201002007,0x300a010d0001,0x32601601e67003,0x500e01443007,0x700e01c02807,0x700e01c03805,0x33500e05403807,0x700e0151c005,0x500e01c03807,0x500eae002807,0x800002007008,0x101003804000,0x800802002008,0x700e01c03cf3,0x101000404004,0x801002002007,0x51e01000c04003,0x801602c0580b,0x801002005808,0xb00e01402807,0x801002c0580b,0x70108e404008,0x2a02a01c02805,0x800e01c15015,0x801001c03808,0x757202004008,0xe00801403805,0x49660141a804,0xe01c0d402035,0x1a80e,0x3506a03807035,0x350100d402835,0x3406a0d01a805,0x40080d40f805,0x100e01402835,0x300601403801,0x50b00d41a834,0x3400a01402805,0x506a0d41a834,0x600e01c1a005,0x41a00401c03802,0x700a01c00801,0x100e00403808,0x1400e08c03d1d,0x1002cd800802,0x100e16000858,0x10080b400801,0x100200403804,0x102801400807,0x100600c0a001,0x100401803002,0x800e01404001,0x2d00200400801,0x230460b688001,0x167000401014,0x566e00401001,0x405a00400805,0x100200402001,0x100201416814,0x900a00402801,0x300605000801,0x3500803802001,0x406a0125ac30,0x3501c03807035,0xe06a00000000,0x906a0d41a80e,0x3500a0d404035,0x1f3e60d01ac34,0x6406a01002035,0x33b1bad459e036,0x3506800c01834,0x643e619032035,0x350680d03233d,0x340680d01a835,0x401c0101a33e,0x600800803055,0xe01c0382a804,0x550aa03800000,0x700a1562f005,0x5500200800855,0xf802c15403807,0x550080102a82f,0x646727ada5b3c,0x1600600c0b061,0xf80c81903233d,0x550aa1542a864,0x5202c1140b055,0x1102305c0580b,0x5270a401003804,0x520081480253b,0x901202003807,0x500214803808,0x5200e01c29001,0x646a81919e00d,0x520c884908a10,0x520a401029004,0x17f02214808852,0x301a18d4e02a,0x17f68ed1806803,0x300611422a9c,0x300600c01803,0x300600c01803,0x3adb55c01803,0x300600c01803,0x300600c00803,0x300600c01803,0x4507e7d01fb3e,0x3f08a0fc9283f,0x300600c1f8f9,0x300600c01803,0x300656401803,0x300600c01803,0x4508a6e9a6045,0x3006114c034d,0x41800c01816803,0x901202011823,0x700200403808,0x105a01016804,0x2d00800402001,0x3410280b689d12,0x64192191a1b42,0x3456880b43233a,0x405a01016804,0x3460460b41182d,0x29d0c6a74c1347,0x34d3040a80a014,0x36a4051a9814,0x32402800c01814,0x3006f940c819,0x300801001803,0x300a75a6b805,0x300600c02004,0x700601c02003,0xfd00e01d93828,0x76c801c01807,0x300e00c01b35,0x300600c01807,0x300601c01803,0x300e61403803,0xe64600c01807,0x3600000a000028,0x400600c0180e,0x33400600c02003,0x93aa025b1808,0x300800c04362,0x400600c01803,0x300600c03803,0x1f5050d8401803,0x71fc0a003828,0x300600c01803,0x300600c01803,0x300600c01803,0x36500e00c01803,0x300600c03986,0x300601c01803,0x701c01c01803,0xe00e00003800,0x700801c03807,0x400e01403804,0x700e01c00807,0x700e01c03804,0x300e00c03807,0x63016da802807,0x800a0140400b,0x36b00e01c03807,0x501002c1280b,0x700e01c04005,0x6304a01c02807,0x700e01c31825,0x501001c04007,0x700e01c02808,0xb09612c05807,0x400600c01803,0x400800c01804,0x400600c01803,0x800a01402805,0x801602c04003,0x800600c01808,0x301001404005,0x300600c01808,0x300602001803,0x301000c04003,0xe65c00c02803,0x36d00002c0000b,0x400600c0180e,0x300600c02003,0x300600c01804,0x500eda002003,0x76de00402801,0x300600c04003,0xb01602001803,0xb00a015b7008,0x300600c01803,0x300600c01803,0x300600c01803,0x501000c01803,0x301000c02808,0x37000600c01803,0x300600c01803,0xe01c0380200e,0xe00000001800,0x1d892802c0700e,0x482004009ba00b,0xe00000c01800,0x301c0380700e,0x37c01c0380700e,0xe6fc039ba80e,0xe01c00c07376,0x6501c00c0700e,0xe00603807065,0x30068e80180e,0x300000c0700e,0xe01c03807000,0x96f6021b900e,0x373010de0049d7,0x11a6005be807,0x300000c03b79,0x601001804,0xe01c00c0700e,0xe0caddc07003,0x650ca03832865,0x301c1947f80e,0x300600c0180e,0x300600d1d803,0x300600c01803,0x37f6f400c01803,0x300600d4f187,0x300600c01803,0x60000180700e,0xe01c03807000,0x90040200300e,0x701000804806,0x400c01003000,0x1600401800007,0x4b600400c03003,0xe01c0180700e,0xe00ce0007006,0x8200c03841006,0x601c01c0100e,0x23c0aae040300e,0x600c01c03855,0x160aa05803807,0x700c01803855,0x75760580b382,0xe06a01803806,0x1c03807004,0xe01c0000001a,0x340d40000e,0x38800a01402805,0xe01d0bc1a034,0xe06a0380700e,0xe0340380700e,0x3401c01407005,0xe01c039c580e,0xe0340380d00e,0x1a01c0680700e,0x815ee3004008,0x34038072bd,0xe01c0380001a,0x350000680700e,0x340100d004,0x500201403b84,0x38970c01dc7001,0x38f0060d001834,0xe034038074b4,0xe0340380d00e,0x1a01c0680701a,0x1a01c069c680e,0x1a06a0200401a,0x506ae4004035,0x347260d41a035,0x800a0201a8b0,0x8068e4404005,0x3400ae495fabe,0xe01203805805,0x160000700e,0x300602c07000,0x201603807422,0x30060024000b,0x3601c03807000,0xe01c039ba80e,0xe01c0380700b,0xb01ce6407005,0xe01c0380580e,0xe01c02c0580e,0x2c001603807036,0x80000200700e,0x801003807000,0x800802002008,0x801c03807423,0x101000404007,0x800002003808,0x1000c04003,0xb01c0d9cd00e,0xe0100380700b,0xe00a0380400e,0xb01c0d807005,0x501002004008,0x3606c01402805,0x80100201b036,0x801002004008,0x500a01560808,0x1003807005,0x801c03800008,0x401001004008,0xe01c03a10808,0x800202000007,0x801000003801,0x800602001808,0x601c018074b2,0xe01c0200700e,0x701c01407008,0x800c0380300e,0x8010021cf008,0x500a015cd807,0x339162e75ce007,0x701002003807,0x801002004007,0x700a01d61008,0xe00203801005,0xe00000000029,0x3006dd00700e,0xb3b325405c1b,0x30060000700e,0x1e01c03807000,0xe74e039bb00e,0x201c03807399,0x201c0380700e,0xe0520381480e,0xe01c03807029,0x1887460380701e,0x701c038e2ba4,0xe00001c00007,0x700e00c07007,0x700801c02007,0x900e01c03c1c,0xe01001c03807,0x700001c0700e,0xe00c03803,0xe0040380f00e,0x29004038013a2,0xe00e01c0700e,0xe00e4000380e,0x1e74a0080701e,0x700e01c0f23d,0x1e03c0780f007,0x18900e01c03807,0x2c303c079d3007,0x700e01c03807,0x200c008031c6,0x100a01402805,0x200200400801,0x600401a3c801,0x500a01402802,0x100200400801,0x100200400ba9,0xb2758ea99b801,0x100201400b3a,0x500200400801,0x500a01402801,0x100200404805,0x100200400801,0xc700200400bab,0x601c03800801,0xe01c00003000,0x600805801006,0x800cf9801004,0x201201804802,0x300c00003808,0xe00001c01806,0xe00c0380700e,0xe00cebc07006,0x200c03801006,0xe01c01c0100e,0x3b000c03807006,0x3b100e0591f016,0x1600e00803006,0x600e0580b016,0x1602cec803806,0x700c01c03ac4,0x701c03803007,0xe01c00003800,0x700801c03807,0xe01403804,0x700e01c00807,0x701c03807000,0x300e00c03807,0xe01603802807,0x801c0140700b,0xe01c01c0700e,0xb01c02c07007,0x701001402808,0x3b776c01c03807,0x700e01d9d8b3,0x501001c04007,0x700e01c02808,0xe06801403807,0x1c03807003,0x38801c0000000b,0x10f801a835,0x4f01013c04000,0x500a01402800,0xe01c0380700e,0x801ce2c07034,0xe00a0380280e,0xe01c0d00700e,0x801c02c0700e,0xe00a0380700e,0x80160380700e,0xe09e02004008,0x140001a00e,0x34712e1c0700e,0x3e17720101a004,0x4f0060d000008,0x776a00004003,0x3bb00201400805,0xe01c03807007,0x4f0140381a3ba,0xe0100380500e,0xe01c02807005,0x801403807034,0x577802120834,0x340680d01a005,0x501001404034,0x80100d004008,0x5068015de84f,0x401c1340700b,0x1c800004,0x801000004,0xb00402c0700e,0x3f100600c05bef,0xe0e40380700e,0xe01c02c0700e,0x3c301c0140700e,0xe7880381b00e,0xe01c03807072,0xe0e41c80700e,0x3c548402c3900e,0xe40100700b,0x7200803800072,0x40e401004000,0xe01c03800072,0x800202003808,0x801001c04001,0x800602001808,0x7201c1c807424,0xe01c1c80700e,0x7201c1c807072,0x7201c1c9e300e,0x801002004072,0x500a01439243,0x3606c0d81b005,0x801001404008,0x801002004008,0x200a01402805,0xb00100080e,0x400803800000,0xb00001002000,0xe01c02ced405,0xe7da00c01bc9,0x3cf01c1600700e,0xe01c039e180e,0xe01c03807002,0x5801cf280701e,0xe0b00380700e,0xe01c03807058,0x401c505e5858,0xe00003807,0x70080100380e,0x400e01003800,0x700e01c00007,0x800e01c03809,0x700e0380700e,0x700601c01807,0x5801c1600741e,0x5801c161e600e,0x700e03807058,0xe00e01c0700e,0x6179a16007058,0x700e01c30a44,0x6103c01ca1007,0x700e01c3081e,0x2c603c079e7007,0x300e01c03807,0x40080380180e,0x400000001800,0xb00001002000,0x279202cee406,0xe01c039f3802,0x3d801c00c0700e,0xe7b6039e200e,0x301c038073ca,0x301c0380700e,0x640c80380700e,0xe01c0380700e,0x37a800c01803,0x300000c0200e,0x601007000,0x300800c02003,0x97ae021e1000,0x3c8010f48049db,0x11a8005ed007,0xe01c03803bd3,0xe0060380180e,0x640c8038323d5,0x10101c1903200e,0xe00603807064,0x300600c0180e,0x300600c01803,0x300600c01803,0x29f314f71eb003,0x300600c01803,0x300600c01bd9,0xe01c0380700e,0xe0e40380701a,0xe01c0040700e,0xe01c0380380e,0x3de01c03807003,0xe01c0380700e,0xe01c0380700e,0xe01c0380700e,0x3509612c0700e,0x506a0141a808,0x350680d41a035,0x801002004008,0x2c701002004008,0xe00a01402805,0x8201c0380700e,0x901c0380700e,0xe01c0380758d,0x701c039e3808,0xe0060380700e,0xe01cf740700e,0xe01c0380700e,0xe01c0640700e,0xe01c03807007,0x557c40380700e,0x700e01c2aa45,0x5502c1540b007,0x3e300e01c03807,0x700eb240b016,0xe01c03803807,0xe01c00c0700e,0xe01c0380480e,0x101c03807008,0xe00e0380700e,0xe01c0380180e,0xe01c0380700e,0x6801c0383400e,0xe01c0380700e,0x300600c0700e,0x300600c01803,0x3ea00600c01803,0x3006a80c5beb,0x300600c01803,0xe00803807003,0x401c03807004,0xe01c00000000,0xe01d0f80480e,0xe01c0380700e,0xe01cf300700e,0xe7aa0380700e,0x401c0100700e,0x700e,0xe01d0540700e,0xe01c0380700e,0x24606a089dd00e,0x350440d5f9835,0x2206a0d01a834,0x3f404408811022,0x3f5596b281a034,0xe01c0881a034,0xe01c01007004,0x200e,0xe01c0380700e,0xe942038073c6,0xe01c0380700e,0xe01c03807003,0xe0080380700e,0xe01c03807004,0xe7340380700e,0xe01c03a0b00e,0x300600000000,0x300600c01803,0x300600c01803,0x3542631fbbf6,0x300600c01803,0xe00801001803,0x960000704b,0x4b0000380480e,0x3f809601025800,0x80160265d809,0x3cd00a015f1008,0xe00600c01803,0xb01c00025800,0x40080100000e,0x2209612c1104b,0x400802c01803,0x36a01600805804,0x400600c01803,0x300601005804,0xe00e03802004,0x101c0000c800,0x1900001c0000e,0x53bb36402804,0x19cc005fd807,0x300601c03bcb,0x1900003801803,0x1cca007000,0x3f303201002004,0x10202606409819,0x400400c01903,0x401688a0580b,0x300600c01804,0x200801124004,0x18d7f401001804,0xb01614801803,0x40801c01c0700b,0xe01603aa300b,0x901001c0380b,0x100201c04009,0x3d6022045f5007,0xe0161480580b,0xb01c00005800,0x220440880000e,0x401602dfb022,0xb286fe80228d,0x30161880580b,0xb00402d89803,0x301600c0180b,0xb8140380400e,0xb01c02c07548,0x80100f404008,0x83bc0241e809,0x379c01402be3,0x300600c01803,0xe04403805803,0x4400007000,0x2207afd01103d,0x300600c11022,0xb00601001804,0x300600c02275,0x2aa01600805803,0x30170000180b,0xe01c02c01803,0xe01c0382680e,0xe0160380700e,0xea940383900b,0x3d801c0c4073cf,0xe01c0382680e,0x409a0380700e,0x80000200e,0xe01c1340004d,0x4000925fc04d,0x41201c03802000,0x1da00400a0398e,0x33b800c01c09,0x54900a00c01003,0xe00e038029df,0xd601d5eaac40f,0x700e01de480e,0x300601c00801,0x37a800c01803,0x200600c01bd9,0x20000038103f5,0x1c49807000,0x300600c82020,0x15a00601001804,0x300600c0215b,0x29a01704405803,0x300600801803,0xe01c00801803,0xea940380300e,0xe01c03807005,0x201c0080700e,0x3db01c05c07007,0xe01c0384180e,0xe01c08807022,0x440000200e,0xe00001007004,0x4000009fd883,0xb00402c02000,0x381c038072af,0x60040b401003,0x901304804006,0x700a021e2809,0x201c01c00801,0xe0020040100e,0x3d1004f4007001,0x67b808c11beb,0x2204401816802,0xe00403811022,0x400007000,0x2008ff8013f7,0x201600805804,0xb59b00001062,0x200600e0800b,0x801002004,0x400801002004,0x901c03807000,0xe0100380700e,0xe01c0040700e,0xe01c0380380e,0x301c00007000,0x400801002004,0xe01c03807004,0x6401c0383200e,0xe01c0380700e,0x40060380700e,0x400801002004,0x400801002004,0x2a231f0620b804,0x300600c01803,0x400800c01803,0x400800002004,0xe00001002004,0xe01c0240700e,0xe01c0380400e,0x701c00007000,0xe0060380700e,0x400800c0700e,0x400801002004,0x5801c03807004,0xe0b00380700e,0xe01c1600700e,0xe01c0380380e,0x301c03807003,0x400801002004,0x400801002004,0x700801002004,0x300601c01002,0x300600c01803,0x400801002003,0xe78203a0c80e,0x301c01c07058,0x40080100180e,0x400801002004,0x400801002004,0x732306803804,0x300600c01803,0x400800c01803,0x400800002004,0xe00001002004,0x1c0000700e,0xe01c0383900e,0x701c03807001,0xe0060380700e,0x400800c0700e,0xe00801002004,0x7201c0380700e,0xe01c1c80700e,0xe01c0380700e,0x40080100180e,0x400801002004,0x800801002004,0x300601404005,0x300600c01803,0x21c01c03807003,0xe0080380700e,0xe01ce5807004,0xe00e03807008,0xe01c00c0700e,0xe01c039e000e,0xe01c0380700e,0xe01c0380700e,0x80100380700e,0x700e01c04008,0x42784c01c02807,0x700e01d9e0b4,0x801002004007,0xe00e01c03807,0xe01c0380700e,0x401c0100200e,0xe72ae500700e,0xe01c0380400e,0x701c03807001,0xe01c13c0700e,0xe0160380700e,0xe01c0380700e,0xe01c0380700e,0x80100200400e,0x3400a01402805,0x80100d01a034,0x801002004008,0x500a01402808,0x47901c0380700e,0xe01c0380700e,0x380700e,0x101c03807000,0xe01c0380700e,0xe01c0380700e,0xe7000380700e,0xe01c0140700e,0x700e,0xe01c0380700e,0x500a01402baf,0x500a01614805,0x33d16b0ae15005,0x500a01402805,0x2d000a01402805,0xe00a01402805,0xe0060380700e,0xe01c0380700e,0x71a0380700e,0x4a201c03800000,0xe01c0380700e,0xe01c0380180e,0xe01c0380700e,0xe01c039bb80e,0xe01c03807009,0xe01c0380700e,0xb000000003a2,0x348580d125034,0x340680d01a01b,0x1b01606c05834,0x2d10680d21680b,0x1b0680d2172d2,0xe00e0380c805,0x501d48e68805,0x500e01c0280e,0x500ae4002004,0x500201c03805,0x300a01c6f001,0xe05c039de003,0x3200007000,0x500a0640cbf3,0x585201409805,0x500a06616005,0x3501001402808,0x3610680d219035,0x506a01402835,0x5866b5402805,0xe068038109f6,0x301c00c01834,0x347120d1c400e,0x360d00d002004,0x3476c37e8e426,0x3401c0d001803,0x340000380000e,0x680d00d01a000,0x340d10a8341f6,0x340100d01a034,0x500b0c804009,0x3406a0d41a834,0xe0680d01a834,0xe01c0380700e,0x3501c0d402004,0x501c0200701a,0xe0060380280e,0xe01c03807034,0x1c03807035,0xe0000d40000e,0x501c03807008,0x801c0381a00e,0x350000d01a835,0x43500a0d40001a,0x3500a0141a835,0x806a0d01a834,0x801602004034,0x39101002004008,0x600004008,0x800002001808,0x801002002808,0x800602004008,0x3f407a02004003,0x801602c1a034,0x801002000008,0x500a01400008,0x42d07a01402805,0x801602c1a034,0x801002004008,0x3400a01402805,0x80100d01a034,0x4f01002004008,0x800a01402805,0x350080101a84d,0x1a06a06804008,0x800a02002808,0x3506a0d001803,0x80101340404d,0xe0000381a80e,0x500a0001a800,0x350100d41a034,0x3406a0d439035,0x800a0201a81a,0x3586e0141a834,0x3406a01402835,0x2000a0d41a035,0x572400c01805,0x501c01c07005,0xe00a03abe559,0x500e01c03805,0x700a006af801,0x3bd00600c02807,0x500a008103f5,0x1c0b807005,0x50000b80000e,0x3586408217005,0x43800b0cc1a95c,0x50100140433e,0x500a0d16b805,0x506801402805,0xe0060380700e,0x501c02007034,0xe01c0380280e,0xe0680380700e,0xe06803827834,0x501c03807008,0x3401c0380700e,0xe0000380700e,0x350680001a000,0x80100201a834,0x100001a008,0x4f06802000008,0xe00a01402805,0x3506a07cfb80e,0x3571801002004,0x57d84e0d833393,0x30060d1db8e0,0x3501c0d407034,0x400803802004,0x3506aefc1abbe,0x42b0cc7dc33066,0x3501c0d01a066,0x350000380000e,0x3406a92c1a800,0x3406a0d41a835,0x350100d404034,0x43860a0d404835,0x358760d61d034,0x3400a0d402835,0x301002404035,0x80100201a003,0x301001404005,0x4f0680201a003,0x80100241a034,0x3406801402808,0xe0000381a00e,0x350680001a000,0x80100201a834,0x509e0d004034,0x801001402805,0xe01c0380700e,0xe0080380200e,0x301c0000738a,0xe0000380700e,0xe01c0040700e,0xe01c0380380e,0x4f01c00007000,0xe01c0380700e,0xe0120380704f,0xe01c0380700e,0xe01c13c0700e,0xb09e0380700e,0x348820d004834,0x340680d01a144,0x901602405834,0x4430120d01a00b,0xe01c71c1a034,0x401c0380700e,0xe70a0380200e,0xe01c01407000,0xe01c0380000e,0x701c00007000,0xe0060380700e,0xe01cee00700e,0xe0c40380700e,0xe01c0380280e,0xe01c0380700e,0xe01c03807007,0x500a0143100e,0x700a01403805,0x767e2da24447,0x500a01c02805,0x700a01c02805,0xe01c03807005,0x1c0000700e,0xe0000380d00e,0x1c01007004,0xe0020380700e,0xe01c01c0700e,0xe01c0380180e,0xe01c038073b4,0x1a01c0380d00e,0xe01c0380700e,0xe0340380700e,0x1a01c0380700e,0x44a06a0681a80b,0x350680d4a2835,0xb01202c1a834,0x3406912c05809,0x340691396d809,0x4008010021c8,0x400801002000,0xe00003800004,0x1c0380704d,0xe0020380700e,0xe01c01c0700e,0xe01c0380180e,0x400801002003,0xe00801002004,0xe01c1340700e,0xe01c0382680e,0x4d01c0380704d,0xe0060380700e,0x400800c0700e,0x400801002004,0x400801002004,0x301202c0480b,0x300600c01803,0x400801001803,0x4d01c02407004,0xe76603a2a80e,0x400800c07003,0x400801002004,0x400801002004,0x301264804c54,0x300600c01803,0xe01c03801803,0xe0080380700e,0xe01ce0c07004,0xe01c0380480e,0xe00e03807008,0xe01c0380100e,0xe01c0380700e,0x701c0381000e,0xe01c0380700e,0x25202d1580700e,0x700e01c03816,0x1602c05803946,0x700e01c03816,0x75b80580b457,0x4b00a01c03807,0x500c0380400e,0x501c01407002,0x4008f8804008,0x800a01404381,0x30071582584b,0x1c000073b0,0x509612c25805,0x7200a0680284b,0x500e00400807,0x50aadb802816,0x500b16002805,0x703201c03add,0x700001000007,0x700e00003804,0x700801c02007,0x700e01c03807,0x700e01dcd807,0x700eec403807,0x700e01c03800,0x1902606409800,0x1902606614813,0x1902606409819,0x700e20803807,0x700e01c03807,0x554a61562c007,0x45a0aa0582a816,0x1820ab780b016,0x300c0380b00e,0x601c00c07003,0x400805801016,0x39c3d946a13016,0x30060580f068,0x1c00007016,0x1050d01a03442a,0x1600a0580b068,0x100201c02a2d,0x1602c1542a807,0x50aa0580b055,0x38200600df1805,0x500c0380400e,0x501c01407002,0x50b602004008,0x801001402d2f,0x300715c0280b,0x1c000073b2,0x507a01402805,0x501601402805,0x54f117c02855,0x45a4a801402a79,0x500e01402805,0x700a00401001,0x500a13c02807,0x500a0140b005,0x550080102a805,0x901202403008,0x5501ce7804006,0xe0080100300e,0x20aa01802004,0x30060582684d,0x5501c01402816,0x4d0000380000e,0x4d00a01426800,0x7200a15402855,0x160aa1542a805,0x700e1542a81a,0x70040042a801,0x1060aa0582a816,0x550080102a82f,0x6673a7b6a6c27,0x1600600c0b061,0x400c0382a80e,0x600801007004,0x660cd0ac01055,0x5501c19883066,0x550000380000e,0x550aa9542a800,0x550aa1540b055,0x558b615402855,0x4661015583805,0x100e15403816,0x1600415400807,0x302c01402855,0x90120200b003,0x302c02c05808,0xe02c0380b003,0x301c00c01806,0x50040580300e,0xb00a01405805,0xe0000380b00e,0x1602c0000b000,0x50aa0582a816,0x1609e05802816,0x500201c00807,0xe01c03807005,0x401c0100700e,0xe01c0380100e,0x801c03807009,0xe0060380000e,0xe01c0000700e,0xe0000380000e,0xe01c03807002,0xe01c0380700e,0xe00203807005,0xe01c0380700e,0x1600a0080700e,0x18c000802a56,0x1602c05801001,0x10020140b016,0x2df00a05802805,0xe00205800802,0xe01c0380700e,0xb01c01007004,0xe0000380700e,0x1c02007000,0xe01c0380080e,0x301c03807000,0xe0160380700e,0xe01c0380700e,0xe0100380700e,0xe01c0380080e,0x801c0380700e,0x4630040200580b,0x46400400800801,0x1010d005bc65,0xb01602002801,0x1004b8405808,0xe01c03800802,0xe0000380700e,0xe01c20807000,0xe01c0380480e,0x401c00007008,0xe0000380200e,0xe01c00c0700e,0xe01c0380100e,0xe01c2080700e,0xe00a0380700e,0xe01c0380080e,0x501c0380700e,0x10040152c055,0x160aa0582a801,0x500200402855,0x25c40140b005,0x40080040b001,0x400800002004,0xe00001002004,0xe01c0240700e,0xe0000380400e,0x1c03807001,0xe0060380700e,0x400800c0700e,0xe00801002004,0x501c0380700e,0xe01c0040700e,0xe01c0380700e,0x40080100180e,0x400801002004,0x400801002004,0x500200402804,0x300600c01803,0xe01c00c01803,0x401c0380700e,0xe0040380200e,0xe01c02407000,0xe0000380000e,0x1c03807001,0xe0060380700e,0xe01c0080700e,0xe01c0380100e,0x901c03807002,0xe00a0380700e,0xe01c0040700e,0xe01c0380100e,0x201c03807002,0x200a02404805,0x4708dc00800801,0x1002015a08b8,0x50131bc02805,0x200200971809,0x600401801001,0x100a01402805,0x200200400801,0x200c00800001,0x500a01402806,0x100200400801,0x100200400c72,0xb98f11cd9c001,0x100201400b42,0x500200400801,0x500a01402801,0x100200404805,0x100200400801,0xc800200400c77,0xe00403800801,0x501c02407002,0xe0040380080e,0x900a00807002,0x10031c402809,0x3431751ea3a336,0x500a00400805,0x2e401201404c75,0x300231400c76,0x48901c02007003,0xe01603a9100b,0x40060200400b,0x901202001804,0x3a500a0162b008,0xe0160380184b,0x9600007000,0x4b09602c01803,0x4b00600c0181b,0xb00600c0180b,0x3006dac05802,0xb00600c01803,0x300600c01803,0x4d29140380380e,0x37401cc9007524,0x400800c03807,0x53dd36802803,0x1300201c03813,0x303201c71001,0xe0000640000e,0x300600007329,0x1303204c0cc2c,0x300600c84107,0x49801600c01019,0x300600c05a23,0x300600c01803,0x332721401802,0x527d402c08803,0xe00e039bd052,0xb01d52c05c97,0x800e01c0580e,0x48b00e02004809,0x774600402801,0xb7ec02c05807,0xe00002c0000e,0xb0160000700b,0x1101602c0d80b,0x351e00c0580b,0xb01602ca3c85,0x31500600c05862,0x301602c0100b,0x300600c01803,0xb0000380400e,0x1c02407000,0x991a02000008,0x801002c04d30,0xb74c01402c57,0x1c00c01803,0xe0160380000b,0x3d85a02c1e800,0x300606c0580b,0x300600c05803,0x34f402c01803,0x300600c01803,0x2ab01600805803,0x30172380180b,0xe01c02c01803,0xe6f80381880e,0xe01c0380700e,0xe01002c0700b,0xb01ce9c0754f,0xe01c0382b00e,0xe01c0382b00e,0xac00007000,0xe06203807056,0x33b000e4200e,0x4965cd2340700e,0x300076401002,0x300600c00003,0x54e00a00c01803,0xe00e038029ef,0x101c00010000,0x700001c0000e,0x3a400358000c99,0x300600803807,0x1c08217003,0xe24e03800020,0x300642410000,0x300600c01003,0x300600c01803,0x353602e4f00b,0x300400c01ae5,0xe00400c01803,0x37e01c05c0700e,0xe00a03aa780e,0xe01c0380700e,0xe00e00807002,0x1b01c00807006,0xe01c0380e00e,0xe0000700000e,0x1701c0000700e,0x200721c0700e,0x201600a45803,0x49901c0395800b,0x600c00002,0x2d05afac01023,0x80120240437f,0xe00e00400807,0x100200807002,0x275a0380080e,0x27ee018033ae,0xe0380700d81b,0x1c00007002,0x2300401800002,0x300400e44006,0x6200402c0100b,0xb016b9e47002,0xe00400c01c9d,0xe01c0380700e,0x301c01007004,0xe0120380700e,0xe01c0200700e,0xe0000380000e,0x301c00007007,0xe0000380700e,0xe01c00c0700e,0xe01c0380180e,0x2901c03807029,0xe0520380700e,0xe01c01c0700e,0xe01c0380180e,0x300600c01803,0x300600c01803,0x200e00c01803,0x300600c03802,0x300600c01803,0xe0060380180e,0x2901ce60074a3,0xe0060380380e,0x300600c01803,0x300600c01803,0x4a400e00c01803,0x300600c03995,0x300600c01803,0xe01c0380700e,0xe0080380200e,0x1c03807003,0xe0100380000e,0xe01c0040700e,0xe0000380380e,0x1c03807003,0xe01c0380700e,0xe01c03807003,0x501c0380400e,0xe01c0380700e,0x301c03807003,0x300600c01803,0x300600c01803,0x501001404003,0x300600c01803,0x300600c01803,0xe01c0380700e,0xe0000380000e,0x901c03807003,0xe0100380700e,0xe01c0040700e,0xe0000380380e,0x1c01007004,0xe01c0380700e,0xe01c03807003,0x6501c0383280e,0xe01c0380700e,0x301c03807003,0x300600c01803,0x300600c01803,0x2a332d29a52803,0x300600c01803,0x400800c01803,0x400800002004,0xe00001002004,0xe01c0240700e,0xe01c0380400e,0x701c03807001,0xe0060380000e,0x40080000700e,0x400801002004,0x6601c03807004,0xe0cc0380700e,0xe01c1980700e,0xe01c0383300e,0x301c03807003,0x400801002004,0x400801002004,0x19795129c02004,0x300600c01aa4,0x400600c01803,0x4aa01c01002004,0xe956039cb80e,0x301c00c073a1,0x400801002004,0x400801002004,0x1989592a402004,0x300600c01aa5,0xe00600c01803,0xe01c0380700e,0x301c01007004,0xe0120380000e,0xe01c0000700e,0xe01c0380080e,0x301c00007007,0xe0000380700e,0xe01c00c0700e,0xe01c0380180e,0x5601c03807009,0xe0ac0380700e,0xe01c1580700e,0xe01c0380180e,0x300600c01803,0x300600c01803,0x901600c01803,0x300600c0480b,0x300600c01803,0xe00603801803,0x5601c02407003,0xe74003a5700e,0x300600c07003,0x300600c01803,0x300600c01803,0x301266404cad,0x300600c01803,0xe00600c01803,0xe01c0380700e,0x301c01007004,0xe0120380700e,0x1c0200700e,0xe01c0380080e,0x301c00007000,0xe0000380700e,0x301c0380700e,0xe01c0380700e,0xe00203807005,0x301c0380700e,0x30060380700e,0x300600c01803,0x300600c01803,0x300a00400805,0x300600c01803,0x701c01c01803,0xe00e00003800,0xb00001d99007,0x801002c0580b,0x700e01c04008,0xb01602c05807,0x700ea4403807,0x700e01c03808,0x300e00c03807,0x8010021b8807,0x700e01c03808,0x70a40342900d,0x801001c03807,0x700e01c04008,0x1003804007,0x300002007008,0x801000c01803,0x500a01404008,0x300600c01805,0x350200c04003,0x800e02001803,0x701000404001,0x300600c04003,0x300600c01803,0x300600c01803,0x301002004008,0x300600c01803,0x33003201401803,0x4b65412df1005,0x700e02002c58,0x101144265805,0x500e01c02801,0x500e01002004,0x700a00673801,0x300600c01807,0x597402002005,0x801001402cbc,0x300600c02004,0x400a01002003,0x300801402004,0x300601402804,0x801002001803,0x300602005808,0x801002001803,0x500a01402808,0x300600c01803,0x400600c01808,0x300600c02003,0x800a02004004,0x300600c04008,0x800600c01803,0x300601001803,0x300601001808,0x300600c01803,0x801002004003,0x300600c04003,0x33100401401803,0x4b25012e2b005,0x800600c01805,0x57fab401403807,0x700a02002808,0x700200403807,0x300600c01803,0x3006dc001805,0x300800c01805,0x300600c01804,0x300a02002808,0x300a00c01803,0x4b00a00c01803,0xe0960002580e,0x40080100004b,0x4b09612c25804,0x309612c2584b,0x800800c01803,0x800801002004,0x101000404007,0x300600c03808,0x300600c01803,0x800801002004,0x400801002004,0x400801002004,0x301002004008,0x300600c01803,0x800600c01803,0x801002004008,0x400801004008,0x500a01002004,0x300600c02805,0x400801002003,0x8010d9c02008,0x300600c04008,0x800800c01803,0x801002004004,0x400600c01803,0x400801002004,0x300801002004,0xe7be00c01803,0x5301ccbc00053,0x300600c01800,0x4590a602404c31,0x300614c85053,0x301200c01803,0x300600c02003,0x796e01001803,0x3690024bc00cc0,0x400600c01807,0x300600c02003,0x301200c01803,0x300600c01803,0x300600c01803,0x301266804cbd,0x300600c01803,0x801c02001803,0x1003804000,0x800801002004,0x500a02004008,0x300600c02805,0x400801002003,0x400801002004,0x800e02002004,0x701000404001,0x300600c01803,0x400800c01803,0x400801002004,0x400801002004,0x801002002004,0x300600c01808,0x300600c01803,0xa03802803,0x3f900001407005,0x500a1a831863,0x500a01c02805,0x6a04a09641807,0x400a01c03807,0x500201402805,0x400a01c03804,0x500e01c02005,0x300a00c02805,0x500a015b6005,0x700e01402805,0x2500e01c02805,0x500e18c12863,0x500e01402805,0x500e01402805,0x801c02002807,0x1003804000,0x800801002004,0x500e02004008,0x300600c03805,0x400801002003,0x400801002004,0x800e01c02004,0x700e00404001,0x300600c01803,0x400800c01803,0x400801002004,0x400801002004,0x700801002004,0x700e02004007,0x300600c01803,0x300600c01803,0xe00012c0700e,0xe01c0002580e,0xe0960380704b,0x4b0960382580b,0x11901c12c2580e,0x4b01c12c0704b,0x40960380700e,0x1f00012c0004b,0x101601c05804,0xb00e02c0080b,0x301600c0580b,0x901212db300b,0x1f98407c04809,0x2103e0840f948,0x90160240581f,0x90160240580b,0x1c904208661aec,0x700001c07007,0x30060000380e,0x1f80950c801803,0x700e01c0384a,0x300600c01803,0x700e01c01807,0x800e01c03809,0x700600c01803,0x300600c01803,0x300600c01803,0x300600c01803,0x300e01c03807,0x300600c01803,0x700e01c01803,0x120a4149fd007,0x700e01c03807,0x500e85803a13,0xd90a01409012,0x500e01c0900d,0x400e01003807,0x700801c03807,0x700e02403807,0x700e01c03807,0x700801c03807,0x500801c03807,0x5201a0152e052,0x1a000e01c2900d,0x700e01c03807,0x2ed00a03402b17,0x5016cac05be3,0x1f900a01502819,0x700601402c5a,0x55300b37003808,0x800a01c02807,0x53100b35404008,0x301002002805,0x300600c01803,0x300800c02003,0x30060113d805,0x300601401803,0x100e01c02803,0x500e59000805,0x500a01402803,0x500600c0199d,0x32c10e01c01803,0x4518a021c43807,0x39f03274c0cc52,0x500e43003819,0x700e01c03807,0x800a01c02807,0x702801c03807,0x499697e5d364,0x700e0b402001,0x700e01c03807,0x2f09aa01ccf007,0x19e00201002007,0x39b6010d0001,0x739401ceb003,0x300601c03807,0x1fa0930cc01803,0x700e01c03849,0x300600c03929,0x700601c01803,0x300601c03807,0x300601001804,0x300600c02003,0x700600c01803,0x300600c01803,0x700600c02003,0x300600c02003,0x700e00c01803,0x300e6ec03807,0x700600c01803,0x700401803803,0x47100200800807,0x1900206400801,0x700a01c00801,0x100e00403808,0x36500e08c03b5c,0x4cb00e00400801,0x100e01000804,0x500201c00801,0x734000400af1,0x100600e70001,0x700001c07007,0x40080000380e,0x1903201402004,0x100201c03805,0x300600c03819,0x700800402003,0x700e02403807,0x400801004007,0x300600c01803,0x400800c01803,0x400801002004,0x400801000804,0x700e01002004,0x300e68000801,0x300600c01803,0x700600c01803,0x500a01c03807,0x100200402805,0x400801002001,0x700600c01803,0x400801c03807,0x35b00801c02004,0x100600c01803,0x400800400801,0x300600c02004,0x300800402003,0x400800c01803,0x201cf9002004,0x403992800,0x500600c01803,0x1004014fd802,0x300600c01001,0x500600401803,0x944802674008,0x300800c04005,0x400600c01803,0x300800c01803,0x300600c01804,0x300698001803,0x300200c01803,0x300600c01803,0x500200402803,0x300600c01803,0xe00e00c01803,0x701c01c00007,0x400801002000,0x70f47f03d434,0x721c01c03807,0x400600c01803,0x400801002004,0x700e01c02004,0x800e01c03809,0x300601002004,0x300600c01803,0x400801002003,0x400801002004,0x400801002004,0x1a100e01c03807,0x300600c01807,0x300600c01803,0x16039f4003,0x3fc00002c07322,0xb6400a805bfd,0x201002c05808,0xb90c02c00801,0x100200405815,0x2610080a803808,0x499202004004,0x2a00200400801,0x302b3b275004,0x86bcd7401815,0x801098415008,0x100200400cc9,0x159e80a80a82a,0x1002020150bb,0x802b3c004005,0x150033c57a2f3,0x3203807001,0xe0000640700e,0x1901c0380c80e,0xe00a0380c80e,0x49f01c06407001,0xe03206407019,0x4fc0100140700e,0x800a02515009,0x100000402019,0x4f99ee01017800,0x35800606001818,0x54c40bc02b59,0x100200400819,0x2f0300bc0c02f,0x500a00400805,0x19fabd402818,0x200c00800818,0x18e400401006,0x175200401001,0x800e01404001,0x2d00200400801,0x2304741402001,0x100201402b56,0x100200400801,0x568942816801,0x100a00400801,0x1a400200404805,0x3e900205000d0f,0xe6420000100e,0x2d004ff800002,0x501202402802,0x48800400400802,0x10020080a002,0x901201002801,0x4cb00801403809,0x100200400804,0x14a0d40c0202d,0x3576aa00c0a003,0x901202404805,0x100200665805,0x2da1605016801,0x50c00ad1416814,0x500a69000801,0x2f601201404d0d,0x3ea00205000d0e,0x6884c02c0680b,0x21842e8503458e,0x701a04408868,0xd00603401807,0x300e00d43a86,0x701002404808,0x520a401c00801,0xd0080340200d,0x520220442900d,0xd04aa980a9a5,0x31800600c0180d,0x1a5a2d4558c80d,0x6028019f5aa6,0xca0d11d239c6e,0x230461a1d5068,0x701002404808,0x50502801c00801,0x1400600401d06,0x302800c00801,0x50ba140501682d,0x40280100a004,0x51505a08c1182d,0x2a704aa9cd3516,0x1434c0540a014,0x400805001803,0x701c01c02004,0xe03803800,0x701001402808,0x700a01c03807,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x100e01c03804,0x401001c03807,0x300600c02004,0x300600c01803,0x800e01c03807,0x300600c01807,0x300600c01803,0x400801002003,0x4b01c03802004,0x9603807000,0xe01c12c0700e,0x4b01c12c0704b,0x40060380180e,0x400800002004,0x400801000004,0x400801002004,0x400801002004,0x800801002004,0x101000404007,0x300600c03808,0x300600c01803,0x801002004008,0x300600c01805,0x300600c01803,0x400801002003,0xe00001c0700e,0x1901c0000380e,0x701c0380c80e,0x301c01c0700e,0x40080100180e,0x801002000,0x400801002004,0x400801002004,0x700801002004,0x700e02403807,0x400801004007,0x300600c01803,0x700e00c01803,0x300e6a003807,0x300600c01803,0xb00600c01803,0xe00e02c0580b,0x700001c00007,0xe8800380e,0x701002004008,0xb01601c03807,0x700e01c0580b,0x29500e01003804,0x800801d4b007,0x700e02004008,0xd00e01403807,0x700e03408811,0x700e01c03808,0x700e01d8d007,0x801001c03807,0x700e01c04008,0x59000e02c03807,0xb00e8680380b,0x700e02c0580b,0x400e01029007,0x700e01c04008,0x5200e01403807,0x5200e0200380d,0x300e01c03a91,0x101002006803,0x700e01c04008,0x500201c03807,0x1101a01c02801,0x809a02029011,0x84360200584d,0x45401202c04808,0xb01202c04809,0x800814802008,0x801002004808,0x801a14802852,0x852e02404008,0xd00600c04005,0x800a02004808,0x100e01c04808,0xd00e01400805,0xb01602408809,0x701c01c0580b,0xe00e00003800,0x800001d0e007,0x100e02004008,0xb01602c03801,0x400e01c0380b,0x800801d48807,0x700e02004008,0xd00e01400801,0x100214808811,0x700e01c03801,0x300e00c03807,0x10100058d007,0x800e01c00801,0x100e02004008,0x58f0cd09c00807,0x6643a8650a866,0x110172a408ca7,0x40a402c0880b,0x29352414802052,0x520a49b429004,0x5202204408852,0x26550040d4811,0x702200c01811,0x400804403811,0x1163c01002007,0x2a83534ae94b1f,0x801202008808,0x4608cc2408809,0x700201c08807,0x1102201408801,0xbb2201c05807,0xb01601d0f007,0xd00601c0580b,0x1101a01403803,0x70a40440880d,0x700e01c03808,0x1100600c03807,0x7010c6808807,0x801002003807,0x700e02000808,0x700201c00807,0x5601002c04007,0xb01087c0400b,0xb01202656809,0xd00602005809,0x901a01406803,0x801002029009,0x1100600c04005,0x5010c7404808,0x801002004008,0x100e02404009,0xb01002000807,0x800e02c0580b,0x800e02004008,0x500a02004008,0xb00a01400801,0x800e02c0580b,0x801002003808,0x100343002808,0xbca5345402805,0x800200400b46,0x800ec4402808,0x700e01c04007,0x501002004008,0x600400402801,0x700e01c03002,0x100201c03807,0x100200400801,0x600400400801,0x700e01c03002,0x100200400807,0x51600200400801,0x7002d1c5ed2b,0x31200201c00801,0x700e01c03807,0x100200400b1b,0x100200400801,0xb01602c00801,0x100380400b,0x800002007008,0x100a02004008,0xb01602c02801,0x40100200400b,0x800802145008,0x4d300a02004008,0xd00a01400801,0x100203408811,0x300201c04001,0x800e02001801,0x301000c04007,0x10020218d008,0x801002000801,0x55f002004008,0xc7fe00402801,0x701c01c0600d,0xe00e00003800,0x500001d05807,0x700e01404809,0x48c00e01c0380c,0x700e03008811,0x751201c02007,0x501202402804,0x14a00e01c03807,0xd02204406807,0x300e01c03807,0x700e00c03803,0x700e01c03801,0x300e00c03807,0x900e01d8d007,0x700e01c03807,0x701201404805,0x1cb00e01c03807,0x801602c0580b,0xe0100000400e,0x801002000008,0x100a02005808,0xb01602c02801,0x401001c0400b,0x800802148808,0x84c602004008,0xd00a00400805,0x100214806852,0x400201c04001,0x800e02002001,0x301000c04008,0x100202187808,0x801002000801,0x500201404008,0xe01704c07001,0x801c0380580b,0x801c03804000,0xe01c0000421c,0x801c03804008,0xe00201407008,0xb94003802805,0x801002c0580e,0x850402002008,0x801002004004,0x19a801404264,0x52ea2e01402801,0xe01c039a40be,0x100000403808,0x801001c04000,0x800602001808,0x10020040430d,0x801002004001,0x100a00402808,0x800801002004,0xe0100000400e,0xb01002000008,0x100a02004008,0x300600c02801,0x400801002003,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x701001002004,0x800200400801,0x300600c01807,0x800600c01803,0x800200400801,0x300600c01803,0x300600c01803,0x500a81801005,0xb25402e2b9fd,0x300600c01803,0x300600d40005,0x300600c01803,0x300600c01803,0x55b00a01c03808,0x500200404581,0x100a01c03807,0x700e01400d61,0x53200a02001805,0x501001404533,0x300600c02805,0x300a00c01805,0x300a00c01803,0xe01000c01803,0x801c02000008,0x801002004000,0x500a0140400b,0x300600c01805,0x300800c01803,0x28101000c01804,0x300600c02003,0x300600c01803,0x300600c01803,0x800600c01803,0x101000404007,0x301000c03808,0x801001404008,0x300600c01808,0x300602001803,0x300600c01803,0x801002004003,0x501002004008,0x300601402805,0x300600c01803,0x301000c01803,0x300600c01803,0x300600c01803,0x300600c01803,0x301002004008,0x8010c3001808,0x301000c04008,0x40000600c01803,0x501002c0a00b,0x500a01404005,0x47500b1bc02805,0x500a01402805,0x801608c05c8e,0x800a01402805,0x500a01402805,0x500a01402d0d,0x802808c11814,0x700a02002807,0x500a01402805,0x501002004009,0x500a01402805,0x300a00c02803,0xe01000c01803,0x801c02000008,0xb01002004000,0x701002005808,0x300601c02805,0x300600c01803,0x400600c01804,0x300600c01803,0x300600c01803,0x300600c01803,0x700600c01803,0x101000404007,0x300600c03807,0x300600c01803,0x800a02003807,0x300601c03808,0x300600c01803,0x300600c01803,0x800600c01803,0x500e0200580b,0x300600c03805,0x300600c01803,0x300600c01803,0x500e00c01803,0x300600c03808,0x300600c01803,0x800600c01803,0xe0100000400e,0x801002000008,0x500a02005808,0x300600c02805,0x400600c01803,0x28101000c01803,0x300600c02003,0x301000c01803,0x300600c01803,0x300600c01803,0x101001c04003,0x300e02000808,0x400601001803,0x501002001803,0x300602004008,0x300600c01803,0x301c00c01803,0x801c0380180e,0x1003807000,0xe01c0200700e,0x501c01407008,0x301c00c0180e,0x400600c01803,0x300800c01803,0x300600c01803,0x300600c01803,0xe01c00c01803,0x101001c0400e,0x300e02000808,0x600001803,0x501002001803,0x300602004008,0x300600c01803,0x400800c01803,0x801c02002004,0x1003804000,0x801602004008,0x500a0200400b,0x300600c02805,0x400801002003,0x800801002004,0x400801002004,0x800801002004,0x40080100226e,0x400801002004,0x800801002004,0x101000404007,0x300600c03808,0x300600c01803,0x800a02004008,0x300601404008,0x300600c01803,0x300600c01803,0x800801002004,0x58b60200580b,0x300600c05805,0x400801002003,0x40080100226e,0x400801002004,0x300a02002808,0x300600c01803,0x300600c01803,0x1003804003,0x800002007008,0x801602004008,0x300a00400805,0x300600c01803,0x300600c02003,0x300600c01804,0x300600c01803,0x300600c01803,0x701000c01803,0x800200400801,0x300600c01807,0x800600c01803,0x800200400801,0x300600c01803,0x300600c01803,0xe0060380180e,0xa01c0380500e,0xe0000280700e,0xa01c0000500e,0xe0060380500e,0x300600c01803,0x300600c01803,0x400600c01804,0x300600c01803,0xe01c00c01803,0x90120240480e,0x300600c049b1,0x701200c01803,0x900202400809,0x600c01807,0x300600c00003,0x300600c01803,0x987802401803,0xe01202404809,0x901c02400009,0x7e2201fa2e000,0x300600c01803,0x300600c01803,0x300800c01803,0x300601001803,0x300600c01803,0x900600c01803,0x936402404809,0x300600c01803,0x101201c04803,0x300e02400809,0x400601001803,0x300600c01803,0x300600c01803,0x90120261e805,0xe0120ac02809,0x901c02400009,0x700a01403800,0x300600c01803,0x300600c01803,0x300600c01803,0x400600c01804,0x300600c01803,0x300600c01803,0x900a01c03803,0x300e01cd9805,0x300600c01803,0x500e01c01803,0x700e00402801,0x300600c01803,0x300600c01803,0xe01603801803,0xe00a0380700b,0x501c0380280e,0xa03807000,0xe00a0380080e,0x500a02c0700b,0x500a02402805,0x900a01002805,0x100201402005,0x34917f4d28c005,0x100a0380700e,0x500a00400801,0x700a01402805,0x500000400001,0x300a01402807,0x501201401805,0x280200402801,0x500a01401063,0xe00a01404805,0x501c01400005,0x500200402800,0x50040940148f,0x501201402805,0x500801402805,0x100a01002807,0x250c609402801,0x500200400863,0x500200400805,0x500a01402801,0x100e01402805,0x400801400804,0x500a01403805,0x900a00c02803,0x40200201400805,0x500a1a412825,0x501c01402805,0xa03802800,0x49000e01402807,0x500a1a413026,0x500a01402805,0x400a89c02804,0x2500e01402807,0x300a09413026,0x500601402805,0x500a01403801,0x500a01403805,0x700e01402805,0x700601401805,0x700e01c03807,0x500e01c02807,0x500409401403,0xe00a01402805,0x501c01400005,0x500200402800,0x500409801491,0x500a01402805,0x501201402005,0x500200402804,0x104a09813025,0x100201400801,0x500a01400801,0x501201402805,0x300200c00807,0x500a01403805,0x700a00c02803,0x400201400805,0xe01c01002004,0xe0340380701a,0xe01c0000d00e,0xe0340380001a,0x301c00c0701a,0x400801002004,0x801002004,0x400001002004,0x400801002004,0x400801002004,0x901202695009,0x300600c01809,0x900e02401803,0x701200404801,0x300600c01803,0x300600c01803,0x520a501001803,0x50120240288b,0x700001c07007,0x1e900e03803800,0x700e01c00007,0x8b01a03649007,0x700a02404805,0x29100e01003807,0x700e01c02007,0x5201a01ca5807,0x700e01c2900d,0x400e00403804,0x700e02403807,0x900a02402807,0x700e01c03807,0x700601c01807,0x700e01c03a98,0x500801002004,0xe01201404809,0x901c02400009,0x700a01403800,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x700801002004,0x700e01402807,0x300600c01803,0x100a01c03803,0x300e01c00805,0x300600c01803,0x300600c01803,0x300600c01803,0x4490f002404c36,0xe3c60003c00e,0x1110f117400078,0x300724c01878,0x300600c01803,0x400600c01803,0x2814fe00c01803,0x300600c02003,0x300600c01803,0x300600c01803,0x300601001803,0x1aa0134a002003,0x300600c01809,0x53e00f4e004803,0x7452004df001,0x53c00600c04803,0x400600c01803,0x901201002004,0x901c02404809,0x1203804800,0x30f64483dc5e,0x400800c01803,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x400801002003,0x301202404809,0x300600c01803,0x900202403809,0x300601c04801,0x300600c01803,0x300600c01803,0xe0160380580e,0x500a03804805,0x700001c0700e,0x743801c0700e,0x700e03807000,0xe00e01c0700e,0x900a02c0700b,0x700e01c02809,0x400e7a803804,0x14c00e01c03807,0x34a1815028c807,0x700001c03807,0x700e00003801,0x500e01c03809,0xe01c02402809,0x300e01c0380e,0x744201c01807,0x700e01ea0807,0xe0160380580e,0xb0160380480b,0xe00002c0700e,0xb01c0000580e,0xe0164680700b,0xb01c0380580e,0xb0160240480b,0x1e40160100580b,0x14d0433600200b,0x2104208410821,0xb0000240180b,0x901600004803,0x901202c0480b,0x70160240480b,0xb00202c0080b,0x54301c03807007,0x4d01c73010821,0x901c0382680e,0x4d01c03826c3e,0x40120100704d,0x4d0080380004d,0x4d09a03826800,0x4d01c1348d80e,0x4d9760242680e,0x9a02404809,0x90001340204d,0x4e29c13a6c804,0xe09c0c427031,0x90120240700e,0x9012024da009,0x900e02404809,0x701200404801,0x9006026a3809,0x31a9202404803,0xe00c038e6831,0x900a03807006,0xe00a0140700e,0x131e40480e,0x50000140700e,0x501c0140280e,0x601c01807007,0x501202404805,0x401331804b33,0x700802404809,0x54da3401c02805,0xe01c039a58c1,0x700a01403807,0x50134bc02807,0x500001c04809,0xe00402801,0x9006026a6009,0x500e02404803,0xe06203802807,0x90120380700b,0xe0120240700e,0x1200c0480e,0x90000240700e,0x11c01c1580580e,0xb01c0c40700b,0x901202404809,0x901201004cc7,0x14f06336802009,0x310620c418831,0x90120380700e,0x9a6002404809,0x701202404809,0x900202400809,0x301200004807,0x54e00002401809,0x400873818831,0x901201402004,0xe03803805,0x700001c07007,0x11300e1b803807,0x300600c03807,0x400801002003,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x701201c03807,0x700e01c03801,0x735601c04807,0x300600c01807,0x300601002004,0x300600c01803,0x300600c01803,0x400600c01803,0x986e01002004,0x1d40dc01c37009,0x300600c01807,0x400801002004,0x400801002004,0x1ab01201c02004,0x300600c01807,0x40b00600c01803,0x900a21c16887,0x910e01404809,0x1314c0480e,0x900002407009,0x700a01403800,0x510e05043c98,0x501202404cbc,0x500802688009,0x500e01002801,0x1405a05003805,0x700e01c0382d,0x900a01403809,0x9a6201403807,0x900e02404805,0x500201402004,0x900801c00809,0x301200c04d52,0x700a01c04809,0x725810803805,0xcc0051b235c6a,0x1400e081d4002,0x5072a201c03962,0x34cab800c67803,0x700a01c03807,0x700e01c03807,0x700ebfa99007,0x500e02002807,0x700200c00803,0x3ab601c03823,0x200c01c00803,0x100401c00807,0x100400400c76,0x72c60b403820,0x100743800807,0x700ed36ae803,0x700e02002807,0x100200403807,0x75fe01400807,0x137a00403801,0x100200400801,0x300756c00807,0x300600c01801,0x700a08001005,0xe00e0000380e,0x100201c00007,0x300600c01807,0x300600c01803,0x300601001803,0x300600c02003,0x300600c01803,0x700600c01803,0x800e02403807,0x100201c03807,0x300600c01807,0x100600c01803,0x300600c01803,0x401803]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7_2 : List (List Nat) := [[w214,w265,w297,w356,w360,w408],[w214,w265,w297,w356,w360,w411],[w214,w265,w297,0xff000f00ff000f00,w360,w406],[w214,w265,w297,w357,w360,w406],[w214,w265,w297,w358,w360,w406],[w214,w265,w297,w359,w360,w406],[w214,w265,w297,w359,w406],[w214,w265,w297,0xff00f000ff00f000,w360,w406],[w214,w265,w297,w360,0xff00ffaaff00ffaa,w406],[w214,w265,w297,w360,0xff00ffccff00ffcc,w406],[w214,w265,w297,w360,0xff00fff0ff00fff0,w406],[w214,w265,w297,w360,w362,w406],[w214,w265,w297,w360,w365,w406],[w214,w265,w297,w360,w366,w406],[w214,w265,w297,w360,w368,w406],[w214,w265,w297,w360,0xff22ff22ff22ff22,w406],[w214,w265,w297,w360,w370,w406],[w214,w265,w297,w360,w371],[w214,w265,w297,w360,w371,w406],[w214,w265,w297,w360,0xff33ff00ff33ff00,w406],[w214,w265,w297,w360,w374,w406],[w214,w265,w297,w360,w382,w406],[w214,w265,w297,w360,w386,w406],[w214,w265,w297,w360,w387,w406],[w214,w265,w297,w360,w390,w406],[w214,w265,w297,w360,w393,w401,w406],[w214,w265,w297,w360,w393,w406],[w214,w265,w297,w360,w398,w406],[w214,w265,w297,w360,w400,w406],[w214,w265,w297,w360,w401,w406],[w214,w265,w297,w360,w401,w406,w408],[w214,w265,w297,w360,w407],[w214,w265,w300,w360,w406],[w214,w294,w297,w354,w360,w406],[w214,w297,w354,w360,w406],[w265,w285,w297,w341,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_2 : LevelN true n26_T 7 n26_d7_2 :=
  levelStep_fast (nl := 1281) (nx := n26_x6) (hintWords 2048 5 [0x43800600c01803,0x4008c100ff040,0x1140801182312b,0x300600c01846,0x300600c01803,0x300600d38803,0x300600c01803,0x300600c01803,0x55c08c00c01803,0x1acaba118231bc,0x300600c01846,0x300600c01803,0x300600ce8803,0x100600c01803,0x300600ce8003,0x500a01402803,0x100e01c03807,0x300600400801,0x300600c01803,0x300600c01803,0x300600c01803,0x300600c01803,0x100e01c03807,0x300600400801,0x300600c01803,0x33a400c03803,0x300600c01801,0x800a01404003,0x700001c07007,0x700e0000380e,0x300e01c03805,0x300600c01803,0x300600c01803,0x400600c01804,0x300600c01803,0x300600c01803,0x700201c03807,0x700e01c03808,0x300e02003807,0x300600c01803,0x300600c01803,0x300600c01803,0x300600c01803,0x43900600c01803,0xe00e1fcff87f,0x701c01c00007,0x700e01c03800,0x300600c01803,0x300600c01803,0x300600c02003,0x300600c01804,0x300600c01803,0x700e00c01803,0x701001c04807,0x700e01c03807,0x300600c01803,0x300600c01803,0x300601001804,0x300600c01803,0x301c00c07003,0xe0040380100e,0xe01c0000380e,0x701c03800007,0x301c01c0700e,0x300600c0180e,0x400600c01803,0x300800c01803,0x300600c01803,0x700600c01803,0x800e02403807,0x56200e01c03807,0x300601c03807,0xe01c03801803,0x300000c01803,0x300600c01800,0x400600c01803,0x6c87401002004,0x701c01c36200,0xe03803800,0x70d801c03807,0x300601c03915,0x400801001803,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x900e01c03804,0x700e01c04007,0x1ad00f59003807,0x300600c03807,0x300801002003,0x300600c01803,0x300600c01803,0x300600c01803,0x43b00801002004,0x6c00e1b10086c,0x300600c0391d,0x400801002003,0x400801002004,0x56300e01002004,0x300600c039b5,0x300600c01803,0x500600c01803,0xe00e01404809,0x701c01c00007,0x700e01c03800,0x300600c01803,0x300600c01803,0x300600c02003,0x300600c01804,0x300600c01803,0x900e01c03803,0x700e01c00807,0x700e01c04807,0x300600c01803,0x300600c01803,0x300600c01803,0x300600c01803,0x301c00c07003,0xe00a0380280e,0x101c0380080e,0xe0000040700e,0x301c0000080e,0x300600c07003,0x300600c01803,0x300600c01803,0x300601001803,0x300600c02003,0x100200400803,0x101000402801,0x500200400801,0xe00600c01803,0x300600c0700e,0x300600c01803,0x300000c00003,0x300600c01803,0x100a01402805,0xe00200400801,0x101c00400001,0x300600c01800,0x300600c01803,0x300600c01803,0x300800c01803,0x300601001803,0x100200401803,0x100202000801,0x300a00400801,0x300600c01803,0x300600c01803,0x300600c01803,0x300601001804,0x800600c01803,0x100202002805,0x101600400801,0xe0020000080e,0x300600c00001,0x300600c01803,0x300600c01803,0x400600c01803,0x300800c01803,0x800200c01803,0x100200400801,0x100200400808,0x300600c03801,0x300600c01803,0x300600c01803,0x300600c01803,0x300600c01803,0xe00c0380300e,0xe01c01407005,0xe00203807001,0xe01c0000080e,0xe00c03800001,0x500a01402806,0x100200670801,0x40033a400801,0x51b00800400801,0x1002d3861566,0x100a00400801,0x100200000807,0x500a01400001,0xe01cc0002805,0x10020040080e,0x1aca004008c6,0x100200c00803,0x500c00803002,0x100201402805,0x101c00400801,0x203800800,0x500c00803002,0x4e200201402805,0x100200400801,0x100201000cf3,0x1505405402001,0x10020040082a,0x100e00402801,0x400200400804,0x500a01402805,0x100200400b01,0x56700200400801,0x100600401801,0xb02a02e06001,0x201002c05808,0xe8c202c00801,0xb01c3840000b,0x1001726a4d800,0x26a02a02005891,0x100338e6e808,0x159d93ac0a952,0x402a4cc99004,0x150215a808015,0x50020040434f,0x800604003808,0x801000d7d808,0x5565f602004010,0x302000400803,0x100355800801,0x100200400810,0x600401801001,0x100a01402805,0x200200400801,0x100000407001,0x60040000080e,0x500a01403002,0x100339000805,0x19de00400801,0x400200400804,0x102a04008015,0x500200400801,0x100600403801,0x500a00c00801,0x100200402805,0x1002006af001,0x30035a400801,0x400200401801,0x400801002004,0xe00a0380280e,0x101c0380080e,0xe0000040700e,0x301c0000080e,0x40080100180e,0x400801002004,0x400801002004,0x801002000,0x100801002004,0x100200400805,0x100200404001,0x300601400801,0x400801001803,0x300600c01803,0x300600c01803,0x400600c01803,0x501001002004,0x100400404005,0xe00200400801,0x101c00400001,0x300600c01800,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x101000402004,0x800200400801,0x100200400801,0x300600c01807,0x300601002004,0x300600c01803,0x300600c01803,0x300703401803,0x540400802802,0x46600400400802,0x300a0086b802,0x100737801a6b,0x32c200e64003,0x500a00400805,0x1aaeab002d6e,0x300600c01803,0x540600802803,0x46700400400802,0xe1b00000100e,0x393800c00002,0x200600c01803,0x300600c01803,0x300600c01803,0x300600c02003,0x300600c01804,0x500600c01803,0x800a01400801,0x2ad01001404d6f,0x300601401809,0x35f800c01803,0x300601001803,0x3aae00c02003,0x100600c01803,0x400800c00803,0x500a01402004,0x100200800805,0x101c00400801,0x203800800,0x400600c01803,0x400801002004,0x400801002004,0x400801002004,0x400801002004,0x100201400804,0x101000400801,0x500200400801,0x400600c01803,0x300200c02004,0x300600c01803,0x3ada00c00803,0x300600c01803,0xe03105007003,0xe00403810002,0x201c00407005,0xe0000600700e,0xe01c0000100e,0x500403807018,0x4e59be01536018,0x4f803054c00801,0xdb1b40100c4f9,0x57303006002018,0x100ad400c018,0x57201001402801,0x955c02002809,0x205fa0140c005,0x303000000803,0x100208000001,0xe01c00400818,0x601c0180700e,0xe00a0380280e,0x101c0380080e,0xe0000040200e,0x4a101c00000804,0x510601807006,0x4e600201402805,0x100200400801,0x201000800,0x1702e05c02001,0x100200400817,0x100200404001,0x500a01400801,0xe01c03802805,0x100200400801,0x300200c00d79,0x682a03800801,0x501c0080300e,0xe01001407005,0xe01c0040080e,0x101c03800801,0xe01c00000c79,0x4a201c00400001,0x800401807006,0x100202002805,0x1a0200400801,0x400200400804,0x16a230ebed1c,0x100200400808,0x100200400001,0x501001c00800,0xe60401404005,0x1abe0040700e,0x57b00200400801,0x100600401801,0xe00d05807001,0xe00a03801006,0xe00203807005,0x101c0380080e,0x203807000,0x500c0380300e,0x100201402805,0x1a0400400801,0x400200400804,0x102e05c0b817,0x100200400805,0x100200404001,0x500a01400801,0xe01c03802805,0x1002006b0001,0x300200000801,0x200000401801,0x501001801006,0x100200404005,0x203800801,0x200000407001,0x501001801006,0x19ce00404005,0x51000200400801,0x100200402001,0x2d0280b40a004,0x100200404001,0x100201000801,0x800e00402001,0x30300a02002805,0x100200400801,0x1afc00400801,0x100200c00803,0x200c00803002,0x20020063b801,0xd105b415d5801,0x140020068782d,0x1002015a9d80,0x500a01404001,0x500e02403808,0x900a01402801,0x100200400809,0x2300200400801,0x100200401801,0x100208c00801,0x202800a08001,0x200a02404805,0xe8d200800801,0x201c33400002,0x204600a4e800,0x4e000a02404805,0x506a0805000801,0x141a434002014,0x23b0408c0a004,0x1002015a9014,0x901200c02805,0x500e02401805,0x901201404809,0x2300200401d5b,0x1ab600400803,0x100200411801,0x1402904400801,0x501202402842,0x900e01402807,0x131b40480e,0x900002407009,0x4204608e4f000,0x700a02404805,0x50801201c02805,0x901202402009,0x1404608c0a004,0x700a01403807,0x500e01c03807,0x901201404d33,0x700201401807,0x500e00402803,0x9b0202402807,0x100a00c02803,0x800c00803002,0x200202002805,0x100200400801,0xe0020000080e,0x200c00800001,0x800a01404006,0x100200400801,0x100201000d09,0x2304605002001,0x100202000814,0x100600400801,0x700200c00801,0x100a02002808,0x1ac200400801,0x58100200400801,0x100600401801,0x600401801001,0x101001402808,0xe00200400801,0x10000063c801,0x20000080e,0x800c00803002,0x100202002805,0x1a2000400801,0x400200400804,0x105a08c11814,0x100200400808,0x800201c00801,0x900a02002805,0x100200400801,0x1b0200400801,0x100200c00803,0xcb0cd1ea3c470,0x23950199d6066,0x2300c08c034ac,0x405a19c16802,0x230460b40202d,0x52ba5208c16823,0x23552099549b0,0x900a08c04023,0x1001208c04808,0x2300e08eae9b0,0x2300201c00d64,0x3b0408ec0001,0x58704600c01823,0x4008006c4023,0x2300201002023,0x300608c11801,0x20400401401803,0x200200401005,0x300600c01803,0x300600c01803,0x300600c01803,0x100a00c01803,0x300600c02801,0x300600c01803,0x300600c01803,0x987e00c01803,0x11805601c15809,0x300600c01807,0x300600c01803,0x300600c01803,0x1b301201c01803,0x300600c01807,0x800600c01803,0xb01002c04008,0x801002004008,0x300602005808,0x500600c01803,0x300601402805,0x300600c01803,0x850200c04003,0x801001404008,0x301000c02808,0x300600c01803,0x800a02004003,0x300600c04008,0x301000c01803,0x300600c01803,0x300600c01803,0xb01000c01803,0x40080100400b,0x58be01002004,0x300600c05805,0x400801002003,0x800a02002004,0x300600c01805,0x400801002004,0x400801002004,0x700600c01803,0x29400f64003807,0x801002003807,0xb01602c05808,0x500e01c03807,0x35418963ec7007,0x700e02003807,0x700e01d0e00b,0x7b2201c03807,0x8010c7003807,0x701001c04008,0x800e01c03807,0x700e02004008,0xb01602c03807,0x700e01c0380b]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7 : List (List Nat) := (n26_d7_0 ++ (n26_d7_1 ++ n26_d7_2))
theorem n26_l7 : LevelN true n26_T 7 n26_d7 := (LevelN_append n26_l7_0 (LevelN_append n26_l7_1 n26_l7_2))
def n26_x7 := toC16 n26_d7
theorem n26_len7 : 420 = n26_d7.length := by decide +kernel
def n26_d8_0 : List (List Nat) := [[w0,w214,w265,w297,w360,w406],[w1,w214,w265,w297,w360,w406],[w2,w214,w265,w297,w360,w406],[w3,w214,w265,w297,w360,w406],[w16,w214,w265,w297,w360,w406],[w24,w214,w265,w297,w360,w406],[w28,w214,w265,w297,w360,w406],[w35,w214,w265,w297,w360,w406],[w53,w214,w265,w297,w360,w406],[w66,w214,w265,w297,w360,w406],[w79,w214,w265,w297,w360,w406],[w82,w214,w265,w297,w360,w406],[w94,w214,w265,w297,w360,w406],[w101,w214,w265,w297,w360,w406],[w105,w214,w265,w297,w360,w406],[w107,w214,w265,w297,w360,w406],[w167,w214,w265,w297,w360,w406],[w182,w214,w265,w297,w360,w406],[w195,w214,w265,w297,w360,w406],[w208,w214,w265,w297,w360,w406],[w214,w233,w265,w297,w360,w406],[w214,w243,w265,w297,w360,w406],[w214,w264,w265,w297,w360,w406],[w214,w265,w285,w297,w360,w406],[w214,w265,w294,w297,w360,w406],[w214,w265,w297,w355,w360,w406],[w214,w265,w297,w356,w360,w406],[w214,w265,w297,w360,w392,w406],[w214,w265,w297,w360,w401,w406],[w214,w265,w297,w360,w406,w408],[w214,w265,w297,w360,w406,w410],[w214,w265,w297,w360,w406,w411]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l8_0 : LevelN true n26_T 8 n26_d8_0 :=
  levelStep_fast (nl := 420) (nx := n26_x7) (hintWords 1024 6 [0xc030380000c00,0x380300c0403804,0xc03039fa00c03,0x3a1900c03039f6,0x21500c03,0,0,0xc00,0xc0300c0300c00,0xc0300c0300c03,0xc922449424c03,0xc0300c0300c03,0xc0000c0300c03,0xc0300dbc00c00,0xc037ec0300c03,0x8680300c037d403,0x10048500300c03,0x268030100400c04,0x2546526c6525c65,0xc0300c0300c65,0xc042600300c04,0x100300c0400c04,0x2749c00c0401004,0xc0300c0326496,0xc0300c0300c03,0x6ec030000300003,0x10030100300c03,0xdf000c0300c03,0xc0300e1b00c03,0xc0300c0300e13,0x200b02c0800c03,0xc0302c050149f,0xc0300c0300c03,0xc0300c0300c03,0x14080140800c03,0x2780300c0300c03,0xc0300c0300c03,0xc000000300c03,0xdba6e40300c00,0xc0400c0400c03,0x7f00300c0300c03,0x7cc0300c0300e31,0xc038400300df4,0x2900300c0300c03,0x2802901c2928c29,0xc0300c0300c07,0xc0300c0300c03,0xc0300c0300c03,0xc07284a501c03,0xc0300c0300c03,0x2d00000ca200c03,0x38042e8aa03800,0x14ab039d92e004,0x1ed014a7039fd,0xcbe2b00e00000,0x2cc00894bd00c0e,0,0x2d000000ae00000,0,0x140000000000b5,0x4b72d8052bcbb,0x254bf2e4b12b401,0x140500401014b2,0x280012f0b0014c0,0x400208aa00401,0x750cf339ac00800,0x2a0017f80530c01,0x404010047b005,0xe3000cd600cc4,0x32e2288cd335003,0x31c820148201004,0x2b401004cc00805,0x148200c0333482,0x10cf3380432004,0x10033280401004,0x4013400501003,0x3240300c05014c5,0x3180100c03348d1,0x10000b2ac01,0x10e830c016ac0b,0x3a408760e601001,0x364018b8f2005e4,0x878ed00c0100cef,0x2c0802cdf02ce2,0x2c01004020200b,0x3ac0802c9102ce3,0x401394e4020da,0x384963c0e7380c5,0x36c053c8013a408,0x374083c4ea020dc,0x401284013b0de,0x80000400008ac,0xc0400cc4005aa,0x14d9005d63f804,0xdea014a900600,0x3ea103fd0000c03,0x3dc020140200c03,0x3ec020040100805,0x3e0030140200c03,0x3180100cfd3f003,0x140300c0300c03,0xc030140500401,0xc0300cff400f9,0x380042c0000ca2,0x2c040380402d05,0x4180e00000001cd,0x8180b29c0e8700b,0xc0e00c0b41c0e,0x81c0b,0x42c00,0x2b8000000000000,0x2c000000000000,0x31d104300b02409,0x2d0a25d1143509,0x250e02c0902c09,0x28d1243d080240b,0x680006905024f7,0x71d214819f47400,0x4a5170240401004,0x2602498a80261d,0x49c0300c0300d18,0x4701a0100446e04,0x2bc1a4781a0241a,0x4801a00c0347c1a,0x468040100401121,0x1003010c801122,0x25230109800d2b,0xc0349524024da,0x3e00300d2846409,0x70000541807,0x100545c0767805,0x4ec0572c0501007,0x4c8077913801e2e,0x7fc0500c0700c05,0x24051893318935,0x1c050140701409,0x24051889218936,0x1c050140701409,0x4e0074d0994e937,0x14dc36c054ec05,0x1c0501c0901409,0x240013d0702405,0xd180259d50400,0xdc95180400c04,0x87d4d4c80900c03,0x5294b7ad492a409,0x4fc4f00c034f9f0,0x5084f4200902540,0xc0350c4f2c04f,0x4640900d455104f,0xc033240351c03,0x53c095200300c03,0xd4a52c09378dd,0xd4c00c9e00c03,0x10003e403,0x804040100400000,0x100477c0401004,0x780040100488004,0x100400c0401004,0x100000c04,0,0,0x10040100000000,0x10040100401004,0x37d565540401004,0xc0300c0300d33,0x10040100300c03,0x118f0100001000,0x11c70100401004,0x10040122101004,0x100301004011de,0x10040100301004,0x5687202c7202004,0xc0300c7201472,0x10040100401003,0x10040100446804,0x14080100401004,0xc0300c0301408,0x100400c0300c03,0x40000001004,0x10046398d01004,0x12030100401004,0x75004011cc01004,0x100400c0401004,0x10040100400c04,0x16007161091615d,0xc0300c0301cb1,0x10040100401004,0x10ca0100401004,0x3815e01c0401004,0xc0300c0300c07,0x10040100300c03,0x118c0100001000,0x814040100401004,0x10047280401004,0x75c040100489004,0x10040100301004,0x584644286458004,0xc0300c642c864,0x10040100401003,0x10040100401004,0x5916200c0401004,0xc0300c034d0e1,0xc0300c0358c03,0x1000,0x4140e821885fc0e,0x8998a6000e5e979,0x6040e5f17b2a80e,0x5f97d00c0e00c03,0x40000000000,0x18200000,0x2cc000000000000,0x18300000,0x6140446c0461000,0xc0400c0432c04,0x61d353898b61804,0xc036253e00c03,0x5fc0e0010b000fa,0x5b96d0100e01196,0x15900380000000,0x3976014ab03a27,0x5dc030380366991,0x18200178,0x42c000000000000,0x6480000000,0x64c0000000,0x211c6600800000,0x66d955740501594,0x1408014085809a,0x5013f0219c65c08,0x2d000014a401599,0x38040098003800,0x9900396c00804,0x1710090603a09,0xc026880e00000,0x5d40200c0e,0x6480000000,0,0xb4,0x1d5a479a768c00,0x6940733002009a4,0x80201d6126da8,0x1d4227da969807,0x30000201c02,0x100e010036040e,0x829b56440e5ad6a,0x6880e5c16f41c0e,0x5cd722b00e8a1b7,0x1830000000000,0x1930000000000,0,0x2d400,0xdb10000000c00,0xccd00db200d1f,0x6e1b300c0300c03,0x50c0300db44d8e3,0x5fc083ec0300db6,0x4b5640b0004b,0x12c0812c0401184,0x12c0512da312c0b,0x4852012c0300db1,0x70808010040112a,0x59c0530c088a405,0xc0300c0370c08,0x481c8010045a568,0x14047100401121,0x200400c0400c04,0xdc50200502005,0xc037194551003,0x55c000658001c05,0x10046140001d58,0x1c194301965019,0x6c8072dcb6065a4,0x354cf3381900c03,0x45c07835d170807,0x1c04010045715b,0x5940300c0300dce,0x10044880471166,0x100433cce75404,0x73c070100301003,0xdd001ce5391d3,0xc037480751c03,0x3604033f4fc,0x10030000300c03,0x1a10d1a19500c04,0xc031a0b91a1a5,0xc0300c0300c03,0xd1800c0300dc3,0xc0300dce00c03,0x10040100300cc4,0x10030100301003,0xc030100401003,0x39ddd7700401003,0xc0300c0300d37,0x5540b6180300c03,0x8d00002d9001c0b,0x1d164551402c00,0x1c0802c0b02000,0x24c0b6cc0701405,0x4c004789c201c0b,0x48de30200401d31,0x34005015cf01c08,0x2162271e577007,0x1d394e0073b8e9,0x54c0301c03799e1,0x3a4087a5e801554,0x5200879c084e007,0xd870140701407,0xb6440802c03,0x65c080000844c0b,0x15a60210e02c0b,0x2c0300db402c05,0x8ce320100370c08,0x10034bd2e4b52c,0xd254900371408,0xc0300c0500dd0,0x200300c0300c03,0x14d90222d015e1,0x14085394a52d3c,0x7c403014ea021f2,0x7bd4a52c0300c03,0x10040100500c03,0x104d0244d66004,0x1000011a1011a0,0x69c000100001004,0xc0300c4d2ec4d,0x10047200401003,0x10040100401004,0x10040100401004,0x112a0100400c04,0xc03024eb025e3,0x8320b0100400c03,0x3d8f50100401004,0x100400c0401004,0xc030100400c04,0x800300d8900c03,0x688070810f08199,0x7308c100020,0xdb601cbc08007,0xd2800dc608003,0x360d70100373807,0x344037480701003,0xe1100c0300cd2,0x8b20e7840758c03,0x83c074c8073d0f3,0x5300300def01cec,0x404ff4000300c03,0x4000300c0384803,0x140401004010ff,0x4010080544083,0x1000011ad01083,0xc0300c0001004,0x10040100401003,0x10040100475404,0x10040100401004,0x10050040101404,0x100401004011ee,0x100300c0300d3d,0xc0300c03010d5,0xc040100400c04,0x9560098b01004,0x4020140902405,0x6c1af6b80200801,0x229c0100001,0x894009b800174,0x5d30140902405,0x100176dda57801,0x8bddd0115f2a001,0x5e97a0055909d,0x4ed390153b014f2,0x53c09014097c805,0x2940183cf23b801,0x298030062b8a801,0x1004010a900403,0x6a0664446666c04,0xc0300c662fc66,0x11be011bd01003,0x10000100401000,0x4ac040100401000,0x10040100401004,0x10040100400c04,0x3c22f7940401004,0x100300c0300d3a,0x1004011f8011f7,0xd510115001004,0x100300c0300e11,0x10040121701216,0x11030110201004,0xc0300c0301003,0x159a9158090259c,0xc0300c03158c0,0x3700036fc03,0x30000300c03,0xc0300c0300c03,0xc0300c0300c03,0xc030100300c03,0x24f1025e701003,0xc0300c037c403,0xc0300d4e00c03,0xc038600300c03,0xc034100300c03,0x140300c0300c03,0x4010080544802,0xc0300c0300c02,0xc0300c0000dc1,0xc0300c0300c00,0xc0300c0300c03,0xc0400c0300c03,0x4010140400c03,0xc0300c0300c05,0xc0300c0300df9,0xc0300e1200d52,0xc034040300c03,0xc03]) n26_cfg n26_l7 n26_len7 rfl (by decide +kernel)
def n26_d8 : List (List Nat) := n26_d8_0
theorem n26_l8 : LevelN true n26_T 8 n26_d8 := n26_l8_0
def n26_x8 := toC16 n26_d8
theorem n26_len8 : 32 = n26_d8.length := by decide +kernel
def n26_d9_0 : List (List Nat) := [[w214,w265,w297,w360,w406]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l9_0 : LevelN true n26_T 9 n26_d9_0 :=
  levelStep_fast (nl := 32) (nx := n26_x8) (hintWords 256 8 [0x9900a2009d00a1,0x9100a4009500a3,0x9f96aca69e9aaaa5,0x9b97ada8a092aea7,0x9894b0ab9c93afa9]) n26_cfg n26_l8 n26_len8 rfl (by decide +kernel)
def n26_d9 : List (List Nat) := n26_d9_0
theorem n26_l9 : LevelN true n26_T 9 n26_d9 := n26_l9_0
def n26_x9 := toC16 n26_d9
theorem n26_len9 : 1 = n26_d9.length := by decide +kernel
theorem n26_L : LowN true n26_R n26_T 10 :=
  lowSearch n26_B n26_l9 (by decide +kernel)

def n29_T : Nat := 0x18f818f818f83b00
def n29_R : List Nat := [0,1,2,3,4,5]
def n29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,11,15),(3,0,8),(4,3,19),(5,3,35)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
theorem n29_s0 : SliceProp true n29_R n29_T (0xffffffff,10,[0,4,1,2,3],false) :=
  mkSlice (w := 0) n29_B n26_B n26_L (by decide +kernel)
def n29_Z : List SliceD := [(0xffffffff,10,[0,4,1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst h; exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[4]],[8,9,11,12,13,19,20,21,22,23,27,28,35,36,37,38,39,43,44,51,52,53,54,55,59,60],[0,1,2,3,4,5,6,7,10,14,15,16,17,18,24,25,26,29,30,31,32,33,34,40,41,42,45,46,47,48,49,50,56,57,58,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [0x100,0x200,0x800,0x1000,0x2000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x80000000000,0x100000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x1000000000000000]
def n29_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x400,0x4000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x10000000000,0x20000000000,0x40000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d10_0 : List (List Nat) := [[w214,w265,w297,w360,w406,0xffffffff00000000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l10_0 : LevelN true n29_T 10 n29_d10_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0,0]) n29_cfg (LevelN_nil true n29_T 9) rfl rfl (by decide +kernel)
def n29_d10 : List (List Nat) := n29_d10_0
theorem n29_l10 : LevelN true n29_T 10 n29_d10 := n29_l10_0
def n29_x10 := toC16 n29_d10
theorem n29_len10 : 1 = n29_d10.length := by decide +kernel
theorem n29_L : LowN true n29_R n29_T 11 :=
  lowSearch n29_B n29_l10 (by decide +kernel)

def raw : Nat := 1799215504984390400
def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 14]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n29_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 11) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n29_B n29_L h hlt

end PEqualNP.Outside.V_meta_127444__k13

theorem PEqualNP.Outside.V_meta_127444__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1799215504984390400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1799215504984390400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127444__k13.upper, PEqualNP.Outside.V_meta_127444__k13.lower⟩

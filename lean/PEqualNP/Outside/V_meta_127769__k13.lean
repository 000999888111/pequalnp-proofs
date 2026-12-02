import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127769__k13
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17940362863843014904
def w2 : Nat := 14178673876263027908
def w3 : Nat := 17361641481138401520
def w4 : Nat := 9838263505978427528
def w5 : Nat := 4919131752989213764
def w6 : Nat := 18085043209519168250
def w7 : Nat := 723401728380766730
def w8 : Nat := 12297829382473034410
def w9 : Nat := 17216961135462248174
def w10 : Nat := 5787213827046133840
def w11 : Nat := 18229723555195321596
def w12 : Nat := 1012762419733073422
def w13 : Nat := 17506321826814554866
def w14 : Nat := 18374966859414961920
def w15 : Nat := 14902075604643794638
def w16 : Nat := 14766965554206919918
def w17 : Nat := 17364456273855836410
def w18 : Nat := 18432388630850633676
def w19 : Nat := 1084258154755919628
def w20 : Nat := 3688504376926679856
def w21 : Nat := 2459565876494606882
def w22 : Nat := 47851476196393130
def w23 : Nat := 18442521884633399280
def w24 : Nat := 18446462603027742720
def w25 : Nat := 3472328296227680304
def w26 : Nat := 11574427654092267680
def w27 : Nat := 15914838024376868060
def w28 : Nat := 12153149036796881064
def w29 : Nat := 868082074056920076
def w30 : Nat := 17294086455919964160
def w31 : Nat := 12320347724212513530
def w32 : Nat := 13892690936171643084
def w33 : Nat := 67555025218437360
def w34 : Nat := 3674993371882992384
def w35 : Nat := 17578393774649966592
def w36 : Nat := 1085086035472220160
def w37 : Nat := 12259548201515919906
def w38 : Nat := 2459715994191571626
def w39 : Nat := 18432387754677305088
def w40 : Nat := 17578658688232845552
def w41 : Nat := 12295014589755599520
def w42 : Nat := 57421771435671756
def w43 : Nat := 14757170082422194176
def w44 : Nat := 3689292520605548544
def w45 : Nat := 18014673391583296000
def w46 : Nat := 12610271374108307200
def w47 : Nat := 13522827173100698538
def w48 : Nat := 13902824189954408688
def w49 : Nat := 13474975696904305408
def w50 : Nat := 16204198715729174752
def w51 : Nat := 17149969068787297792
def w52 : Nat := 14699973487531969536
def w53 : Nat := 5764695485306654720
def w54 : Nat := 6124988953138320640
def w55 : Nat := 1080880403494997760
def w56 : Nat := 11596945995831746800
def w57 : Nat := 6076574518398440532
def w58 : Nat := 18158790778715962368
def w59 : Nat := 13455272147882261178
def w60 : Nat := 14916149568230969088
def w61 : Nat := 9847833801217706154
def w62 : Nat := 17577817561837401072
def w63 : Nat := 18062524867779689130
def w64 : Nat := 768438411859724970
def w65 : Nat := 12658122850304700330
def w66 : Nat := 281105609588650
def w67 : Nat := 13889366167627297008
def w68 : Nat := 54044226333180144
def w69 : Nat := 70369817935872250
def w70 : Nat := 264913582878960
def w71 : Nat := 13889313184910721216
def w72 : Nat := 13889382634531913706
def w73 : Nat := 18422818335611355050
def w74 : Nat := 18446727516610621680
def w75 : Nat := 4551466910095118090
def w76 : Nat := 18389322083230547712
def w77 : Nat := 4557407708860328490
def w78 : Nat := 18446674533894045888
def w79 : Nat := 66992066674950382
def w80 : Nat := 3327647950551526958
def w81 : Nat := 16927600444109941482
def w82 : Nat := 17216699391565234400
def w83 : Nat := 17216713882784894478
def w84 : Nat := 16927618105015466746
def w85 : Nat := 18446463633819894000
def w86 : Nat := 65866218307453178
def w87 : Nat := 14754073788958179312
def w88 : Nat := 18446463565100417248
def w89 : Nat := 63051356870541536
def w90 : Nat := 3692670280456405006
def w91 : Nat := 18446726554537947152
def w92 : Nat := 17216698721550336068
def w93 : Nat := 18446462895085518916
def w94 : Nat := 14754017507706719424
def w95 : Nat := 6148821159733690436
def w96 : Nat := 17298590124267859984
def w97 : Nat := 14757170958595522764
def w98 : Nat := 12297917687000660730
def w99 : Nat := 14757183328101338124
def w100 : Nat := 12297652773417781770
def w101 : Nat := 17348130476094714048
def w102 : Nat := 14468089757945101050
def w103 : Nat := 258290743306986
def w104 : Nat := 17361640450346250240
def w105 : Nat := 4557361348983324672
def w106 : Nat := 3472540227093983472
def w107 : Nat := 17153909778591706638
def w108 : Nat := 17216945682169913568
def w109 : Nat := 18446650250148948650
def w110 : Nat := 18429010879589711808
def w111 : Nat := 54044020174749888
def w112 : Nat := 18446720893771049706
def w113 : Nat := 17307597460963651632
def w114 : Nat := 71776849222369450
def w115 : Nat := 17216910360358863040
def w116 : Nat := 17365582190942810366
def w117 : Nat := 18446742978492890880
def w118 : Nat := 18446463479201071308
def w119 : Nat := 57685860384829692
def w120 : Nat := 18429011085748142064
def w121 : Nat := 18427603410216550314
def w122 : Nat := 3940709804408846
def w123 : Nat := 18446709855705096416
def w124 : Nat := 18438018216285503456
def w125 : Nat := 17213020425657839328
def w126 : Nat := 281406257299440
def w127 : Nat := 18379735510065213456
def w128 : Nat := 67256018185154814
def w129 : Nat := 14757394382794312704
def w130 : Nat := 12315844055864617706
def w131 : Nat := 18446463625229959406
def w132 : Nat := 264973712421118
def w133 : Nat := 18446462663157284878
def w134 : Nat := 1022202216686
def w135 : Nat := 263951510204432
def w136 : Nat := 17361377529628197088
def w137 : Nat := 17361640519065726992
def w138 : Nat := 14757382013288497344
def w139 : Nat := 262705969688302
def w140 : Nat := 17216698489622102030
def w141 : Nat := 187990718589690
def w142 : Nat := 17216960173389573646
def w143 : Nat := 4919326022949991668
def w144 : Nat := 57421977594102012
def w145 : Nat := 275951648832250
def w146 : Nat := 57421986184036606
def w147 : Nat := 18446550907555369040
def w148 : Nat := 12659337080509235200
def w149 : Nat := 18446533246649843776
def w150 : Nat := 11285066962739960988
def w151 : Nat := 17289108142146142272
def w152 : Nat := 18379470527762857744
def w153 : Nat := 18397485201154441040
def w154 : Nat := 280719062531920
def w155 : Nat := 6148895926524396612
def w156 : Nat := 12659425385036861520
def w157 : Nat := 18389129737415118864
def w158 : Nat := 14757258386949820496
def w159 : Nat := 17216956720235866858
def w160 : Nat := 18389322151950024464
def w161 : Nat := 57509801085391068
def w162 : Nat := 12659478367753437312
def w163 : Nat := 15987159432502824140
def w164 : Nat := 15408433634571829440
def w165 : Nat := 6148820867675914240
def w166 : Nat := 6727546665606908940
def w167 : Nat := 18378344610675883788
def w168 : Nat := 6148891511298015296
def w169 : Nat := 18422748885990162560
def w170 : Nat := 17216886076613765802
def w171 : Nat := 17339123139398922400
def w172 : Nat := 18225206366290374816
def w173 : Nat := 18446687779573189836
def w174 : Nat := 1107617554171366476
def w175 : Nat := 17560643946121785504
def w176 : Nat := 18446727173013237920
def w177 : Nat := 18422818679208738810
def w178 : Nat := 18422553765625859850
def w179 : Nat := 12316969972951591662
def w180 : Nat := 3689330050029789730
def w181 : Nat := 17294086799517347920
def w182 : Nat := 14703351238792891404
def w183 : Nat := 11574515958619894000
def w184 : Nat := 11595908108394492156
def w185 : Nat := 18398892232440938240
def w186 : Nat := 65866149587976426
def w187 : Nat := 6184850489336987840
def w188 : Nat := 18446463427661463744
def w189 : Nat := 12297853666218131648
def w190 : Nat := 6187102340690804940
def w191 : Nat := 15984907581149007040
def w192 : Nat := 15951129810841750540
def w193 : Nat := 18392699782951862016
def w194 : Nat := 187647121205930
def w195 : Nat := 13816949832134142634
def w196 : Nat := 9259588483150817962
def w197 : Nat := 13889359544787725034
def w198 : Nat := 16927342153366634496
def w199 : Nat := 1519120449661108224
def w200 : Nat := 16927554084232937664
def w201 : Nat := 18440833009002938346
def w202 : Nat := 281380487495658
def w203 : Nat := 18446463608050090218
def w204 : Nat := 14757432788391882478
def w205 : Nat := 14757174497648575492
def w206 : Nat := 16204216376634700016
def w207 : Nat := 18380877833927261952
def w208 : Nat := 723648981058120426
def w209 : Nat := 14757448241684217084
def w210 : Nat := 16927353191432587786
def w211 : Nat := 16927599439087593984
def w212 : Nat := 16861735299544312554
def w213 : Nat := 6148821142553821248
def w214 : Nat := 6148914326164296960
def w215 : Nat := 6148914601042203968
def w216 : Nat := 4919149413894739028
def w217 : Nat := 17216890491840147118
def w218 : Nat := 18374967890207113200
def w219 : Nat := 54308109123907824
def w220 : Nat := 13527593556008217258
def w221 : Nat := 13892743918888218876
def w222 : Nat := 1030792151280
def w223 : Nat := 12259636231165639218
def w224 : Nat := 17357137537912598688
def w225 : Nat := 17343626739027341472
def w226 : Nat := 17215835218375274218
def w227 : Nat := 17215572529585455104
def w228 : Nat := 262688789819114
def w229 : Nat := 12297900026095135466
def w230 : Nat := 14757236310817913916
def w231 : Nat := 3377751260921868
def w232 : Nat := 17307597254805221376
def w233 : Nat := 12297847043378559674
def w234 : Nat := 66991774617174186
def w235 : Nat := 17216960843404471978
def w236 : Nat := 18446743708637331370
def w237 : Nat := 18388477864458649392
def w238 : Nat := 247252677353696
def w239 : Nat := 18378907569219370766
def w240 : Nat := 17357137812790505696
def w241 : Nat := 19140590478557252
def w242 : Nat := 18446725308997431022
def w243 : Nat := 17361623820232876256
def w244 : Nat := 71777141280145646
def w245 : Nat := 71777149870080240
def w246 : Nat := 12731870419501494448
def w247 : Nat := 71776119077928960
def w248 : Nat := 17361376567555522560
def w249 : Nat := 18394107449893519172
def w250 : Nat := 18446537661876225092
def w251 : Nat := 17361447211177623616
def w252 : Nat := 71776411135705156
def w253 : Nat := 17294087486712115440
def w254 : Nat := 18446683364346808520
def w255 : Nat := 18084988019189401800
def w256 : Nat := 71776995251257548
def w257 : Nat := 1073741824250
def w258 : Nat := 14757450449297407742
def w259 : Nat := 18374967933156786170
def w260 : Nat := 18014674465325120250
def w261 : Nat := 13816762185012936704
def w262 : Nat := 4629771061636907072
def w263 : Nat := 61925439783567580
def w264 : Nat := 242837450972380
def w265 : Nat := 18446480263933267984
def w266 : Nat := 1157442765409226768
def w267 : Nat := 10127624197330734220
def w268 : Nat := 18446617135951088780
def w269 : Nat := 22518341739479120
def w270 : Nat := 18446743322090274640
def w271 : Nat := 18446462946625126480
def w272 : Nat := 343597383760
def w273 : Nat := 18423944604885647360
def w274 : Nat := 18084954904991541930
def w275 : Nat := 5787125522518507520
def w276 : Nat := 88304527626320
def w277 : Nat := 71776462675312720
def w278 : Nat := 14757240726044295232
def w279 : Nat := 3689310181511073808
def w280 : Nat := 18374967203012345680
def w281 : Nat := 18424224980350795520
def w282 : Nat := 281251638476748
def w283 : Nat := 5826620925090222300
def w284 : Nat := 5769199153654550544
def w285 : Nat := 15914683491453522000
def w286 : Nat := 1157513409031327824
def w287 : Nat := 5787196166140608576
def w288 : Nat := 12659491613432581260
def w289 : Nat := 18374967735588290508
def w290 : Nat := 8319081243147980880
def w291 : Nat := 4629788722542432336
def w292 : Nat := 5836471947981967440
def w293 : Nat := 5764695828904038480
def w294 : Nat := 70932776479359228
def w295 : Nat := 23644258826453076
def w296 : Nat := 278159262022908
def w297 : Nat := 12587190073825341102
def w298 : Nat := 18423944252698329006
def w299 : Nat := 18446475848706886668
def w300 : Nat := 18446515585744318512
def w301 : Nat := 18446687487515413640
def w302 : Nat := 281397667364846
def w303 : Nat := 17343626807746818224
def w304 : Nat := 18427322304606961664
def w305 : Nat := 13893816853258617040
def w306 : Nat := 18441958634032136106
def w307 : Nat := 17361588498421825728
def w308 : Nat := 23925665083752516
def w309 : Nat := 12297904441321516782
def w310 : Nat := 17361429550272098352
def w311 : Nat := 225176545447116
def w312 : Nat := 18445055228143861760
def w313 : Nat := 281449206972410
def w314 : Nat := 18445336333753450410
def w315 : Nat := 6148909172203540560
def w316 : Nat := 23925716623360080
def w317 : Nat := 18379188984066604800
def w318 : Nat := 18424225710495236010
def w319 : Nat := 17361641137541017760
def w320 : Nat := 14757451480089559022
def w321 : Nat := 14757170374479970372
def w322 : Nat := 17361376911152906320
def w323 : Nat := 17339123482996306160
def w324 : Nat := 92719754007636
def w325 : Nat := 18446654665375329966
def w326 : Nat := 17361553176610775200
def w327 : Nat := 18446650542206724846
def w328 : Nat := 18389228770771053090
def w329 : Nat := 13889330845816246480
def w330 : Nat := 18389322229259435810
def w331 : Nat := 93802085766480
def w332 : Nat := 18442521541036015520
def w333 : Nat := 15046738289414422720
def w334 : Nat := 62206846040867020
def w335 : Nat := 5497782492071726092
def w336 : Nat := 18420003886491303920
def w337 : Nat := 45037027076342000
def w338 : Nat := 12295108391841366000
def w339 : Nat := 3038287259199220266
def w340 : Nat := 18446743803126611904
def w341 : Nat := 52982716575792
def w342 : Nat := 71776943711649984
def w343 : Nat := 4340410370284600380
def w344 : Nat := 4557374594662468620
def w345 : Nat := 17578605705516269760
def w346 : Nat := 18229670572478745804
def w347 : Nat := 12321754755499010730
def w348 : Nat := 13907046108447621312
def w349 : Nat := 1082331758844
def w350 : Nat := 48977393283367086
def w351 : Nat := 192062347587246
def w352 : Nat := 18446743030032498444
def w353 : Nat := 6148825282902295556
def w354 : Nat := 71776170617536524
def w355 : Nat := 936480493413534732
def w356 : Nat := 6129492621486216464
def w357 : Nat := 280581623578416
def w358 : Nat := 18374967065573392176
def w359 : Nat := 6144129543616877892
def w360 : Nat := 18080539541171272426
def w361 : Nat := 18446727310452191424
def w362 : Nat := 18432123923426184972
def w363 : Nat := 17361641274979971264
def w364 : Nat := 18389041707765399552
def w365 : Nat := 11592442327483850976
def w366 : Nat := 187939178982126
def w367 : Nat := 264088949157936
def w368 : Nat := 17361377392189243584
def w369 : Nat := 12297829674530810606
def w370 : Nat := 18427509951728167594
def w371 : Nat := 17364755143450165452
def w372 : Nat := 18442520853841248000
def w373 : Nat := 13511829677408496
def w374 : Nat := 3689517697150995660
def w375 : Nat := 18442465603381939392
def w376 : Nat := 67554819060007104
def w377 : Nat := 18379132960513182732
def w378 : Nat := 18085025548613642986
def w379 : Nat := 18442521678474969024
def w380 : Nat := 18379189035606212364
def w381 : Nat := 1085099281151364108
def w382 : Nat := 12321755047556786926
def w383 : Nat := 17294086662078394416
def w384 : Nat := 11574498297714368736
def w385 : Nat := 47851768254169326
def w386 : Nat := 18443366309563727856
def w387 : Nat := 18446556405113509200
def w388 : Nat := 18446687728033582272
def w389 : Nat := 12297923184558800890
def w390 : Nat := 14757451540219101180
def w391 : Nat := 18392419407486713856
def w392 : Nat := 18446462809186172976
def w393 : Nat := 17198946462070664878
def w394 : Nat := 18446686954939468812
def w395 : Nat := 6148821211273298000
def w396 : Nat := 12297829726070418170
def w397 : Nat := 70932570320928972
def w398 : Nat := 18398892576038322000
def w399 : Nat := 211930866303168
def w400 : Nat := 47851819793776890
def w401 : Nat := 18432387806216912652
def w402 : Nat := 6124989296735704400
def w403 : Nat := 11574427997689651440
def w404 : Nat := 13889313391069151472
def w405 : Nat := 18085042865921784490
def w406 : Nat := 13902823983795978432
def w407 : Nat := 18062525211377072890
def w408 : Nat := 922125269597948940
def w409 : Nat := 18441958926089912302
def w410 : Nat := 75058848482372
def w411 : Nat := 14468034567615334600
def w412 : Nat := 3617008641903833650
def w413 : Nat := 14738254668489084040
def w414 : Nat := 3684563667122271010
def w415 : Nat := 18445336677350834170
def w416 : Nat := 23925373025976320
def w417 : Nat := 14757320200119158920
def w418 : Nat := 18446738554676574970
def w419 : Nat := 9838338564826909900
def w420 : Nat := 13511005043687472
def w421 : Nat := 18446743854666219468
def w422 : Nat := 876173328588
def w423 : Nat := 6147507294877799760
def w424 : Nat := 14770906264011328764
def w425 : Nat := 67553994426286080
def w426 : Nat := 868294004923223244
def w427 : Nat := 3689345503322124336
def w428 : Nat := 12659524727630441130
def w429 : Nat := 14974412466062085324
def w430 : Nat := 13889326430589865164
def w431 : Nat := 3689348595698578176
def w432 : Nat := 18446744009285042160
def w433 : Nat := 14771750482783227084
def w434 : Nat := 14699974363705298124
def w435 : Nat := 18446744069414584320

def s0_T : Nat := 3761688987579986996
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32]
def s0_QM : List Nat := [1,2,8,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w4,w0,w3],[w5,w0,w3],[w0,w3,w6],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 1446803456761533460
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16]
def s1_QM : List Nat := [1,8,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 2 4 16 17 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w9,w6],[w5,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w8,w0,w6],[w5,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12306]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8391460049216894068
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 4 2 4 85 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 17795682518166861558
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2,4,7],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,128]
def s3_QM : List Nat := [1,8]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 4 2 4 85 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w7,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w8,w3,w11],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 2 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 15625477333024561368
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [2,4,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 14033993530586874562
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,64,128]
def s5_QM : List Nat := [1,4,8,16,32]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,2,1]]
def s5_d_1 : List (List Nat) := [[w12,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w9,w3],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6634466434994035730
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,4,[3,0,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (18374966859414961920,3,[0,2,1],false) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,3,2],true) := mkSlice (w := 1) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,4,[3,0,2],false),(71777214294589695,4,[1,0,2],false),(18374966859414961920,3,[0,2,1],false),(12297829382473034410,4,[1,3,2],true),(6148914691236517205,3,[1,3,2],false),(1085102592571150095,4,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(1,0,2)]),(1,[(1,0,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4,10,11,12,14],[0,2,3,5,6,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,16,1024,2048,4096,16384]
def s6_QM : List Nat := [1,4,8,32,64,256,512,8192,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 8 8 511 6 9 512 35253226045953 18014398509481983 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,5,1,4,2,10,13,8,9,11,12,6,7,14,15]]
def s6_d_4 : List (List Nat) := [[w8,w0,w3,w13,w14],[w8,w0,w15,w3,w14],[w7,w8,w0,w11,w14],[w8,w0,w16,w3,w14],[w8,w0,w3,w17,w14],[w8,w3,w11,w14,w18],[w19,w8,w0,w3,w14],[w20,w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 14 [10153110510044464]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 8 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w21,w8,w0,w3,w14],[w7,w8,w0,w3,w14],[w22,w8,w0,w3,w14],[w8,w0,w3,w11,w14],[w8,w0,w3,w14,w18],[w8,w0,w3,w14,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 8) (nx := s6_x_4) (decHints s6_P 118 [4561131326800128,3770376024333882388,4661793649844424978,7062124913040113938,12826259573308396564,3472803564710221106,374152001409495634,37598984817413]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 6 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 6) (nx := s6_x_5) (decHints s6_P 24 [2350903276768200720,13541507248]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 505322556262401072
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,7,[2,1,4,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,7,[2,1,4,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,5,14,16,25,26],[0,6,9,12,13,15,18,27,29,30])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,16384,65536,33554432,67108864]
def s7_QM : List Nat := [1,64,512,4096,8192,32768,262144,134217728,536870912,1073741824]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_7 : List (List Nat) := [[w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [110560]) s7_cfg (LevelN_nil true s7_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 10416984888683040912
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [16,128]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,2,1]]
def s8_d_1 : List (List Nat) := [[w25,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w26,w0,w3],[w25,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 15204384342496301824
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[8,9,12,14,15],[0,1,6,10,11,13])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [256,512,4096,16384,32768]
def s9_QM : List Nat := [1,2,64,1024,2048,8192]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 63 5 6 64 17043521 1073741823 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 18163294447063858192
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [16,1024,4096,8192,16384]
def s10_QM : List Nat := [1,32,64,256,512]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 5 5 32 1082401 33554431 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 8536140394893047414
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,32,64]
def s11_QM : List Nat := [1,8,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,2,1,3]]
def s11_d_1 : List (List Nat) := [[w8,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w8,w0,w6],[w25,w8,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12321]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 6796035536974798416
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(18374966859414961920,4,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[4,6,9,10],[0,1,2,5,7,8,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,64,512,1024]
def s12_QM : List Nat := [1,2,4,32,128,256,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 127 4 7 128 2113665 268435455 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1504]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 6365935209750747224
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64]
def s13_QM : List Nat := [1,2,4,32,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w8,w13],[w28,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w4,w8,w3],[w21,w8,w3],[w8,w3,w11],[w29,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 8592999207785232192
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,512,1024]
def s14_QM : List Nat := [4,16,32,128,2048]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16142273275945607172
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(14757395258967641292,4,[2,3,0],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[2]],[2,13,14],[0,1,3,5,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8192,16384]
def s15_QM : List Nat := [1,2,8,32,64,512,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 255 3 8 256 65793 16777215 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,7,4]]
def s15_d_3 : List (List Nat) := [[w8,w0,w30,w23],[w31,w0,w3,w14],[w8,w32,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 3 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w8,w0,w30,w3,w14],[w8,w0,w3,w14,w23],[w33,w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 3) (nx := s15_x_3) (decHints s15_P 6 [4260642]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 3 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 3) (nx := s15_x_4) (decHints s15_P 8 [297197771744]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 1391633519499809616
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0,2]],[4,6,8,9,12],[0,1,2,5,7,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,64,256,512,4096]
def s16_QM : List Nat := [1,2,4,32,128,1024,2048,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 2 2 511 5 9 512 68853957121 35184372088831 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,3,1,2]]
def s16_d_3 : List (List Nat) := [[w34,w8,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 4 [12816]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 15119662573509924096
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (4919131752989213764,3,[4,2,3],false) := mkSlice (w := 2) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,4,3,2],false) := mkSlice (w := 2) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (18374966859414961920,4,[2,1,4,0],true) := mkSlice (w := 8) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (12297829382473034410,6,[3,4,1,2],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false),(4919131752989213764,3,[4,2,3],false),(14757395258967641292,4,[0,4,3,2],false),(18446462603027742720,5,[2,3,1,0],true),(71776119077928960,4,[2,0,1],true),(18374966859414961920,4,[2,1,4,0],true),(12297829382473034410,6,[3,4,1,2],false),(1085102592571150095,5,[0,1,3,4],false),(217020518514230019,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_8
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,0,2)]),(6,[(1,2,3)]),(6,[]),(7,[]),(8,[]),(6,[(2,2,3)]),(6,[(0,1,2)]),(7,[(3,1,3)]),(6,[(2,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[8,10,12,14,15,16,17,20,22,23,24,30,31],[0,1,2,4,6,7,9,11,13,18,21,25,26])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [256,1024,4096,16384,32768,65536,131072,1048576,4194304,8388608,16777216,1073741824,2147483648]
def s17_QM : List Nat := [1,2,4,16,64,128,512,2048,8192,262144,2097152,33554432,67108864]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 15 15 8191 13 13 8192 (ofL [4504149450301441,144132782409646112,68727866368]) (ofL [1152921504606846975,1152921504606846975,562949953421311]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[9,8,0,3,2,4,10,5,1,7,11,16,17,15,18,19],[20,21,22,6,12,13,23,14]]
def s17_d_5 : List (List Nat) := [[w8,w0,w3,w35,w14,w24],[w29,w8,w0,w14,w23,w24],[w29,w36,w8,w0,w14,w24],[w19,w8,w0,w3,w14,w24],[w37,w0,w3,w14,w24],[w38,w0,w3,w14,w24],[w8,w0,w3,w39,w24],[w8,w0,w3,w40,w14,w24],[w41,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 11 [153349715735682]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 9 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w8,w0,w3,w11,w14,w24],[w29,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w18,w24],[w42,w8,w0,w3,w14,w24],[w8,w43,w0,w3,w14,w24],[w44,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w23,w24],[w36,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 9) (nx := s17_x_5) (decHints s17_P 212 [8368847010091571609,8583931301753795426,792704593144001378,4621295896420162304,1231581886394147760,5995738093009914759,11196330651225039426,4766311117675192371,4040086431227795043,12342172113703303939,1663829062330828116,5765172672085647536,2321117871717299026,217582015828984405,1328]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 8 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 8) (nx := s17_x_6) (decHints s17_P 26 [12842888586817375713,2859838679172887348,1315]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 13021231110853801140
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,4,7],[0,3,6])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,16,128]
def s18_QM : List Nat := [1,8,64]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 3 3 8 73 511 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3,4]]
def s18_d_1 : List (List Nat) := [[w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w4,w0,w3],[w8,w9,w3],[w5,w8,w3],[w5,w0,w3],[w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 2 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 5 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w8,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 5) (nx := s18_x_2) (decHints s18_P 5 [274960]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 17019362686698318896
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[4,11,13],[0,3,6,9,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,2048,8192]
def s19_QM : List Nat := [1,8,64,512,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 3 5 32 1057 32767 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 14650433135705115472
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,3,[0,3,2],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,3,[0,3,2],false),(18374966859414961920,4,[0,1,2],true),(17361641481138401520,3,[1,3,0],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[]),(3,[]),(0,[]),(3,[(1,0,2)]),(1,[(3,0,1)]),(4,[]),(1,[(1,0,2)]),(0,[(0,0,1)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,6,8,9,11,14,15],[0,1,2,3,5,7,10,12,13])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,256,512,2048,16384,32768]
def s20_QM : List Nat := [1,2,4,8,32,128,1024,4096,8192]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 10 10 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,3,2,4,0,7,5,12,10,11,8,13,17,6,9,14],[15,19,20,16,18,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s20_d_3 : List (List Nat) := [[w34,w8,w3,w45],[w34,w8,w46,w3],[w47,w48,w3,w14],[w34,w49,w47,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [4]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 4 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w8,w0,w50,w3,w14],[w8,w0,w51,w3,w14],[w25,w8,w0,w6,w14],[w8,w52,w3,w6,w14],[w34,w8,w3,w6,w14],[w8,w0,w30,w6,w14],[w8,w0,w3,w45,w14],[w53,w8,w0,w3,w14],[w8,w46,w0,w3,w14],[w10,w54,w0,w3,w14],[w10,w8,w0,w11,w14],[w25,w10,w8,w0,w14],[w10,w8,w52,w3,w14],[w34,w10,w8,w3,w14],[w10,w8,w0,w30,w14],[w55,w10,w8,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 18 [1347475236080157728,841]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w56,w8,w0,w3,w14],[w57,w8,w0,w3,w14],[w57,w0,w3,w14],[w8,w0,w3,w58,w14],[w8,w59,w0,w3,w14],[w8,w0,w60,w3,w14],[w8,w47,w0,w3,w14],[w47,w0,w3,w14],[w8,w48,w0,w3,w14],[w34,w8,w47,w3,w14],[w34,w47,w3,w14],[w34,w61,w3,w14],[w34,w8,w3,w62,w14],[w34,w8,w48,w3,w14],[w8,w0,w3,w63,w14],[w0,w30,w3,w63,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 43 [11691366906387901221,2820450753218519716,248294205561127098]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w0,w3,w63,w14],[w64,w0,w30,w3,w14],[w8,w65,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 3 [1638]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2))
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 35 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w8,w0,w9,w3,w14],[w8,w0,w3,w6,w14],[w10,w8,w0,w3,w14],[w54,w8,w0,w3,w14],[w8,w0,w3,w11,w14],[w25,w8,w0,w3,w14],[w8,w52,w3,w14],[w34,w8,w0,w3,w14],[w34,w8,w3,w14],[w8,w0,w30,w3,w14],[w55,w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 35) (nx := s20_x_4) (decHints s20_P 241 [2677425301138637619,2338835312994885913,5843619919820426016,12941956762696818741,14680515956912108850,18110411172484344795,2556726356334785331,2314885393312432931,618184072834048,2305878929906647314,16149375772374839776,86450666647793171,144467315265094226,12412655649169670146,2068360867133270978,12902038664934284820,2167671858341459377,13048354196203838773,17912094]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 11 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 11) (nx := s20_x_5) (decHints s20_P 26 [5404516448969360259,1255267461445125552,123]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 17367271066573271300
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,4,[2,3,0],true),(6148914691236517205,4,[2,1,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,8,13],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,256,8192]
def s21_QM : List Nat := [1,8,32,64,512,1024]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 3 3 63 3 6 64 4161 262143 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2]]
def s21_d_5 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 15 [16150436364642489056,7714]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 6004515824832107348
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18374966859414961920,3,[2,0,1],true) := mkSlice (w := 8) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,0,1],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,4,8,9,12,14],[0,1,3,5,10,11,13,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,16,256,512,4096,16384]
def s22_QM : List Nat := [1,2,8,32,1024,2048,8192,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 255 6 8 256 1103823438081 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,2,0,3,4]]
def s22_d_4 : List (List Nat) := [[w34,w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [2]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 10 [1092099357153760]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 17162919202641604628
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3472328296227680304,4,[3,0,4],true) := mkSlice (w := 4) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (6124988953138320640,3,[4,1,2],false) := mkSlice (w := 8) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (4919131752989213764,4,[4,3,2],true) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (225176545447116,4,[2,3,0],true) := mkSlice (w := 2) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (3689348814741910323,5,[3,4,2,0],false) := mkSlice (w := 0) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (6148914691236517205,7,[4,3,2,1],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (3674993371882992384,3,[4,0,2],false) := mkSlice (w := 8) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (23925738098196565,4,[4,2,1],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (4222189076152335,3,[0,4,1],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (67555025218437360,4,[0,4,1],true) := mkSlice (w := 4) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_14 : SliceProp true s23_R s23_T (71777214294589695,7,[2,0,1,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_15 : SliceProp true s23_R s23_T (281470681808895,6,[0,1,3,2],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_16 : SliceProp true s23_R s23_T (17361376567555522560,3,[1,3,0],false) := mkSlice (w := 20) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_17 : SliceProp true s23_R s23_T (5787213827046133840,3,[3,1,4],true) := mkSlice (w := 4) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_18 : SliceProp true s23_R s23_T (71776119077928960,3,[2,1,0],false) := mkSlice (w := 16) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_19 : SliceProp true s23_R s23_T (17361641481138401520,6,[3,0,1,4],true) := mkSlice (w := 4) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(93823560602965,4,[3,1,2],false),(3472328296227680304,4,[3,0,4],true),(6124988953138320640,3,[4,1,2],false),(1095216660735,4,[0,1,2],false),(4919131752989213764,4,[4,3,2],true),(9838263505978427528,3,[2,3,4],false),(225176545447116,4,[2,3,0],true),(3689348814741910323,5,[3,4,2,0],false),(6148914691236517205,7,[4,3,2,1],false),(3674993371882992384,3,[4,0,2],false),(23925738098196565,4,[4,2,1],false),(4222189076152335,3,[0,4,1],false),(67555025218437360,4,[0,4,1],true),(14355442858917939,4,[2,0,4],false),(71777214294589695,7,[2,0,1,4],false),(281470681808895,6,[0,1,3,2],false),(17361376567555522560,3,[1,3,0],false),(5787213827046133840,3,[3,1,4],true),(71776119077928960,3,[2,1,0],false),(17361641481138401520,6,[3,0,1,4],true)]
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_19
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[]),(5,[]),(3,[(3,0,1)]),(1,[(3,0,1)]),(0,[(3,0,1)]),(6,[(1,0,2)]),(1,[(1,0,2)]),(7,[(1,0,1)]),(8,[(3,1,3)]),(7,[]),(9,[]),(10,[]),(8,[]),(11,[]),(12,[]),(3,[]),(6,[]),(7,[(0,0,3)]),(13,[]),(4,[(1,0,2)]),(12,[(2,1,2),(1,0,2)]),(14,[]),(14,[(1,1,2)]),(15,[]),(14,[(1,1,2),(0,2,3)]),(16,[]),(15,[(3,0,1),(2,4,2)]),(12,[(1,0,2)]),(10,[(2,0,2),(3,3,1)]),(10,[(3,0,1)]),(8,[(0,2,3),(1,4,0)]),(1,[(2,0,2)]),(14,[(0,0,2),(1,4,1)]),(8,[(3,2,3)]),(14,[(0,0,2),(1,1,2)]),(14,[(1,1,2),(2,0,2)]),(6,[(1,1,2)]),(14,[(3,2,3),(1,1,2)]),(14,[(1,1,2),(1,1,3)]),(15,[(2,1,2)]),(6,[(3,1,2)]),(12,[(1,1,2)]),(17,[]),(8,[(3,1,2),(3,4,3)]),(8,[(0,2,3),(1,0,2)]),(8,[(0,2,3),(3,0,2)]),(8,[(3,1,3),(3,4,2)]),(8,[(3,1,2),(0,1,3)]),(8,[(3,0,2),(3,1,3)]),(14,[(3,1,2)]),(8,[(3,1,3),(0,0,3)]),(15,[(3,0,1)]),(8,[(3,1,3),(1,4,0)]),(14,[(1,1,2),(1,4,3)]),(18,[]),(8,[(1,1,2),(0,4,3)]),(8,[(1,1,2),(2,4,0)]),(8,[(1,0,2),(0,4,3)]),(8,[(3,0,2),(3,4,3)]),(13,[(2,0,2)]),(14,[(3,1,2),(1,4,3)]),(8,[(1,0,1),(0,4,2)]),(14,[(2,0,1),(1,4,2)]),(14,[(0,0,2)]),(14,[(2,0,2)]),(10,[(1,0,2)]),(10,[(2,0,2)]),(14,[(1,2,3),(2,4,1)]),(14,[(2,0,3)]),(8,[(3,1,2),(1,0,2)]),(8,[(3,1,2),(3,0,2)]),(14,[(1,0,3)]),(19,[]),(14,[(2,0,3),(1,4,1)]),(10,[(0,0,1)]),(15,[(2,1,2),(1,4,0)]),(14,[(1,1,3),(2,4,2)]),(19,[(3,1,3)]),(8,[(3,2,3),(1,4,0)]),(8,[(3,0,2),(0,4,3)]),(8,[(0,2,3)]),(12,[(2,1,2)]),(0,[(1,0,1)]),(14,[(2,0,3),(1,4,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(8,[(3,0,3)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(8,[(1,0,2)]),(8,[(3,0,2)]),(8,[(1,0,1)]),(14,[(2,0,1)]),(14,[(2,2,3)]),(14,[(1,2,3)]),(14,[(1,1,3)]),(8,[(3,2,3),(3,0,2)]),(14,[(2,0,2),(1,4,1)]),(8,[(1,0,3),(1,0,2)]),(8,[(3,0,3),(3,4,2)]),(8,[(1,1,2),(3,0,2)]),(8,[(3,1,2),(1,4,0)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,4,12,13,14,15,17,18,19,21,25,26,27,29,30,31],[0,1,3,5,6,7,8,9,10,11,16,20,22,23,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,16,4096,8192,16384,32768,131072,262144,524288,2097152,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,2,8,32,64,128,256,512,1024,2048,65536,1048576,4194304,8388608,16777216,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 106 106 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[1,13,4,2,19,20,27,16,25,29,0,17,18,5,76,12],[14,26,43,10,15,11,55,31,53,9,22,7,58,67,34,84],[72,94,45,46,75,98,68,96,36,81,92,38,99,8,63,3],[106,40,110,107,50,93,109,116,124,129,35,117,95,97,118,119],[125,139,56,112,115,30,141,37,49,330,332,87,6,111,113,114],[120,122,130,131,136,28,142,42,121,126,127,135,54,77,352,393],[91,108,128,137,143,33,41,150,271,311,317,334,85,123,132,133],[134,140,151,159,160,176,185,188,189,213,252,260,263,293,298,318],[323,329,366,390,90,23,138,144,148,149,152,153,155,157,161,171],[178,179,180,52,182,183,194,204,210,211,223,239,241,57,255,62],[64,268,269,272,273,278,281,284,286,294,295,304,71,319,322,326],[79,333,339,357,364,373,375,392,396,397,419,39,44,145,146,156],[158,162,163,164,167,168,170,173,175,181,187,190,191,193,195,200],[201,203,214,215,219,220,224,225,228,229,234,242,253,264,266,267],[270,276,277,280,285,291,292,300,303,306,308,315,74,324,327,331],[344,345,346,348,349,350,356,358,359,361,362,363,368,369,378,379],[382,385,391,394,400,401,402,404,405,414,416]]
def s23_d_3 : List (List Nat) := [[w66,w33,w67,w9],[w66,w68,w67,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4_0 : List (List Nat) := [[w69,w67,w9,w14,w24],[w70,w66,w71,w9,w14],[w72,w9,w3,w14,w24],[w33,w67,w9,w73,w24],[w67,w9,w14,w73,w74],[w66,w67,w9,w3,w14],[w68,w67,w9,w73,w24],[w75,w67,w9,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 13 [2941516092725550346,0]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w66,w67,w9,w14],[w66,w9,w3,w76],[w33,w44,w9,w73,w74],[w66,w33,w44,w9,w3],[w70,w66,w33,w0,w9],[w77,w9,w3,w14,w78],[w79,w80,w81,w3,w24],[w70,w80,w81,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 15 [13318501656215366400,102474917736674]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_2 : List (List Nat) := [[w42,w8,w82,w3,w24],[w22,w42,w83,w3,w24],[w67,w84,w9,w14,w74],[w8,w67,w9,w14,w85],[w86,w67,w9,w14,w24],[w79,w8,w87,w3,w24],[w79,w44,w8,w3,w85],[w79,w33,w44,w8,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_2 : LevelN true s23_T 4 s23_d_4_2 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 1 [12]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_3 : List (List Nat) := [[w79,w44,w8,w3,w88],[w89,w79,w44,w8,w74],[w79,w90,w8,w3,w24],[w79,w44,w8,w3,w91],[w79,w0,w92,w3,w93],[w70,w79,w8,w94,w24],[w89,w95,w0,w3,w24],[w95,w0,w96,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_3 : LevelN true s23_T 4 s23_d_4_3 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 2 [11532]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_4 : List (List Nat) := [[w79,w95,w97,w3,w24],[w79,w98,w99,w3,w24],[w79,w100,w99,w3,w24],[w5,w8,w67,w14,w85],[w66,w33,w8,w67,w0],[w66,w68,w8,w67,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_4 : LevelN true s23_T 4 s23_d_4_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 2 [36189]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := ((s23_d_4_0 ++ s23_d_4_1) ++ (s23_d_4_2 ++ (s23_d_4_3 ++ s23_d_4_4)))
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append (LevelN_append s23_l_4_0 s23_l_4_1) (LevelN_append s23_l_4_2 (LevelN_append s23_l_4_3 s23_l_4_4)))
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 38 = s23_d_4.length := rfl
def s23_d_5_0 : List (List Nat) := [[w9,w101,w6,w14,w24],[w67,w9,w6,w14,w24],[w102,w9,w3,w14,w24],[w9,w3,w6,w14,w76,w24],[w9,w3,w6,w76,w24],[w69,w44,w9,w3,w14,w24],[w79,w0,w81,w3,w24],[w103,w0,w81,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 55 [601342716424674,3675538318038262274,12865415486892007938,3878629191092751146,74252]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w0,w9,w104,w6,w14,w24],[w105,w9,w3,w14,w73],[w71,w9,w14,w73,w24,w74],[w70,w71,w9,w14,w73,w24],[w66,w71,w9,w3,w14,w24],[w33,w25,w9,w3,w73,w24],[w106,w9,w3,w14,w73,w24],[w67,w9,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 31 [411183357155863179,12684628469105207968,2447653671733467957]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 : List (List Nat) := [[w67,w9,w14,w73,w24],[w9,w3,w76,w73,w24],[w33,w44,w9,w3,w73,w24],[w44,w9,w3,w14,w73,w74],[w66,w44,w9,w3,w14],[w0,w9,w96,w3,w73,w24],[w0,w107,w9,w3,w73,w24],[w33,w0,w9,w73,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 70 [2461917799790415693,2644248473950101024,3690475013241261483,15550946889624162554,12123158076873484,11786188111051094698,1954762006054382379,205]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_3 : List (List Nat) := [[w70,w33,w0,w9,w73,w24],[w66,w33,w0,w9,w3,w24],[w0,w108,w3,w14,w73,w24],[w0,w83,w3,w14,w73,w24],[w70,w66,w0,w9,w3,w14],[w80,w71,w3,w14,w24,w109],[w9,w3,w14,w110,w24,w109],[w111,w9,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_3 : LevelN true s23_T 5 s23_d_5_3 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 14 [12875845142254391104,44345391314]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_4 : List (List Nat) := [[w71,w9,w3,w14,w109,w78],[w71,w9,w3,w14,w24,w112],[w77,w71,w9,w3,w14,w24],[w9,w113,w3,w14,w24,w109],[w42,w33,w9,w3,w24,w109],[w42,w114,w9,w3,w24],[w94,w9,w3,w14,w24,w109],[w0,w9,w3,w14,w78,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_4 : LevelN true s23_T 5 s23_d_5_4 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 18 [11182449148964852751,7393439571316211]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_5 : List (List Nat) := [[w79,w8,w0,w3,w78],[w8,w0,w115,w3,w14,w78],[w80,w81,w9,w3,w14,w24],[w80,w81,w3,w14,w24],[w105,w81,w9,w3,w14],[w103,w71,w9,w3,w14,w24],[w79,w71,w81,w9,w3,w24],[w70,w71,w81,w9,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_5 : LevelN true s23_T 5 s23_d_5_5 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 30 [16992627104018797836,411428459599802603,3365630707458031280,3359]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_6 : List (List Nat) := [[w80,w8,w9,w3,w14,w78],[w79,w80,w8,w71,w3,w24],[w70,w80,w8,w71,w14,w24],[w8,w9,w14,w110,w24,w74],[w70,w8,w9,w14,w110,w24],[w70,w111,w8,w9,w14,w24],[w70,w8,w71,w9,w14,w78],[w71,w9,w3,w14,w78,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_6 : LevelN true s23_T 5 s23_d_5_6 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 9 [1147104890348240817,4]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_7 : List (List Nat) := [[w79,w8,w71,w9,w3,w78],[w105,w8,w81,w9,w3,w14],[w33,w105,w8,w9,w3,w14],[w8,w71,w9,w96,w14,w24],[w79,w8,w71,w9,w116,w24],[w79,w8,w71,w9,w96,w24],[w98,w71,w9,w3,w14,w24],[w8,w71,w83,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_7 : LevelN true s23_T 5 s23_d_5_7 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 12 [8481890536669665871,10636044]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_8 : List (List Nat) := [[w70,w98,w71,w9,w14,w24],[w70,w8,w71,w83,w14,w24],[w8,w50,w9,w113,w14,w24],[w8,w9,w113,w3,w24,w117],[w22,w42,w9,w3,w24,w118],[w42,w95,w9,w3,w14,w24],[w42,w8,w107,w9,w3,w24],[w42,w8,w9,w3,w24,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_8 : LevelN true s23_T 5 s23_d_5_8 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 8 [420658562106]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_9 : List (List Nat) := [[w70,w42,w33,w8,w9,w24],[w119,w8,w9,w3,w14,w24],[w42,w98,w9,w3,w14,w24],[w42,w8,w83,w3,w14,w24],[w42,w8,w9,w104,w3,w24],[w33,w106,w8,w9,w14,w24],[w79,w8,w43,w96,w3,w24],[w31,w43,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_9 : LevelN true s23_T 5 s23_d_5_9 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 10 [3871042557382448155]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_10 : List (List Nat) := [[w67,w84,w9,w3,w14,w24],[w8,w67,w9,w14,w23,w24],[w33,w8,w67,w9,w14,w24],[w8,w67,w9,w14,w74],[w67,w84,w9,w14,w24],[w8,w67,w9,w14,w120,w24],[w68,w8,w67,w9,w14,w24],[w9,w3,w76,w121,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_10 : LevelN true s23_T 5 s23_d_5_10 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 56 [13641669537817231527,384218843583613661,3030393868855923170,2886619409662749470,18027408724344023843,144]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_11 : List (List Nat) := [[w79,w44,w8,w3,w23,w24],[w79,w33,w44,w8,w3,w24],[w79,w44,w8,w3,w14,w74],[w89,w79,w44,w8,w3,w24],[w79,w44,w8,w3,w116,w24],[w122,w79,w44,w8,w3,w24],[w79,w44,w8,w96,w3,w24],[w79,w44,w8,w3,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_11 : LevelN true s23_T 5 s23_d_5_11 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 28 [17081288445418065695,874612580041224747,888705321924908095,85]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_12 : List (List Nat) := [[w8,w87,w9,w3,w14,w24],[w44,w8,w9,w3,w14,w85],[w33,w44,w8,w9,w14,w74],[w79,w0,w50,w81,w3,w24],[w79,w8,w0,w50,w116,w24],[w79,w8,w0,w50,w96,w24],[w0,w81,w3,w14,w24,w123],[w8,w0,w14,w124,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_12 : LevelN true s23_T 5 s23_d_5_12 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 10 [15913239713269358375,1214]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_13 : List (List Nat) := [[w89,w8,w0,w14,w24,w74],[w12,w8,w0,w96,w14,w24],[w79,w12,w8,w0,w96,w24],[w79,w8,w94,w9,w3,w24],[w79,w8,w0,w125,w3,w24],[w79,w8,w0,w107,w3,w24],[w79,w0,w9,w3,w93],[w8,w0,w96,w3,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_13 : LevelN true s23_T 5 s23_d_5_13 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 22 [6571679068959455307,14028927453419081951,726921904]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_14 : List (List Nat) := [[w79,w95,w0,w3,w14,w24],[w79,w8,w94,w3,w24],[w70,w79,w8,w0,w23,w24],[w126,w79,w8,w0,w3,w24],[w79,w8,w0,w3,w24,w85],[w79,w33,w8,w0,w24,w74],[w70,w79,w33,w8,w0,w24],[w8,w0,w3,w14,w127,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_14 : LevelN true s23_T 5 s23_d_5_14 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 21 [12695369107706678323,7776908171398620338,12300]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_15 : List (List Nat) := [[w128,w8,w0,w3,w14,w24],[w79,w98,w0,w3,w14,w24],[w79,w8,w129,w3,w24],[w79,w8,w0,w104,w3,w24],[w79,w130,w0,w3,w24],[w79,w8,w0,w3,w24,w88],[w89,w8,w0,w3,w24,w131],[w89,w79,w8,w0,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_15 : LevelN true s23_T 5 s23_d_5_15 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 14 [896764641808682038,34880590322]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_16 : List (List Nat) := [[w70,w89,w79,w8,w0,w24],[w132,w79,w8,w0,w3,w24],[w79,w8,w0,w3,w24,w133],[w70,w122,w79,w8,w0,w24],[w8,w0,w96,w3,w24,w131],[w134,w8,w0,w96,w3,w24],[w79,w8,w0,w3,w24,w91],[w135,w79,w8,w0,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_16 : LevelN true s23_T 5 s23_d_5_16 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 19 [17307087913635946277,3110332869315464066,438859]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_17 : List (List Nat) := [[w79,w95,w0,w3,w24,w131],[w79,w95,w0,w3,w24],[w79,w8,w97,w3,w24,w131],[w79,w8,w0,w136,w3,w24],[w79,w8,w0,w137,w3,w24],[w79,w8,w0,w3,w127,w24],[w79,w8,w138,w3,w24],[w79,w128,w8,w0,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_17 : LevelN true s23_T 5 s23_d_5_17 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 21 [3654723401502379851,13890522005849713965,86314016]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_18 : List (List Nat) := [[w70,w79,w98,w0,w3,w24],[w79,w98,w0,w3,w24],[w70,w79,w8,w99,w3,w24],[w79,w8,w99,w3,w24],[w139,w98,w0,w3,w14],[w70,w8,w94,w9,w14,w24],[w8,w0,w140,w3,w14,w24],[w141,w0,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_18 : LevelN true s23_T 5 s23_d_5_18 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 14 [4566917009502055243,69519090214]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_19 : List (List Nat) := [[w8,w0,w82,w3,w14,w24],[w8,w0,w142,w3,w14,w24],[w98,w99,w9,w3,w14,w24],[w44,w8,w3,w14,w93],[w70,w143,w8,w71,w14,w24],[w33,w5,w8,w67,w14,w24],[w5,w8,w67,w14,w120,w24],[w68,w5,w8,w67,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_19 : LevelN true s23_T 5 s23_d_5_19 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 18 [16865709441499226609,194592334938384]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_20 : List (List Nat) := [[w44,w5,w8,w3,w14,w85],[w70,w144,w5,w8,w3,w24],[w145,w8,w0,w101,w14,w24],[w69,w8,w67,w0,w14,w24],[w145,w146,w8,w0,w3,w24],[w27,w81,w3,w14,w24],[w0,w81,w3,w14,w24,w147],[w8,w148,w0,w3,w14,w149]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_20 : LevelN true s23_T 5 s23_d_5_20 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 6 [16174288091919]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_21 : List (List Nat) := [[w150,w8,w3,w14,w24],[w8,w0,w151,w3,w14,w24],[w8,w0,w3,w152,w24,w147],[w42,w44,w8,w3,w153,w24],[w154,w42,w8,w0,w3,w24],[w155,w0,w3,w14,w153,w24],[w8,w156,w0,w3,w14],[w98,w0,w3,w14,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_21 : LevelN true s23_T 5 s23_d_5_21 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 4 [164017]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_22 : List (List Nat) := [[w8,w0,w101,w14,w24,w147],[w8,w0,w3,w14,w157,w24],[w42,w44,w8,w3,w14,w147],[w155,w0,w3,w14,w147],[w8,w67,w0,w14,w147],[w8,w158,w0,w3,w14,w147],[w0,w159,w3,w14,w24,w147],[w8,w0,w3,w160,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_22 : LevelN true s23_T 5 s23_d_5_22 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 11 [756509802469680]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_23 : List (List Nat) := [[w161,w8,w0,w3,w14,w24],[w8,w162,w0,w3,w14,w78],[w42,w10,w8,w0,w104,w24],[w33,w0,w163,w3,w73,w24],[w0,w164,w3,w14,w73,w24],[w165,w0,w3,w14,w73,w78],[w166,w0,w3,w14,w73,w24],[w165,w0,w3,w167,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_23 : LevelN true s23_T 5 s23_d_5_23 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 4 [28904267]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_24 : List (List Nat) := [[w66,w0,w81,w3,w14,w24],[w168,w0,w3,w14,w73,w78],[w8,w0,w3,w14,w169,w78],[w70,w66,w8,w71,w0,w14],[w8,w72,w0,w3,w14,w24],[w70,w8,w0,w167,w73,w24],[w0,w170,w171,w3,w14,w24],[w8,w0,w3,w172,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_24 : LevelN true s23_T 5 s23_d_5_24 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 12 [1740130857320565522,9]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_25 : List (List Nat) := [[w33,w155,w0,w3,w73,w24],[w155,w0,w171,w3,w14,w24],[w33,w8,w0,w73,w173,w74],[w174,w8,w0,w3,w14,w24],[w33,w8,w67,w0,w73,w24],[w8,w67,w0,w14,w73,w74],[w66,w8,w67,w0,w3,w14],[w68,w8,w67,w0,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_25 : LevelN true s23_T 5 s23_d_5_25 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 16 [36144258612176,3423002562921635627,9]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_26 : List (List Nat) := [[w75,w8,w67,w0,w14,w24],[w66,w8,w67,w0,w14],[w8,w0,w171,w3,w76,w24],[w66,w8,w0,w3,w76],[w33,w44,w8,w0,w73,w74],[w66,w33,w44,w8,w0,w3],[w8,w0,w3,w175,w14,w24],[w44,w8,w0,w3,w14,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_26 : LevelN true s23_T 5 s23_d_5_26 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 40 [2368659209164288098,10589275824076792496,4914430990456924996,792650791377751348]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_27 : List (List Nat) := [[w33,w98,w0,w3,w73,w24],[w70,w33,w98,w0,w73,w24],[w70,w33,w8,w0,w177,w24],[w70,w33,w8,w0,w178,w24],[w70,w66,w33,w8,w0],[w66,w98,w0,w3,w14],[w0,w81,w3,w14,w109,w78],[w105,w0,w81,w3,w14,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_27 : LevelN true s23_T 5 s23_d_5_27 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 26 [17984159404505817241,1842731707663003440,337]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_28 : List (List Nat) := [[w77,w0,w81,w3,w14,w24],[w77,w8,w0,w3,w14,w78],[w105,w8,w0,w3,w14,w112],[w33,w179,w0,w3,w24,w109],[w42,w33,w180,w8,w3,w24],[w42,w8,w0,w181,w3,w24],[w8,w182,w163,w3,w14,w24],[w183,w8,w0,w14,w167,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_28 : LevelN true s23_T 5 s23_d_5_28 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 8 [224211267295767]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_29 : List (List Nat) := [[w184,w8,w0,w3,w14,w24],[w42,w33,w183,w8,w0,w24],[w183,w8,w182,w0,w14,w24],[w8,w0,w113,w3,w185,w24],[w0,w164,w81,w3,w14,w24],[w0,w164,w3,w14,w24,w112],[w165,w0,w81,w3,w14,w78],[w186,w165,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_29 : LevelN true s23_T 5 s23_d_5_29 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 9 [871902545718]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_30 : List (List Nat) := [[w187,w8,w0,w3,w14,w24],[w165,w8,w0,w3,w14,w188],[w8,w189,w0,w3,w14,w78],[w33,w190,w8,w0,w3,w24],[w8,w0,w191,w3,w14,w24],[w8,w0,w192,w3,w14,w24],[w0,w81,w3,w14,w78,w112],[w168,w0,w81,w3,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_30 : LevelN true s23_T 5 s23_d_5_30 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 7 [1540375]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_31 : List (List Nat) := [[w8,w0,w81,w3,w193,w24],[w194,w105,w0,w81,w3,w14],[w103,w105,w8,w0,w3,w14],[w105,w195,w0,w81,w3,w14],[w105,w196,w0,w81,w3,w14],[w105,w8,w197,w0,w3,w14],[w105,w8,w67,w0,w81,w14],[w105,w8,w0,w81,w3,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_31 : LevelN true s23_T 5 s23_d_5_31 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 23 [13051067872480308203,6538862783774790942]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_32 : List (List Nat) := [[w0,w198,w81,w3,w14,w78],[w103,w0,w81,w3,w14,w78],[w199,w0,w81,w3,w14,w78],[w0,w200,w81,w3,w14,w78],[w67,w0,w81,w14,w24],[w0,w81,w3,w193,w24],[w105,w0,w81,w3,w14,w112],[w103,w105,w0,w81,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_32 : LevelN true s23_T 5 s23_d_5_32 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 24 [144117435871199548,841024740545768427,246541291]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_33 : List (List Nat) := [[w105,w197,w0,w81,w3,w14],[w105,w67,w0,w81,w14],[w105,w0,w81,w3,w193],[w0,w81,w3,w76,w24],[w0,w81,w3,w152,w24],[w0,w198,w3,w14,w201,w24],[w202,w0,w81,w3,w14,w24],[w0,w81,w3,w14,w24,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_33 : LevelN true s23_T 5 s23_d_5_33 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 27 [16933728931957092843,13311161314989488304,57362701320170282]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_34 : List (List Nat) := [[w186,w0,w198,w3,w14,w24],[w186,w199,w0,w3,w14,w24],[w103,w204,w81,w3,w14,w24],[w103,w205,w81,w3,w14,w24],[w0,w206,w81,w14,w24],[w0,w81,w3,w207,w24],[w208,w0,w81,w3,w14,w24],[w209,w81,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_34 : LevelN true s23_T 5 s23_d_5_34 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 12 [37392289483723]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_35 : List (List Nat) := [[w0,w210,w81,w3,w14,w24],[w0,w211,w81,w3,w14,w24],[w0,w212,w81,w3,w14,w24],[w213,w8,w0,w3,w14,w188],[w70,w111,w8,w0,w24,w117],[w105,w168,w8,w0,w3,w14],[w8,w195,w0,w3,w14,w78],[w8,w67,w0,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_35 : LevelN true s23_T 5 s23_d_5_35 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 14 [5519302878738]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_36 : List (List Nat) := [[w8,w0,w3,w193,w78],[w8,w0,w3,w76,w78],[w8,w98,w0,w3,w14,w78],[w8,w209,w3,w14,w78],[w214,w8,w0,w3,w14,w78],[w215,w8,w0,w3,w14,w78],[w70,w216,w8,w71,w14,w24],[w70,w8,w71,w217,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_36 : LevelN true s23_T 5 s23_d_5_36 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 13 [408513286111292085,85]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_37 : List (List Nat) := [[w70,w8,w0,w218,w167,w24],[w219,w8,w179,w0,w14,w24],[w42,w179,w220,w3,w14,w24],[w33,w44,w8,w179,w3,w24],[w70,w33,w8,w179,w0,w24],[w33,w95,w8,w0,w3,w24],[w219,w119,w8,w0,w14,w24],[w68,w219,w42,w8,w0,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_37 : LevelN true s23_T 5 s23_d_5_37 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 10 [17408844637520]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_38 : List (List Nat) := [[w8,w67,w221,w0,w14,w24],[w68,w42,w8,w67,w0,w24],[w42,w33,w8,w220,w3,w24],[w70,w119,w33,w8,w0,w24],[w70,w42,w33,w8,w209,w24],[w222,w119,w8,w0,w3,w24],[w144,w119,w8,w0,w3,w24],[w119,w8,w0,w3,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_38 : LevelN true s23_T 5 s23_d_5_38 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 10 [28708236169379106]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_39 : List (List Nat) := [[w223,w8,w0,w3,w14,w24],[w222,w42,w8,w209,w3,w24],[w0,w170,w224,w3,w14,w24],[w155,w8,w138,w3,w14,w24],[w155,w8,w99,w3,w14,w24],[w8,w67,w0,w84,w14,w74],[w8,w67,w0,w14,w85],[w86,w8,w67,w0,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_39 : LevelN true s23_T 5 s23_d_5_39 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 10 [18248597850516479960,3615]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_40 : List (List Nat) := [[w8,w0,w3,w76,w85],[w8,w0,w225,w3,w76,w24],[w186,w0,w226,w3,w24],[w0,w227,w226,w3,w14,w24],[w228,w0,w226,w3,w14,w24],[w70,w144,w8,w0,w23,w24],[w126,w144,w8,w0,w3,w24],[w70,w8,w182,w0,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_40 : LevelN true s23_T 5 s23_d_5_40 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 9 [49868397320325939]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_41 : List (List Nat) := [[w70,w144,w33,w8,w0,w24],[w103,w0,w159,w3,w14,w24],[w229,w209,w3,w14,w24],[w8,w230,w3,w14,w24],[w70,w68,w144,w8,w0,w24],[w70,w231,w144,w8,w0,w24],[w144,w8,w0,w232,w3,w24],[w8,w233,w99,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_41 : LevelN true s23_T 5 s23_d_5_41 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 9 [3187143565054645]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_42 : List (List Nat) := [[w234,w0,w235,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_42 : LevelN true s23_T 5 s23_d_5_42 := levelStep_fast (nl := 38) (nx := s23_x_4) (decHints s23_P 4 [789572]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_d_5 : List (List Nat) := (((((s23_d_5_0 ++ s23_d_5_1) ++ (s23_d_5_2 ++ (s23_d_5_3 ++ s23_d_5_4))) ++ ((s23_d_5_5 ++ s23_d_5_6) ++ (s23_d_5_7 ++ (s23_d_5_8 ++ s23_d_5_9)))) ++ (((s23_d_5_10 ++ s23_d_5_11) ++ (s23_d_5_12 ++ (s23_d_5_13 ++ s23_d_5_14))) ++ ((s23_d_5_15 ++ (s23_d_5_16 ++ s23_d_5_17)) ++ (s23_d_5_18 ++ (s23_d_5_19 ++ s23_d_5_20))))) ++ ((((s23_d_5_21 ++ s23_d_5_22) ++ (s23_d_5_23 ++ (s23_d_5_24 ++ s23_d_5_25))) ++ ((s23_d_5_26 ++ (s23_d_5_27 ++ s23_d_5_28)) ++ (s23_d_5_29 ++ (s23_d_5_30 ++ s23_d_5_31)))) ++ (((s23_d_5_32 ++ s23_d_5_33) ++ (s23_d_5_34 ++ (s23_d_5_35 ++ s23_d_5_36))) ++ ((s23_d_5_37 ++ (s23_d_5_38 ++ s23_d_5_39)) ++ (s23_d_5_40 ++ (s23_d_5_41 ++ s23_d_5_42))))))
set_option maxRecDepth 16384 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_5_0 s23_l_5_1) (LevelN_append s23_l_5_2 (LevelN_append s23_l_5_3 s23_l_5_4))) (LevelN_append (LevelN_append s23_l_5_5 s23_l_5_6) (LevelN_append s23_l_5_7 (LevelN_append s23_l_5_8 s23_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s23_l_5_10 s23_l_5_11) (LevelN_append s23_l_5_12 (LevelN_append s23_l_5_13 s23_l_5_14))) (LevelN_append (LevelN_append s23_l_5_15 (LevelN_append s23_l_5_16 s23_l_5_17)) (LevelN_append s23_l_5_18 (LevelN_append s23_l_5_19 s23_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_5_21 s23_l_5_22) (LevelN_append s23_l_5_23 (LevelN_append s23_l_5_24 s23_l_5_25))) (LevelN_append (LevelN_append s23_l_5_26 (LevelN_append s23_l_5_27 s23_l_5_28)) (LevelN_append s23_l_5_29 (LevelN_append s23_l_5_30 s23_l_5_31)))) (LevelN_append (LevelN_append (LevelN_append s23_l_5_32 s23_l_5_33) (LevelN_append s23_l_5_34 (LevelN_append s23_l_5_35 s23_l_5_36))) (LevelN_append (LevelN_append s23_l_5_37 (LevelN_append s23_l_5_38 s23_l_5_39)) (LevelN_append s23_l_5_40 (LevelN_append s23_l_5_41 s23_l_5_42))))))
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 337 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := [[w9,w3,w6,w14,w18,w24],[w44,w9,w3,w6,w14,w24],[w0,w50,w9,w6,w14,w24],[w0,w81,w9,w3,w14,w24],[w0,w81,w3,w14,w24],[w0,w51,w9,w3,w6,w24],[w79,w0,w9,w3,w6,w14,w24],[w79,w0,w9,w3,w6,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 197 [26212359204901378,8586680856578367536,13629633007929065984,3315179367692247677,144150381072089631,2387208978533711904,3124138556900053505,1106516465145733355,14636151099802970920,194533482407090987,12838832745050000222,14649025614370877996,12818050254459679435,14653388419220422332,12877395295747136299,13988393896885929140,5417463286896206368,15412043]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w69,w0,w9,w3,w14,w24],[w145,w0,w9,w3,w14,w24],[w0,w9,w3,w6,w14,w24,w117],[w71,w9,w3,w14,w73,w24],[w25,w9,w3,w14,w73,w24],[w43,w9,w3,w14,w73,w24],[w44,w9,w3,w14,w73,w24],[w0,w50,w9,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 187 [6614380992236557072,6614417800455782448,16999699973250177792,16207048371223616375,13599938497098083233,6582861534911115784,13381801676981283855,1250608237852187561,17704248337382791949,11716959006677432112,12835263400626946530,13450619664282265298,13411457300589324729,18239334568830312453,3038155008701837921,11893726093098754338,7721155350365973026,13314907]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_2 : List (List Nat) := [[w12,w0,w9,w3,w14,w73,w24],[w79,w0,w9,w3,w73,w24],[w33,w0,w9,w3,w73,w24],[w0,w9,w3,w14,w73,w24,w74],[w70,w0,w9,w3,w14,w73,w24],[w0,w9,w3,w14,w24,w236],[w66,w0,w9,w3,w14,w24],[w71,w9,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 193 [13021226078527926487,5437172186952873654,7720773173991594827,15181848415461657358,7740406766960489270,698129366260346887,699263043508198299,18219346770142353840,6587619615596239696,70283756424245760,3687140995943046976,1459936071274115498,13383185189176295700,30696831639591705,11199661701528001399,5105320695684053659,13060277849405270827,6354458068432124345,6531977995296791375,9670595613888798]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_3 : List (List Nat) := [[w42,w9,w3,w14,w24,w109],[w0,w9,w3,w14,w23,w24,w109],[w33,w0,w9,w3,w14,w24,w109],[w114,w0,w9,w3,w14,w24],[w8,w0,w9,w3,w14,w78],[w79,w8,w71,w0,w3,w24],[w71,w81,w9,w3,w14,w24],[w80,w8,w71,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_3 : LevelN true s23_T 6 s23_d_6_3 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 184 [1879498764394362267,12760863212488182618,15218460630599057911,17293871288179987186,1374542414612312706,6571727956270389498,12291153621541843343,1230909496140299295,5770540223894870784,17705162752967705873,12928486070320756024,9291139660171185446,887809512053191243,6135346085526583541,16283610960702150433,1106578189305708209,1179678463582303222,18425819327817241841,21]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_4 : List (List Nat) := [[w80,w8,w71,w3,w14,w24],[w8,w9,w3,w14,w110,w24],[w111,w8,w9,w3,w14,w24],[w8,w71,w9,w3,w14,w24,w78],[w8,w71,w9,w3,w14,w78],[w105,w8,w71,w9,w3,w14],[w105,w8,w9,w3,w14],[w8,w71,w51,w9,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_4 : LevelN true s23_T 6 s23_d_6_4 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 208 [80588811058356705,17298609344563692976,10517936164965454152,17464733065246748883,2368637703508267352,3674956352990679071,4327176660258207791,666257121246169935,6582855354354483474,2283354220597068639,80590255235794257,1270485888153883989,15130705055825899521,11606161413754474500,5766202541006823904,15141941014328003918,3436476117434442272,6132532758257317154]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_5 : List (List Nat) := [[w79,w8,w71,w9,w3,w14,w24],[w79,w8,w71,w9,w3,w24],[w33,w8,w71,w9,w3,w14,w24],[w8,w71,w9,w14,w24,w74],[w70,w8,w71,w9,w3,w14,w24],[w70,w8,w71,w9,w14,w24],[w8,w71,w9,w3,w14,w24,w117],[w79,w29,w8,w0,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_5 : LevelN true s23_T 6 s23_d_6_5 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 148 [3628576774930051346,11592020057303158099,2471109224630556918,6237294315281994252,12840093169891721813,1007911178924677937,6133342350912541955,1004885640854459648,2724954366163290778,940977375567369506,6410109863297220848,5991391959652980799,2645214723610195153,2459178586408535218,21797]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_6 : List (List Nat) := [[w8,w9,w3,w14,w237,w24],[w33,w25,w8,w9,w3,w14,w24],[w8,w9,w101,w3,w14,w24],[w8,w9,w113,w3,w14,w24],[w42,w8,w9,w3,w14,w24,w118],[w42,w8,w50,w9,w3,w14,w24],[w42,w33,w8,w9,w3,w24],[w70,w42,w8,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_6 : LevelN true s23_T 6 s23_d_6_6 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 149 [2531955859393491424,14633045468348678219,2881019549367409442,3696933167010533415,1978095862240531,16071581095749546127,23363633451830432,5421947882390407411,17992279853352308111,16144057427450513933,3696104316406533618,223787932725257203,1612101682047164190,17888076437012133727,1442296965]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_7 : List (List Nat) := [[w42,w8,w9,w3,w24,w117],[w106,w8,w9,w3,w14,w24],[w8,w9,w3,w14,w39,w24],[w79,w8,w43,w3,w14,w24],[w79,w8,w43,w3,w24],[w33,w8,w43,w9,w3,w14,w24],[w8,w67,w9,w3,w14,w24],[w8,w67,w9,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_7 : LevelN true s23_T 6 s23_d_6_7 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 222 [16380493207845448619,12919478829502421793,10805318878997728052,2522315232160167603,382899814736593168,8319119586696911455,5842098053656687925,1365186975208903459,6560796818494788338,16510529467334941215,2442511264908363185,2675471473206186581,3680201697027826405,2858393744535347035,3251354850335793159,5574934435753831973,419948593403920271,2243403607385436709,1004759346252688934,6476833073095068940,30]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_8 : List (List Nat) := [[w8,w9,w3,w14,w76,w24],[w8,w9,w3,w76,w24],[w79,w44,w8,w3,w14,w24],[w79,w44,w8,w3,w24],[w44,w8,w9,w3,w14,w23,w24],[w33,w44,w8,w9,w3,w14,w24],[w44,w8,w9,w3,w14,w74],[w0,w50,w81,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_8 : LevelN true s23_T 6 s23_d_6_8 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 170 [8296530185218151099,4264709982402073459,2401354643126727411,3647690445251818171,3324979468916040498,1306665334602543949,6895839933846672674,2514499589888752123,13897945782302072702,6151395502138411511,13897866527229957535,6241745761570517002,2187728221671506931,5832971124639466752,6482017829134553098,2305968495286153221,230743819]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_9 : List (List Nat) := [[w8,w0,w9,w3,w14,w124,w24],[w89,w8,w0,w9,w3,w14,w24],[w8,w0,w50,w51,w3,w24],[w79,w8,w0,w50,w3,w14,w24],[w79,w8,w0,w50,w3,w24],[w0,w50,w81,w3,w14,w24],[w8,w0,w3,w14,w124,w24],[w89,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_9 : LevelN true s23_T 6 s23_d_6_9 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 161 [1664087416114386731,3296830790816870839,9376693310348987170,5814345397210450699,7724635824641802293,18162452976590599859,2460293674707055179,2460410477561389580,12735247510131446757,66158770223365296,3508888033937109024,10620385886541415298,3509174310680990582,15416018546235685219,45835]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_10 : List (List Nat) := [[w8,w0,w50,w3,w14,w24,w123],[w8,w0,w3,w14,w24,w123],[w238,w8,w0,w3,w14,w24],[w8,w0,w50,w14,w24,w74],[w70,w8,w0,w50,w14,w24],[w8,w0,w50,w3,w14,w24,w117],[w8,w0,w9,w3,w14,w239,w24],[w79,w12,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_10 : LevelN true s23_T 6 s23_d_6_10 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 126 [10922671704640639199,10385346173183808183,5870742390361523077,1574721931024247,6227738438116040747,802292403467759696,795729762114217510,12984799750056726710,9469692541716712309,12913707711262635696,6]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_11 : List (List Nat) := [[w79,w12,w8,w0,w3,w24],[w8,w0,w3,w14,w152,w24],[w8,w0,w3,w152,w24],[w8,w0,w240,w3,w14,w24],[w8,w0,w9,w96,w3,w14,w24],[w79,w8,w0,w9,w3,w23,w24],[w79,w33,w8,w0,w9,w3,w24],[w241,w79,w0,w9,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_11 : LevelN true s23_T 6 s23_d_6_11 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 181 [2644968537577961139,16510795196736349362,8206496563973898785,12912016409566060656,7293075149186891952,4477460813478830883,5993816884623106611,9453656028813095539,17435410337340155955,794516490318569234,4560786499142991455,5416563714922356526,12838437950558774067,1006223231675709106,13889764579705826189,10926998646207664]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_12 : List (List Nat) := [[w89,w79,w8,w0,w9,w3,w24],[w79,w8,w0,w9,w3,w116,w24],[w122,w79,w8,w0,w9,w3,w24],[w79,w8,w0,w9,w96,w3,w24],[w79,w8,w0,w3,w116,w14,w24],[w79,w8,w0,w96,w3,w14,w24],[w8,w0,w96,w3,w14,w24],[w79,w8,w0,w3,w14,w24,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_12 : LevelN true s23_T 6 s23_d_6_12 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 104 [12732534358161967915,1004983770101757105,5416505606417353964,3101745443700866623,16079735694770483787,7724529894676103104,8302020010619988787,13092160390341185648,10844864865806531024,3511067040896191337,7724560369680599907,14003]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_13 : List (List Nat) := [[w8,w0,w3,w14,w24,w131],[w134,w8,w0,w3,w14,w24],[w79,w8,w0,w3,w23,w24],[w79,w33,w8,w0,w3,w24],[w79,w8,w0,w3,w14,w24,w74],[w70,w79,w8,w0,w3,w14,w24],[w79,w8,w0,w3,w24,w117],[w89,w79,w8,w0,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_13 : LevelN true s23_T 6 s23_d_6_13 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 226 [9908453073499952947,6364489011336663682,8607248676549710723,4131266864645931795,3797461528308555317,13501523617633661708,4454305453046810294,10592528446032904243,12737062977423684787,4176443510852892342,14551133752009555807,3944976304376692959,4471497817212269419,11457358332863820363,7149074141743200762,6148340606061196131,879303578700995059,3954405884229282667,4166687597771666611,3513664448843210975,16094754517245890035,16382432]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_14 : List (List Nat) := [[w79,w8,w0,w3,w116,w24],[w122,w79,w8,w0,w3,w24],[w79,w8,w0,w96,w3,w24],[w79,w8,w0,w3,w24,w131],[w134,w79,w8,w0,w3,w24],[w79,w8,w0,w3,w24,w74],[w70,w79,w8,w0,w3,w24],[w33,w8,w0,w3,w14,w24,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_14 : LevelN true s23_T 6 s23_d_6_14 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 207 [5416505494389665987,16072263717920443435,3700798767404103360,17348725905707184971,3689922406214845337,16000709791842241548,878416383846321821,11334325832773460191,17920068500771484267,6147817076786803529,6148350198192595167,17488799742221568819,5696480362351353610,17349537980706370155,12913143070482172950,17356645106642661604,17678092195429954870,13254339103875177997,888791591499903668,16504660352431616223,17632462228829450433,17897233510916140813,17722775187906841477,6764652904961561882,987031322037294]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_15 : List (List Nat) := [[w8,w0,w243,w3,w14,w24],[w244,w8,w0,w3,w14,w24],[w244,w8,w0,w3,w24],[w139,w33,w8,w0,w3,w14,w24],[w139,w70,w8,w0,w3,w14],[w8,w94,w9,w3,w14,w24],[w8,w0,w125,w9,w3,w14,w24],[w8,w0,w125,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_15 : LevelN true s23_T 6 s23_d_6_15 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 193 [9455358137489041191,253090479377548624,2536122766927802544,3620389654671552293,2531906256295967026,3595313022830322467,6133902837492691381,2709459494025908229,78556906533283218,1376747848731775184,11474678379467575600,822759152616931337,795729829776422815,12936602060757102961,12094738622512]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_16 : List (List Nat) := [[w70,w8,w0,w9,w14,w23,w24],[w126,w8,w0,w9,w3,w14,w24],[w31,w0,w9,w3,w14,w24],[w8,w0,w107,w9,w3,w14,w24],[w8,w0,w9,w3,w14,w24,w85],[w222,w8,w0,w9,w3,w14,w24],[w33,w8,w0,w9,w14,w24,w74],[w70,w33,w8,w0,w9,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_16 : LevelN true s23_T 6 s23_d_6_16 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 99 [2822512322329658223,17636955890187707025,8156321372798508301,14684887154287226887,8298780531529301811,11464875174312506097,17591458106261339320,8264698099052571917,6846389732473250578,17780034635498967485,13399429311201217411,452]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_17 : List (List Nat) := [[w33,w8,w0,w9,w3,w24,w117],[w8,w138,w9,w3,w14,w24],[w8,w0,w108,w3,w14,w24],[w245,w8,w0,w9,w3,w14,w24],[w70,w98,w0,w9,w3,w14,w24],[w98,w0,w9,w3,w14,w24],[w70,w8,w99,w9,w3,w14,w24],[w8,w99,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_17 : LevelN true s23_T 6 s23_d_6_17 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 166 [1663824099537853235,16226492638792364033,6165161763853893665,16083462581474301696,3712338657514183984,12908215368572884328,17336893681041671601,1346905708026596280,12249891228687601963,804924381975460495,1005394390453783339,359989863266200511,8176834813628064879,3464698946196078865,383280250111394321]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_18 : List (List Nat) := [[w70,w8,w0,w83,w3,w14,w24],[w8,w0,w83,w3,w14,w24],[w8,w0,w9,w3,w14,w218,w24],[w8,w129,w9,w3,w14,w24],[w8,w0,w9,w104,w3,w14,w24],[w8,w0,w3,w14,w24,w149],[w8,w0,w3,w14,w149],[w8,w246,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_18 : LevelN true s23_T 6 s23_d_6_18 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 130 [17599811256439948786,17679338693760996678,3125505302051423976,1663824027245035831,3464136015199989761,3098570938209489425,11476458594273149431,423667640565339086,279566465522797406,3141608234539485982,217330125666912737]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_19 : List (List Nat) := [[w247,w8,w246,w0,w3,w14,w24],[w8,w0,w248,w3,w14,w249,w24],[w70,w8,w0,w3,w14,w249,w24],[w8,w0,w3,w14,w24,w93],[w8,w0,w3,w14,w93],[w241,w44,w8,w3,w14,w24],[w33,w8,w0,w3,w14,w24,w250],[w8,w0,w251,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_19 : LevelN true s23_T 6 s23_d_6_19 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 114 [1428548258798903302,17955309344097253681,10616945715498274845,4120285548811355011,6266724041214320939,5773044153366746003,13515830393636528145,83078242017325859,2162027990013706753,9]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_20 : List (List Nat) := [[w252,w8,w0,w3,w14,w24],[w105,w5,w8,w3,w14],[w70,w5,w8,w71,w14,w24],[w25,w5,w8,w3,w14,w24,w117],[w70,w5,w8,w3,w14,w18,w24],[w42,w5,w8,w3,w24,w117],[w5,w8,w67,w3,w14,w24],[w5,w8,w67,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_20 : LevelN true s23_T 6 s23_d_6_20 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 160 [3678033732847760183,17483241154495451448,3315189949947568982,2207291987073257147,13478059825495405024,10068674393671750368,12748204571559662082,13455273251688856504,4677753162650270651,147982963843577012,5401604811552574,12682342164970151697,12691179072280207371,12615130025912613643,5673128160427777522]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_21 : List (List Nat) := [[w5,w8,w3,w14,w76,w24],[w5,w8,w3,w76,w24],[w33,w44,w5,w8,w3,w14,w24],[w5,w8,w0,w3,w14,w24,w85],[w70,w33,w5,w8,w0,w14,w24],[w70,w143,w8,w0,w3,w14,w24],[w70,w5,w8,w209,w3,w14,w24],[w5,w8,w0,w104,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_21 : LevelN true s23_T 6 s23_d_6_21 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 87 [17830282139916282674,1435437796015966993,12946595122705539617,12818133738170792746,3957459778846978539,1302824535128257455,2165582793461803890,5403105769417727745,2334212385]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_22 : List (List Nat) := [[w5,w8,w0,w253,w3,w14,w24],[w8,w0,w3,w14,w24,w254],[w8,w0,w101,w6,w14,w24],[w145,w8,w0,w3,w14,w18,w24],[w69,w8,w0,w3,w14,w24,w173],[w8,w0,w3,w255,w14,w24],[w256,w8,w0,w3,w6,w14,w24],[w8,w67,w0,w6,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_22 : LevelN true s23_T 6 s23_d_6_22 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 109 [8753074704313622817,148962076889702699,17307336864129548381,463605452148118118,8246618896731415450,9455307900611203090,14999083810212217104,6951007253501583368,160]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_23 : List (List Nat) := [[w8,w102,w0,w3,w14,w24],[w8,w0,w3,w6,w14,w76,w24],[w8,w0,w3,w6,w76,w24],[w69,w44,w8,w0,w3,w14,w24],[w257,w8,w0,w3,w14,w24],[w69,w8,w0,w3,w24,w117],[w145,w8,w0,w258,w3,w14,w24],[w8,w0,w3,w14,w259,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_23 : LevelN true s23_T 6 s23_d_6_23 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 161 [4538810557933351,1153347256242888737,2319433744069153248,10025268628364688779,10031966144533597099,12931787688493099190,8304974263076528625,10055189630366729079,6919326963373681459,223825395931362736,6557341051548396306,434089054981813107,140750510732003]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_24 : List (List Nat) := [[w8,w0,w104,w6,w14,w24],[w8,w0,w3,w260,w14,w24],[w10,w0,w81,w3,w14,w24],[w10,w8,w0,w3,w14,w24,w149],[w10,w8,w0,w3,w14,w149],[w10,w8,w261,w0,w3,w14],[w262,w8,w27,w3,w14,w24],[w262,w8,w0,w3,w14,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_24 : LevelN true s23_T 6 s23_d_6_24 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 118 [10023618001708643359,1907972544325084043,12105825553268302354,8147026221439492538,13596561599487219456,10427811209969108720,797138235211028217,7124707353560277168,11820554019170948778,16150222664167793120,94996209]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_25 : List (List Nat) := [[w262,w8,w148,w0,w3,w14,w24],[w263,w10,w8,w0,w3,w14,w24],[w264,w10,w8,w0,w3,w14,w24],[w8,w71,w27,w3,w14,w24],[w263,w8,w0,w3,w14,w24],[w33,w8,w0,w27,w3,w14,w24],[w10,w8,w0,w3,w152,w24],[w10,w8,w0,w3,w14,w24,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_25 : LevelN true s23_T 6 s23_d_6_25 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 82 [4039788887702364139,5624203196791589516,1406011983979945474,1004916477215846577,12934820966318813988,7707078651173613088,27479635139441931]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_26 : List (List Nat) := [[w266,w267,w8,w3,w14,w24],[w266,w8,w0,w3,w14,w24,w147],[w8,w0,w3,w14,w24,w268],[w269,w8,w0,w3,w153,w24],[w42,w10,w8,w0,w3,w153,w24],[w42,w8,w0,w3,w153,w24],[w8,w0,w3,w14,w153,w24,w173],[w44,w8,w0,w3,w14,w153,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_26 : LevelN true s23_T 6 s23_d_6_26 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 82 [1004900988702809858,10894521931584155395,3536314734842090167,4044429772698364723,4072153593320512307,12030041817193956131,1959682333677264371,2162788283822859]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_27 : List (List Nat) := [[w33,w8,w0,w3,w153,w24],[w8,w0,w3,w14,w24,w270],[w154,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w24,w271],[w269,w8,w0,w3,w14,w24,w147],[w269,w8,w148,w0,w3,w14,w24],[w269,w8,w0,w3,w14,w24,w271],[w8,w0,w3,w14,w24,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_27 : LevelN true s23_T 6 s23_d_6_27 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 107 [2163760281722925795,2019591286026877059,3688571735978939155,9949051324369442617,11071801380753848488,7147710037282589491,2387237182325355193,14417037837797785]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_28 : List (List Nat) := [[w272,w8,w0,w3,w14,w24],[w269,w8,w0,w3,w14,w273,w24],[w10,w0,w3,w274,w14,w24],[w275,w8,w0,w3,w14,w147],[w276,w8,w0,w3,w14,w147],[w277,w10,w8,w0,w3,w14,w24],[w8,w71,w0,w3,w14,w24,w147],[w25,w8,w0,w3,w14,w24,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_28 : LevelN true s23_T 6 s23_d_6_28 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 73 [6010497027422757171,12068075345957841573,12216850485858675626,7653619803671163577,817211646508239928,7350688]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_29 : List (List Nat) := [[w8,w0,w3,w14,w18,w24,w147],[w42,w8,w0,w3,w14,w24,w147],[w8,w0,w3,w14,w147,w173],[w44,w8,w0,w3,w14,w147],[w8,w278,w0,w3,w14,w24,w147],[w279,w8,w0,w3,w14,w24,w147],[w33,w8,w0,w3,w14,w24,w147],[w8,w0,w248,w3,w14,w147]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_29 : LevelN true s23_T 6 s23_d_6_29 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 97 [10633910877085966635,9449052274838935834,48010800597117849,840670830778194329,17490484594148552047,10568154067937268166,11655634552324225561,12286664983440861465,10132137]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_30 : List (List Nat) := [[w70,w8,w0,w3,w14,w147],[w277,w8,w0,w3,w14,w24],[w10,w98,w0,w3,w14,w24],[w276,w8,w148,w0,w3,w14],[w276,w98,w0,w3,w14,w24],[w8,w0,w3,w14,w280,w24],[w276,w42,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w281,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_30 : LevelN true s23_T 6 s23_d_6_30 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 122 [43533151141032633,8302280398790527866,4051413584931132193,1012089506225616793,13405943340218300153,12291087675298459552,808175353388964107,10606966176933352211,9444639002871302456,188954691]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_31 : List (List Nat) := [[w10,w8,w0,w3,w14,w24,w78],[w10,w8,w0,w3,w14,w78],[w105,w10,w8,w0,w3,w14],[w10,w8,w43,w3,w14,w18,w24],[w10,w8,w0,w101,w14,w24],[w282,w10,w8,w0,w3,w14,w24],[w283,w8,w0,w3,w14,w24],[w284,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_31 : LevelN true s23_T 6 s23_d_6_31 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 125 [797138236279511445,12318911474628081600,1155923216085024779,45216363614085376,3978691822790312112,175841742319328755,1693362737140569488,9574807192914311281,10844864865806333952,105]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_32 : List (List Nat) := [[w10,w8,w0,w3,w14,w24,w118],[w42,w44,w10,w8,w3,w14,w24],[w42,w10,w8,w0,w3,w24,w117],[w8,w0,w285,w3,w14,w24],[w286,w8,w0,w3,w14,w24],[w10,w0,w170,w3,w14,w24],[w10,w8,w0,w3,w14,w39,w24],[w287,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_32 : LevelN true s23_T 6 s23_d_6_32 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 115 [17415467556819482553,773198783709639802,8070468193160818695,4510928589784849,4510928589783201,7217963158782205969,811549532629415594,821963565994218128,6336785]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_33 : List (List Nat) := [[w8,w288,w0,w3,w14,w24],[w10,w155,w0,w3,w14,w24],[w256,w10,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w289,w24],[w290,w8,w0,w3,w14,w24],[w291,w8,w0,w3,w14,w24],[w10,w8,w67,w0,w14,w24],[w10,w8,w0,w3,w14,w76,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_33 : LevelN true s23_T 6 s23_d_6_33 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 137 [9455430593406895879,1287781141778030870,2306453898242732727,10102430771701138218,9736782562182918151,2455036970912061491,2385405917273489953,12970965230391074818,8532823138956099760,4842569392634078987]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_34 : List (List Nat) := [[w10,w8,w0,w3,w76,w24],[w33,w10,w8,w0,w3,w24,w117],[w10,w8,w0,w104,w14,w24],[w292,w8,w0,w3,w14,w24],[w293,w8,w0,w3,w14,w24],[w0,w163,w3,w14,w73,w24],[w165,w71,w0,w3,w14,w73,w24],[w29,w165,w0,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_34 : LevelN true s23_T 6 s23_d_6_34 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 106 [4842552309444217739,12984030801348946598,10923367867470148017,31844154556002059,1306502081909633927,13295158859158206515,17594231291282487081,2158621673722660070,1875057177730]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_35 : List (List Nat) := [[w33,w165,w0,w3,w73,w24],[w0,w81,w3,w14,w73,w24],[w8,w0,w3,w14,w201,w24],[w8,w0,w3,w14,w73,w24,w78],[w8,w0,w3,w14,w73,w78],[w105,w8,w0,w3,w14,w73],[w8,w71,w0,w14,w73,w24,w74],[w70,w8,w71,w0,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_35 : LevelN true s23_T 6 s23_d_6_35 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 145 [4937146017065919515,8595596959234606216,1348970486833029409,2308940014530349259,12962251617074331314,7147265539212143378,13085581142377350803,8960892482256320825,13813970638305442830,11081939993789923509,12182056278677513307,818323714134549578,16091378256777052336,3361]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_36 : List (List Nat) := [[w66,w8,w71,w0,w3,w14,w24],[w294,w8,w0,w3,w73,w24],[w295,w8,w0,w3,w14,w24],[w296,w8,w0,w3,w14,w73,w24],[w297,w0,w3,w14,w73,w24],[w8,w0,w3,w167,w73,w24],[w8,w0,w3,w14,w298,w24],[w8,w0,w3,w14,w73,w24,w299]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_36 : LevelN true s23_T 6 s23_d_6_36 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 145 [11767644253719490860,9832263787065152271,216931321244561523,3624046645945237938,2175911066727026993,8742141332882135851,1964837758961418679,6600344112738275611,9804778521072202611,3716438873923853056,7581303110731175601,245781582519]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_37 : List (List Nat) := [[w70,w29,w8,w0,w14,w73,w24],[w8,w0,w3,w14,w73,w24,w300],[w33,w25,w8,w0,w3,w73,w24],[w66,w25,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w301],[w8,w0,w240,w3,w14,w73,w24],[w302,w8,w0,w3,w14,w73,w24],[w8,w0,w303,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_37 : LevelN true s23_T 6 s23_d_6_37 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 68 [17293875367865048495,1646418794974814272,1406114706830423153,4788086385492996993,217019077555828243,3]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_38 : List (List Nat) := [[w8,w0,w3,w14,w73,w24,w93],[w8,w0,w3,w14,w73,w93],[w8,w0,w3,w14,w73,w304],[w8,w305,w0,w3,w14,w24],[w0,w170,w3,w14,w73,w24],[w106,w8,w0,w3,w14,w73,w24],[w8,w0,w3,w14,w306,w24],[w8,w43,w0,w171,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_38 : LevelN true s23_T 6 s23_d_6_38 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 155 [3837312740056855219,1374360823588468281,378547789290494763,4840025125424149251,7209686056488330292,8246287138738618416,6154225524797477410,1302744761407418918,12989652448960882754,820858152566130677,12771719446764056624,7225519839663833622,1300151823320592511]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_39 : List (List Nat) := [[w155,w0,w3,w14,w73,w24],[w33,w8,w0,w3,w73,w24,w173],[w8,w0,w171,w3,w14,w24,w173],[w8,w0,w3,w14,w73,w173,w74],[w36,w8,w0,w3,w14,w73,w173],[w8,w0,w307,w3,w14,w73,w24],[w66,w8,w0,w3,w14,w173],[w308,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_39 : LevelN true s23_T 6 s23_d_6_39 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 105 [11684440258656741444,2462117825208063986,13401303669581986091,17447145699746487097,409919985191703325,5302244824034132191,10570705997146364305,7371018414837764793,2751999771782348849,3401389765427]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_40 : List (List Nat) := [[w309,w0,w3,w14,w73,w24],[w8,w0,w310,w3,w14,w73,w24],[w311,w8,w0,w171,w3,w14,w24],[w8,w0,w40,w14,w73,w24],[w8,w67,w0,w3,w14,w73,w24],[w8,w67,w0,w14,w73,w24],[w8,w0,w3,w76,w73,w24],[w8,w0,w3,w14,w121,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_40 : LevelN true s23_T 6 s23_d_6_40 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 169 [1691128604600576887,3483976452980849313,3333301557535249680,7079688308316708896,12912017550370584132,3386900482736649289,2746951830233800558,3101734525229868098,4756369529363357451,4549586423148471874,4803997967532192562,7239370046374616563,4846760448901801076,3747840084813754654,21184788]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_41 : List (List Nat) := [[w33,w44,w8,w0,w3,w73,w24],[w44,w8,w0,w171,w3,w14,w24],[w44,w8,w0,w3,w14,w73,w74],[w66,w44,w8,w0,w3,w14],[w33,w8,w0,w248,w3,w73,w24],[w33,w8,w0,w73,w24,w74],[w70,w33,w8,w0,w3,w73,w24],[w70,w33,w8,w0,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_41 : LevelN true s23_T 6 s23_d_6_41 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 133 [11184181558926115611,6936070515262288093,17375375759753550603,4967563915710305309,16080969178273956063,4920539153571059264,11839733914685419999,6630001532730220331,1008476737948989843,5763182563240830100,4031202978165275028,17676497221756951347,1989276148017634075,8210538980984953756,11110268332402426303,1151]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_42 : List (List Nat) := [[w33,w8,w0,w3,w24,w236],[w66,w33,w8,w0,w3,w24],[w8,w0,w3,w14,w24,w176],[w8,w0,w3,w14,w73,w312],[w313,w8,w0,w3,w14,w73,w24],[w313,w8,w0,w3,w14,w73],[w8,w0,w3,w14,w73,w24,w271],[w8,w0,w3,w14,w314,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_42 : LevelN true s23_T 6 s23_d_6_42 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 166 [10376825935678669636,5226587559971455033,17524705925868292496,2202963443979688833,1301894195810956415,11040636072195890066,12917734417135584043,3694969728955319041,3716361642300091190,3581118375229831727,446730967486312475,663191539975138100,288836826115]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_43 : List (List Nat) := [[w66,w8,w0,w248,w3,w14],[w315,w0,w3,w14,w73,w24],[w245,w8,w0,w3,w73,w24],[w316,w8,w0,w3,w14,w24],[w70,w98,w0,w3,w14,w73,w24],[w98,w0,w3,w14,w73,w24],[w70,w8,w0,w3,w14,w177,w24],[w8,w0,w3,w14,w177,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_43 : LevelN true s23_T 6 s23_d_6_43 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 137 [4941762076265257284,38310470513935433,11072662750260918152,16444251306203837239,12683002008925576705,2978274193549386545,13220484393349120690,13447942772306932402,12709931771839982482,434089592089555762,25772974899]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_44 : List (List Nat) := [[w70,w8,w0,w3,w14,w178,w24],[w70,w66,w8,w0,w3,w14],[w8,w0,w3,w317,w73,w24],[w8,w0,w3,w14,w318,w24],[w8,w0,w319,w3,w14,w73,w24],[w8,w0,w319,w3,w14,w24],[w8,w320,w3,w14,w24],[w8,w321,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_44 : LevelN true s23_T 6 s23_d_6_44 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 150 [3139062335416835571,11045415930715280319,11322576829178417161,3334712345078209566,8576050165784793136,2180660498222445572,4927852992632463665,16433058015818658694,4049616915748123769,12740651018468561027,3251040247493532569,16258269094889598363,176993892007435]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_45 : List (List Nat) := [[w8,w0,w322,w3,w14,w24],[w8,w0,w323,w3,w14,w73,w24],[w71,w0,w81,w3,w14,w24,w109],[w0,w81,w3,w14,w24,w109],[w8,w0,w3,w14,w110,w24,w109],[w111,w8,w0,w3,w14,w24,w109],[w8,w71,w0,w3,w14,w109,w78],[w8,w0,w3,w14,w109,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_45 : LevelN true s23_T 6 s23_d_6_45 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 117 [9455475785232773559,230162459532133264,7275637626100474675,12831344064008753841,820412880747113314,2243456492555141296,3432184273114993577,13770067362793659896,671407530972172644,114726441041099785]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_46 : List (List Nat) := [[w105,w8,w71,w0,w3,w14,w109],[w8,w71,w0,w3,w14,w24,w112],[w8,w0,w3,w14,w24,w112],[w77,w8,w71,w0,w3,w14,w24],[w8,w71,w0,w14,w24,w109,w74],[w70,w8,w71,w0,w14,w24,w109],[w294,w8,w0,w3,w14,w24,w109],[w294,w8,w0,w3,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_46 : LevelN true s23_T 6 s23_d_6_46 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 81 [4335737122487690489,13373736149236815375,11040636067775586706,7324189330142982545,1959552035512669856,370757735223073587,13699682818]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_47 : List (List Nat) := [[w324,w8,w0,w3,w14,w24],[w114,w8,w0,w3,w11,w14,w24],[w297,w0,w3,w14,w24,w109],[w8,w0,w3,w14,w167,w24,w109],[w8,w0,w3,w14,w24,w325],[w8,w0,w3,w14,w237,w24,w109],[w114,w25,w8,w0,w3,w14,w24],[w8,w0,w101,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_47 : LevelN true s23_T 6 s23_d_6_47 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 89 [16321951739099095333,7593833627352302420,2475730754568851809,11678424457033261491,10422381055578439840,11071700668345614384,2826]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_48 : List (List Nat) := [[w8,w0,w326,w3,w14,w18,w24],[w42,w179,w0,w3,w14,w24,w109],[w179,w0,w3,w14,w24,w109],[w8,w0,w113,w3,w14,w24,w109],[w42,w8,w0,w3,w14,w24,w327],[w8,w0,w3,w14,w24,w327],[w42,w8,w0,w3,w14,w328,w24],[w42,w180,w8,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_48 : LevelN true s23_T 6 s23_d_6_48 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 100 [5437869040013382458,9176073320299455307,14989808880728485141,651527661158585138,2925256813327909514,3644401212482251048,8887060165115259027,17316585904655204987,21763]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_49 : List (List Nat) := [[w42,w33,w8,w0,w3,w24,w109],[w42,w8,w0,w326,w3,w14,w24],[w42,w8,w0,w3,w24,w109,w117],[w42,w114,w8,w0,w3,w24],[w155,w0,w3,w14,w24,w109],[w244,w8,w0,w3,w24,w109],[w8,w329,w0,w3,w14,w24],[w8,w0,w3,w14,w330,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_49 : LevelN true s23_T 6 s23_d_6_49 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 153 [283922428173314034,6536048428965208465,4072261507367515320,10319071379749548850,8913316775332123377,11106486616841501479,3616991311828269993,3596456504638723365,2387491516251681395,12835563867985163138,4045155261083898032,3688500919429816104,86805]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_50 : List (List Nat) := [[w180,w8,w0,w3,w14,w23,w24],[w33,w180,w8,w0,w3,w14,w24],[w8,w94,w0,w3,w14,w24,w109],[w331,w8,w0,w3,w14,w24],[w8,w182,w0,w3,w14,w24,w109],[w315,w0,w3,w14,w24,w109],[w8,w138,w0,w3,w14,w24,w109],[w98,w0,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_50 : LevelN true s23_T 6 s23_d_6_50 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 94 [12700013661011357698,1306373307760398194,8266798997360388234,535936578760122769,10490417053081141408,10923334083369112865,45811931818]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_51 : List (List Nat) := [[w8,w99,w0,w3,w14,w24,w109],[w8,w0,w3,w14,w332,w24],[w8,w0,w181,w3,w14,w24],[w8,w0,w333,w3,w14,w24],[w334,w8,w0,w3,w14,w24],[w8,w0,w163,w3,w14,w23,w24],[w33,w8,w0,w163,w3,w14,w24],[w335,w183,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_51 : LevelN true s23_T 6 s23_d_6_51 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 136 [3550884987287983915,734143546705656097,818259994224535463,4083225766991446495,7000607074625396387,5841462733844898401,792695547423323478,8897779380279907907,5899471420466625332,5860911007649182256,11]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_52 : List (List Nat) := [[w8,w0,w3,w14,w336,w24],[w337,w8,w0,w3,w14,w24],[w183,w8,w71,w0,w14,w24],[w29,w183,w8,w0,w14,w24],[w42,w183,w8,w0,w3,w14,w24],[w183,w8,w0,w14,w23,w24],[w33,w183,w8,w0,w14,w24],[w42,w8,w0,w3,w185,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_52 : LevelN true s23_T 6 s23_d_6_52 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 153 [3784860095304775479,4847020133345353734,2474206990814114887,851449770238738443,3110673860100403381,9683313360762123,9308589344940170737,795777039310813171,804884870753989868,4663589842231353099,3694209485309426440,3595696825788396356,613412828581415043]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_53 : List (List Nat) := [[w33,w8,w0,w3,w185,w24],[w8,w71,w0,w164,w3,w14,w24],[w8,w0,w164,w3,w14,w24],[w165,w71,w0,w81,w3,w14,w24],[w165,w0,w81,w3,w14,w24],[w165,w8,w0,w3,w14,w110,w24],[w111,w165,w8,w0,w3,w14,w24],[w165,w8,w71,w0,w3,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_53 : LevelN true s23_T 6 s23_d_6_53 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 136 [4856575846917714739,14290448868976886784,16111412511073617427,6142037921957181265,8661409445514188092,1348355157054787900,10453454979824290561,12875791519521508907,7778475411468827824,3101682035305134379,7733207718946127639,13766098145222865072,25541]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_54 : List (List Nat) := [[w165,w8,w0,w3,w14,w78],[w166,w8,w0,w3,w14,w24],[w165,w8,w0,w3,w14,w167,w24],[w42,w190,w8,w0,w3,w14,w24],[w190,w8,w0,w3,w14,w24],[w165,w8,w0,w113,w3,w14,w24],[w42,w33,w165,w8,w0,w3,w24],[w338,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_54 : LevelN true s23_T 6 s23_d_6_54 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 136 [14221048965282222485,10923365709307756375,8661413844555798315,383457839170844433,2157706039987884511,8266769499529381522,9272912424769849467,8882348564548126644,792749804565803899,223783323162726879,9660820954967146244,12985078873569118312,0]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_55 : List (List Nat) := [[w165,w8,w94,w0,w3,w14,w24],[w165,w8,w182,w0,w3,w14,w24],[w8,w0,w81,w3,w14,w24,w78],[w8,w0,w81,w3,w14,w78],[w105,w8,w0,w81,w3,w14,w24],[w105,w8,w0,w81,w3,w14],[w103,w8,w71,w0,w3,w14,w24],[w70,w8,w71,w0,w81,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_55 : LevelN true s23_T 6 s23_d_6_55 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 138 [2157631799681264625,4980400715825354485,6625859662035819355,16242111494587359922,3403607905382637059,8943587976254714819,3110621307704466267,2215140317347342706,1109551500880138219,14699389093327322111,13800751028443214070,16158383501636214718,1547251526072119473,2383630550291189777,10898487957289636375,87986650688447]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_56 : List (List Nat) := [[w186,w8,w0,w81,w3,w14,w24],[w186,w8,w0,w3,w14,w24],[w8,w0,w198,w81,w3,w14,w24],[w103,w8,w0,w81,w3,w14,w24],[w103,w8,w0,w3,w14,w24],[w33,w8,w0,w81,w3,w14,w24],[w8,w0,w81,w248,w3,w14,w24],[w70,w8,w0,w81,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_56 : LevelN true s23_T 6 s23_d_6_56 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 122 [1240507719110631698,10823006936060335921,879060010060176227,2750453293613395395,1833731593355731473,9617245240260917521,12867551176806733875,2899392034939019452,2453101866697929259,84550225]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_57 : List (List Nat) := [[w8,w0,w81,w3,w14,w24,w117],[w247,w8,w0,w81,w3,w14,w24],[w0,w81,w3,w14,w24,w78],[w0,w81,w3,w14,w78],[w105,w0,w81,w3,w14,w24],[w105,w0,w81,w3,w14],[w71,w0,w198,w81,w3,w14,w24],[w71,w0,w81,w3,w14,w24,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_57 : LevelN true s23_T 6 s23_d_6_57 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 141 [12876428176165380786,3457627486129665570,16153042648364420339,13597982138454880437,13093565769663446549,16183671805625900528,12876387363113513141,16990802597270914242,2147300810158104411,3238598216053169841,6560437385244631275,176168061340922337,5124522090291126062,1165900342026242907,2161927613095993422,12687993373158675649,436815018046190528]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_58 : List (List Nat) := [[w103,w71,w0,w81,w3,w14,w24],[w199,w71,w0,w81,w3,w14,w24],[w70,w71,w0,w81,w14,w24],[w0,w81,w3,w14,w24,w173],[w44,w0,w81,w3,w14,w24],[w266,w0,w81,w3,w14,w24],[w0,w81,w3,w14,w201,w24],[w186,w0,w81,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_58 : LevelN true s23_T 6 s23_d_6_58 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 162 [933178466851955905,6560344230906294991,32915031286348299,18352696297866518539,194255882132983813,2500080608896797502,9176966551337885739,1234269014621729322,2450522053214732562,16946426038386286347,3107801719447236274,13673697573033683915,16081205465899466933,53124764588488817,6599776720036999344,12876561751939963883,992393634887187708]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_59 : List (List Nat) := [[w0,w198,w81,w3,w14,w24],[w0,w81,w3,w14,w24,w112],[w103,w0,w81,w3,w14,w24],[w199,w0,w81,w3,w14,w24],[w33,w0,w81,w3,w14,w24],[w0,w81,w248,w3,w14,w24],[w70,w0,w81,w3,w14,w24],[w0,w81,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_59 : LevelN true s23_T 6 s23_d_6_59 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 192 [12731676915911041313,14967698736073258428,12831336854380786355,3155618165910847154,3202586081444715467,859038615800246860,3110803560871955200,3103580387136966379,13100702120355738155,14639843354057487036,12745948697299987420,57362813075652638,13597968218466332848,792916982311362060,12735247408133431083,7849786314040675504,803925459427070208,3129264596630704,13984269182057843467,15864874353525913021,6614639734846131035,13355790]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_60 : List (List Nat) := [[w247,w0,w81,w3,w14,w24],[w339,w0,w3,w14,w24,w78],[w339,w0,w3,w14,w78],[w339,w105,w0,w3,w14],[w70,w339,w71,w0,w14,w24],[w33,w8,w0,w3,w110,w24],[w8,w0,w14,w110,w24,w74],[w70,w8,w0,w14,w110,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_60 : LevelN true s23_T 6 s23_d_6_60 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 147 [13006922575326679585,13092224381947523072,4356044197268278972,818260242958517729,12817263316051243187,16185393780704523696,1878316216573341877,16874426920197021713,16143997429394464276,2161921338689769714,3675906550065595162,16151589626141246208,19152440300406376,439127102863]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_61 : List (List Nat) := [[w8,w0,w3,w14,w24,w340],[w8,w130,w0,w3,w14,w24],[w130,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w188],[w8,w0,w3,w14,w188],[w70,w111,w8,w0,w14,w24],[w111,w8,w0,w3,w24,w117],[w168,w8,w71,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_61 : LevelN true s23_T 6 s23_d_6_61 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 145 [160231012057167671,3328688156824429315,3706593341502305067,3111479231206799719,3732143468061790899,423667640709537593,16158373968621042782,16185397758356172337,6773607379485931461,12734014843231666187,12370093689004405482,7283213972008514406,2198182451417607]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_62 : List (List Nat) := [[w105,w8,w0,w3,w14,w78],[w70,w8,w71,w0,w14,w24,w78],[w70,w8,w71,w0,w14,w78],[w8,w71,w0,w3,w14,w78,w112],[w168,w8,w71,w0,w3,w14,w78],[w341,w8,w71,w0,w14,w78],[w168,w8,w0,w3,w14,w24,w78],[w168,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_62 : LevelN true s23_T 6 s23_d_6_62 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 120 [17316868462001637365,2285512321140479298,4472100610741608785,5899809744968766176,4570591427812065462,6862415960054890505,17343385512794124531,379129578582185501,8435617035714561326,8661409445435544553,13342824478320693547,146]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_63 : List (List Nat) := [[w8,w0,w3,w14,w78,w173],[w44,w8,w0,w3,w14,w78],[w33,w8,w0,w3,w14,w24,w78],[w8,w0,w248,w3,w14,w78],[w70,w8,w0,w3,w14,w78],[w8,w0,w307,w3,w14,w24],[w8,w0,w3,w14,w78,w117],[w247,w8,w0,w3,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_63 : LevelN true s23_T 6 s23_d_6_63 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 184 [4469001368435119420,6036412248021030268,2158830969564769793,1517736241401714104,12701069426145890641,360570929438497024,10465412805336012181,1713913847653394416,2810256110328943072,36934803190251815,9358367033762119953,9264073299084360382,5892266430234450313,817773524274204956,136]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_64 : List (List Nat) := [[w342,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w78,w112],[w168,w8,w0,w3,w14,w78],[w33,w8,w0,w3,w14,w78],[w8,w0,w307,w3,w14,w78],[w341,w8,w0,w3,w14,w78],[w8,w0,w3,w14,w78,w340],[w342,w8,w0,w3,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_64 : LevelN true s23_T 6 s23_d_6_64 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 176 [9453249145157546807,14105994845265006867,13857739971269269907,3119662893222295,16085798473866902539,13240786574297516833,6416222127422183360,801086312994855804,360289074190814105,6507508299163810172,559866168488166716,9358367033676598062,13857744919002266303,14245384497277999511,16702039778680460561,621712]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_65 : List (List Nat) := [[w8,w229,w0,w3,w14,w24],[w229,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w78],[w8,w0,w3,w14,w78],[w8,w195,w71,w0,w3,w14,w24],[w8,w71,w67,w0,w14,w24],[w8,w71,w0,w3,w193,w24],[w194,w105,w8,w71,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_65 : LevelN true s23_T 6 s23_d_6_65 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 169 [16936731064085119969,9455315595675380633,6569356704958478743,819103044931808011,6778682249816906905,16158373968654980576,1425833243264268225,8476532928057565342,177030307424178601,5765734178857419266,2160237846087074863,6537726097795033894,6536494044712476331,13454709179406792911,1520769652520343738,1513496057]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_66 : List (List Nat) := [[w70,w105,w8,w71,w0,w14],[w105,w8,w195,w71,w0,w3,w14],[w105,w196,w8,w71,w0,w3,w14],[w105,w8,w71,w67,w0,w14],[w105,w8,w71,w0,w3,w193],[w33,w105,w8,w0,w3,w14],[w343,w8,w0,w14,w24],[w344,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_66 : LevelN true s23_T 6 s23_d_6_66 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 159 [382893930599286272,1086960151848550480,14695616865763574191,7052361382711199066,360376621056777992,10158630921180285696,2160248701695251851,13308676439846599239,5092352420035081658,16159197049837058660,16158920252037481537,6779573432920055316,6927064121714307557,360291136199295800]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_67 : List (List Nat) := [[w8,w0,w3,w345,w14,w24],[w8,w71,w0,w3,w76,w24],[w8,w71,w0,w3,w274,w14,w24],[w8,w71,w3,w346,w14,w24],[w70,w8,w71,w0,w14,w24],[w8,w71,w0,w14,w24,w74,w117],[w8,w98,w71,w0,w3,w14,w24],[w8,w71,w209,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_67 : LevelN true s23_T 6 s23_d_6_67 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 139 [368734616181352231,4215275976153727800,12946594517643604651,7690665480160982602,6497384446431902390,2305880392917917985,360393935641010176,471578200875468110,9174150346288636596,12682701837205177005,12835541650176430080,327680]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_68 : List (List Nat) := [[w70,w8,w98,w71,w0,w14,w24],[w70,w8,w71,w209,w14,w24],[w70,w8,w71,w99,w14,w24],[w70,w8,w71,w0,w14,w24,w117],[w214,w8,w71,w0,w3,w14,w24],[w8,w347,w71,w0,w3,w14,w24],[w8,w348,w0,w3,w14,w24],[w8,w71,w0,w253,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_68 : LevelN true s23_T 6 s23_d_6_68 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 107 [3108319942523130,6128848622411123467,49540338710237189,17522120976983455232,2023008027664508957,9367523947215006582,827633536732006451,7147888131054089483,1495344593659147]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_69 : List (List Nat) := [[w57,w8,w0,w3,w14,w24,w117],[w349,w8,w0,w3,w14,w24],[w294,w8,w0,w3,w24,w117],[w295,w294,w8,w0,w3,w24],[w349,w294,w8,w0,w3,w24],[w350,w8,w0,w3,w14,w24],[w351,w8,w0,w3,w14,w24],[w8,w297,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_69 : LevelN true s23_T 6 s23_d_6_69 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 150 [4697842871035904820,3833047861322527761,16358766021683929576,2318849145172001537,1958561407715771139,12682984412622795570,1680743277948089649,7175979612509794673,8615791906568477491,3141709562143338903,4618207204025]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_70 : List (List Nat) := [[w247,w8,w297,w0,w3,w14,w24],[w70,w8,w0,w14,w167,w24],[w8,w0,w3,w167,w24,w117],[w8,w0,w3,w14,w24,w352],[w353,w8,w0,w3,w14,w24,w299],[w353,w8,w0,w3,w14,w24],[w354,w8,w0,w3,w14,w24],[w29,w8,w67,w0,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_70 : LevelN true s23_T 6 s23_d_6_70 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 137 [6132703094257705515,3918616826757361408,7133862031380888243,12337390390852280675,8294279231077171627,8661413844555796969,1005062199237064465,6919242485302008101,2314880114787162163,10701563916976160,539156512]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_71 : List (List Nat) := [[w29,w8,w0,w3,w76,w24],[w70,w29,w8,w98,w0,w14,w24],[w70,w29,w8,w0,w14,w218,w24],[w29,w214,w8,w0,w3,w14,w24],[w355,w8,w0,w3,w14,w24],[w29,w8,w347,w0,w3,w14,w24],[w29,w8,w0,w253,w14,w24],[w8,w59,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_71 : LevelN true s23_T 6 s23_d_6_71 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 76 [12946594448925176491,10055164313471768138,12877835606763617525,1766317463929512306,6132549378670024065,13587008817881909]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_72 : List (List Nat) := [[w356,w8,w0,w3,w14,w24],[w8,w0,w3,w237,w24,w117],[w357,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w358,w24],[w33,w25,w8,w0,w3,w24,w117],[w359,w8,w0,w3,w14,w24,w74],[w70,w359,w8,w0,w3,w14,w24],[w8,w170,w3,w14,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_72 : LevelN true s23_T 6 s23_d_6_72 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 140 [3684849429774338048,4085609416609928039,10043283057565808771,9769071981737961654,36934831116386309,4045137600178151475,599879815263357736,3674984575080773760,4405280443517783851,2180272314219758097,289677960]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_73 : List (List Nat) := [[w170,w3,w14,w18,w24],[w44,w8,w3,w14,w18,w74],[w8,w0,w3,w360,w14,w24],[w8,w0,w3,w14,w24,w361],[w8,w0,w101,w14,w24,w74],[w70,w8,w0,w101,w14,w24],[w70,w8,w99,w3,w14,w18,w24],[w70,w8,w0,w3,w14,w362,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_73 : LevelN true s23_T 6 s23_d_6_73 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 144 [5919170557018263775,1226109405272212196,6055739855013436993,14636894549841040096,9455434351688487602,6393056172640397718,10737428776034243605,7385343393965357112,802244413521997829,12817311953356994086,27878500217173504]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_74 : List (List Nat) := [[w8,w0,w363,w3,w14,w24],[w8,w179,w0,w3,w14,w24,w118],[w8,w179,w0,w3,w14,w364,w24],[w42,w44,w8,w179,w3,w14,w24],[w365,w8,w0,w3,w14,w24],[w366,w8,w0,w3,w14,w24],[w8,w179,w43,w3,w14,w24],[w44,w8,w179,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_74 : LevelN true s23_T 6 s23_d_6_74 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 161 [10055168256695740199,12922290803728136243,12763596707308720820,82021693070324914,13236765180806009311,3564342923435123750,793477986080207728,8719022992881971479,8465799622244147,1249737347746144754,6782423347722530594,16309770842833682913,59319187859]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_75 : List (List Nat) := [[w33,w8,w179,w0,w3,w24],[w8,w179,w0,w248,w3,w14,w24],[w70,w8,w179,w0,w3,w14,w24],[w367,w8,w0,w3,w14,w24],[w8,w0,w113,w3,w24,w117],[w42,w95,w8,w0,w3,w14,w24],[w42,w8,w0,w3,w24,w118,w117],[w42,w8,w0,w3,w118,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_75 : LevelN true s23_T 6 s23_d_6_75 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 113 [5622376774597555019,17356011191591777919,12877308206693181725,10511208063786625844,9266296973361228662,9852907315130140723,5457444154833496760,17402888724058695547,13262673638046765016,3751071376822995639,2397671862776747]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_76 : List (List Nat) := [[w95,w8,w0,w3,w14,w24,w118],[w95,w8,w0,w3,w14,w24],[w33,w8,w0,w3,w24,w118],[w8,w0,w368,w3,w14,w24],[w8,w369,w0,w3,w14,w24],[w42,w8,w0,w3,w14,w370,w24],[w219,w42,w8,w0,w14,w24],[w42,w8,w0,w3,w76,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_76 : LevelN true s23_T 6 s23_d_6_76 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 195 [1844803593007888305,3132310168637845862,3110704155312206097,1727710591100466959,3682567342116016607,326520043963227641,1204597451751688448,16145703766509785104,1689194226448732305,396060827812327904,87856864432726704,11033242964451693023,12700151637337829376,16694914188165797383,13454698408852535984,13022918530540391096,9839111173386070708]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_77 : List (List Nat) := [[w42,w8,w0,w3,w364,w117],[w42,w8,w170,w3,w14,w24],[w42,w170,w3,w14,w24],[w42,w8,w67,w0,w14,w24],[w42,w8,w220,w3,w14,w24],[w42,w33,w44,w8,w3,w24],[w42,w8,w0,w3,w24,w85],[w222,w42,w8,w0,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_77 : LevelN true s23_T 6 s23_d_6_77 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 187 [13237005864150961835,77772941621414583,4748962325583750174,1709028130803953032,12983066569060783230,17302865221089362407,6952154847834581277,4819055139585401858,12979979900297471920,4690543300396074935,15921350615808905695,297875409216749568,16158999652405100863,1949484005847220290,2457645844418743293,2932750147449369115,10034275826541497227,1279329975187907]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_78 : List (List Nat) := [[w70,w42,w33,w8,w0,w24],[w8,w0,w3,w371,w14,w24],[w42,w8,w0,w3,w274,w14,w24],[w42,w8,w0,w3,w372,w24],[w70,w119,w8,w0,w3,w14,w24],[w119,w8,w0,w3,w14,w24],[w42,w8,w98,w0,w3,w14,w24],[w70,w42,w8,w209,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_78 : LevelN true s23_T 6 s23_d_6_78 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 144 [4168832697340383,121755521376972859,9419163446892501787,13006923558423298176,4060585614209257607,13309014754639355531,10055266362334950580,1121922981632179067,608745402339816710,139629275267587968,459103285681311544,12690890990836260670,6878670782924501410,12751924886277161256,970560]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_79 : List (List Nat) := [[w42,w8,w209,w3,w14,w24],[w222,w70,w42,w8,w0,w3,w24],[w70,w42,w8,w0,w3,w24,w117],[w42,w8,w0,w104,w3,w24],[w33,w8,w0,w170,w3,w14,w24],[w286,w0,w170,w3,w14,w24],[w0,w170,w3,w14,w306,w24],[w33,w0,w170,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_79 : LevelN true s23_T 6 s23_d_6_79 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 146 [9368298686523645954,17416642781547403304,1881933720673057053,16768142003460027819,13524181361523135985,12876434242010366184,6808475475751714,13162442998321029121,4760890034800822786,193736276513645732,11723637357904414372,5021513861078319108,71572996]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_80 : List (List Nat) := [[w373,w8,w0,w3,w14,w24],[w33,w106,w8,w0,w14,w24],[w33,w8,w0,w3,w39,w24],[w374,w8,w0,w3,w14],[w8,w31,w43,w0,w3,w14,w24],[w155,w8,w0,w3,w14,w23,w24],[w33,w155,w8,w0,w3,w14,w24],[w155,w8,w0,w3,w14,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_80 : LevelN true s23_T 6 s23_d_6_80 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 123 [7225462669610939191,9682740401841635331,4612912018439735296,4828815448672846100,135422623161910272,4765967299088045086,3580841035718067681,12833906756440555697,3110053313117877122,631365563]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_81 : List (List Nat) := [[w70,w155,w8,w0,w3,w14,w24],[w155,w8,w0,w3,w14,w24,w117],[w8,w0,w3,w14,w375,w24],[w8,w0,w3,w14,w85,w173],[w376,w8,w0,w3,w14,w24,w173],[w376,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w377,w24,w173],[w33,w8,w0,w14,w173,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_81 : LevelN true s23_T 6 s23_d_6_81 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 110 [1388975514930294817,72351685247365780,1225968111770404894,11065348996449949632,3971079075179632947,1230436184016445811,2162596970366704739,288238964727643164,503433152]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_82 : List (List Nat) := [[w33,w256,w8,w0,w3,w24,w173],[w33,w256,w8,w0,w3,w24],[w8,w138,w3,w14,w24,w173],[w8,w0,w307,w14,w24,w74],[w8,w0,w307,w14,w173,w74],[w8,w99,w3,w14,w24,w173],[w70,w8,w0,w307,w14,w24],[w256,w8,w0,w307,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_82 : LevelN true s23_T 6 s23_d_6_82 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 110 [2535579573400646288,13514682039612483,1250344784939981892,10655535531689005409,14483666425485582364,1591637498814025729,2810406855377702917,13520948083941435,474155784]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_83 : List (List Nat) := [[w8,w0,w3,w378,w14,w24],[w8,w0,w3,w14,w379,w24],[w8,w0,w3,w14,w380,w24,w173],[w256,w381,w8,w0,w3,w14,w24],[w256,w8,w0,w3,w24,w117],[w8,w382,w0,w3,w14,w24],[w8,w0,w383,w3,w14,w24],[w384,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_83 : LevelN true s23_T 6 s23_d_6_83 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 164 [8246690295745516066,10055191302557958968,3473288527737340225,3747984568921206793,9834516417591057416,4918854072331110323,792695324029437875,17462699006116442995,12732382585870316326,8760407275101979445,9455313015909912848,2952820055]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_84 : List (List Nat) := [[w385,w8,w0,w3,w14,w24],[w33,w8,w309,w0,w3,w14,w24],[w311,w8,w31,w0,w3,w14,w24],[w311,w8,w98,w0,w3,w14,w24],[w8,w220,w0,w3,w14,w23,w24],[w33,w8,w220,w0,w3,w14,w24],[w8,w67,w0,w84,w3,w14,w24],[w8,w0,w84,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_84 : LevelN true s23_T 6 s23_d_6_84 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 105 [8300327640568525079,3113464765416159029,1518605020400661810,3508306347955430067,16071988700233540379,11664147141601471152,3036183377922957863,7508492829927285025,1536]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_85 : List (List Nat) := [[w8,w0,w3,w14,w120,w24],[w68,w8,w0,w3,w14,w24],[w8,w67,w0,w14,w23,w24],[w33,w8,w67,w0,w14,w24],[w8,w67,w0,w14,w74],[w8,w67,w0,w84,w14,w24],[w291,w8,w67,w0,w14,w24],[w8,w67,w0,w14,w120,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_85 : LevelN true s23_T 6 s23_d_6_85 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 223 [5062965315444881203,8302210017803929222,3536526585765303073,17502267482205369395,16161179924567171320,7512579408259997766,17587671449708021864,2157593399556082205,4612876791735616611,954481696082878372,795806588792402944,716671240163427844,11664079124278850082,7249139478447530151,12732804383518013088,803446876666900544,2500107960397640162,2325054450609898507,26849883168]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_86 : List (List Nat) := [[w68,w8,w67,w0,w14,w24],[w8,w0,w3,w76,w23,w24],[w33,w8,w0,w3,w76,w24],[w8,w0,w3,w76,w121,w24],[w8,w0,w3,w76,w386,w24],[w68,w8,w0,w3,w76,w24],[w8,w87,w0,w3,w14,w24],[w44,w8,w0,w3,w14,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_86 : LevelN true s23_T 6 s23_d_6_86 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 236 [291328938500731570,13897939419649668107,4662431992788295152,10030725359946580148,10055319209396189363,10035862101492426932,4948104326124292278,12258222273638730502,9530743022878406212,12334870389609591352,10031974473876646579,4085731535738004532,5240143469014649739,2177007418737962635,17597406024265577131,10055204481072933405,16072065826282846388,4647862167452846784,288301844814410888,11664063499756373038,11462774052337087560,1189660080886]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_87 : List (List Nat) := [[w33,w44,w8,w0,w14,w74],[w8,w0,w3,w14,w24,w387],[w8,w0,w226,w3,w14,w24],[w0,w226,w3,w14,w24],[w8,w0,w3,w14,w24,w388],[w70,w8,w94,w0,w14,w24],[w70,w8,w98,w0,w14,w23,w24],[w70,w8,w0,w209,w14,w23,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_87 : LevelN true s23_T 6 s23_d_6_87 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 136 [14262975062629015620,506429755831370992,4122824487206461745,16126083134379656161,8174362846687312688,10845559849349144595,12817330429310861417,16126205120755187148,13249638388248788385,279552452540020156,49611147968085086,51228493006204718,358632054323695839]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_88 : List (List Nat) := [[w126,w8,w389,w0,w3,w14,w24],[w8,w389,w0,w3,w14,w24],[w126,w8,w0,w390,w3,w14,w24],[w141,w8,w0,w3,w14,w24],[w33,w8,w0,w3,w14,w24,w271],[w33,w130,w0,w3,w14,w24],[w33,w8,w0,w3,w14,w24,w188],[w33,w8,w0,w3,w14,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_88 : LevelN true s23_T 6 s23_d_6_88 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 140 [795777225411827609,27340564470050603,14899878076983292806,8302116661356663310,17416390865231024929,3508316647903662109,14641202599036052355,14641397965017791667,3508316230995395475,10592469690848524345,662224721659770819]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_89 : List (List Nat) := [[w33,w8,w0,w3,w14,w391],[w33,w8,w0,w3,w14,w24,w392],[w8,w0,w393,w3,w14,w24],[w8,w0,w3,w14,w24,w394],[w70,w8,w182,w0,w14,w24],[w8,w182,w0,w3,w24,w117],[w33,w8,w0,w3,w372,w24],[w395,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_89 : LevelN true s23_T 6 s23_d_6_89 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 155 [3910355930671223267,4626116291965486128,12682665966340934497,103989550836265393,10845559849332367379,9476664598124271465,17301527962476106003,12350709299001629469,1953184678936099508,3910082600114621323,1275003047747534852,4141116489463869730,10522161492663]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_90 : List (List Nat) := [[w33,w8,w0,w3,w218,w24],[w8,w396,w0,w3,w14,w24],[w222,w8,w0,w3,w218,w24],[w33,w8,w0,w3,w274,w14,w24],[w33,w8,w0,w3,w346,w14,w24],[w33,w8,w0,w24,w74,w117],[w33,w8,w98,w0,w3,w14,w24],[w33,w8,w0,w209,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_90 : LevelN true s23_T 6 s23_d_6_90 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 120 [3459295694828372804,12912580100376081544,3707719515129484080,13308615675601951607,9696728437819120440,6919293076412872883,595631012488451216,9458543398131645056,253333062257353760]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_91 : List (List Nat) := [[w70,w33,w8,w98,w0,w14,w24],[w70,w33,w8,w0,w209,w14,w24],[w70,w33,w8,w99,w0,w14,w24],[w70,w33,w8,w0,w218,w24],[w70,w33,w8,w0,w24,w117],[w33,w214,w8,w0,w3,w24],[w397,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w398,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_91 : LevelN true s23_T 6 s23_d_6_91 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 121 [17416557776171128058,4907584410869429484,12880043263070941620,594957323273437184,7213466644751120443,16443838527838763782,7526420005471248433,3694659666315383686,8102881416696018868,3490416271570317744,496499]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_92 : List (List Nat) := [[w315,w8,w0,w3,w14,w24,w117],[w8,w0,w159,w3,w14,w24],[w0,w159,w3,w14,w24],[w245,w8,w0,w3,w24,w117],[w399,w8,w98,w0,w3,w14,w24],[w8,w98,w99,w0,w3,w14,w24],[w8,w98,w0,w3,w14,w218,w24],[w222,w8,w98,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_92 : LevelN true s23_T 6 s23_d_6_92 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 105 [279514894828127028,16081206153096973086,9358500603251309872,351838764875212851,16081206153096973086,6614481406737429425,3999205833082186667,15560678557637165060,4664129515386370603,37451538115359555]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_93 : List (List Nat) := [[w70,w400,w8,w0,w3,w14,w24],[w400,w8,w98,w0,w3,w14,w24],[w400,w8,w0,w3,w14,w24],[w8,w98,w0,w3,w14,w24,w117],[w276,w8,w99,w0,w3,w14,w24],[w70,w8,w229,w0,w3,w14,w24],[w70,w229,w0,w3,w14,w24],[w399,w8,w209,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_93 : LevelN true s23_T 6 s23_d_6_93 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 99 [3112753264617289892,13200973496615793463,3479755682007594801,17954608247952707060,17954603955235665165,1225061690606957837,16181630136478644489,12817051026710196913,382909869222572037]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_94 : List (List Nat) := [[w8,w0,w209,w3,w14,w218,w24],[w222,w8,w0,w209,w3,w14,w24],[w70,w216,w8,w0,w3,w14,w24],[w70,w144,w8,w0,w3,w14,w24],[w70,w144,w8,w0,w3,w24],[w144,w8,w0,w3,w14,w24],[w144,w8,w0,w3,w24],[w70,w8,w233,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_94 : LevelN true s23_T 6 s23_d_6_94 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 138 [1437723638181872672,11309148992236179327,16069971514360797188,12691140396283985825,13067390206689880888,12634762852744165560,3640935403697689940,10033511123853250888,3834123733365106867,2159679102598155054,3642059874079443851,10025831572524141451,16079849621189659474,2481]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_95 : List (List Nat) := [[w341,w8,w99,w3,w14,w24],[w70,w8,w0,w217,w3,w14,w24],[w70,w8,w0,w3,w14,w401,w24],[w8,w0,w217,w3,w14,w24],[w402,w8,w0,w3,w14,w24],[w8,w0,w3,w218,w24,w117],[w70,w8,w396,w0,w3,w14,w24],[w8,w0,w3,w317,w318,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_95 : LevelN true s23_T 6 s23_d_6_95 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 128 [12706257495121310175,12463046164782710864,2166307577042015754,1663821055038008064,3934290319916405424,10630522016737862419,4847111986455032632,9964553135307654020,3769565863364277687,1764042997772315]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_96 : List (List Nat) := [[w403,w8,w0,w3,w14,w24],[w8,w0,w235,w3,w14,w24],[w0,w235,w3,w14,w24],[w8,w404,w0,w3,w14,w24],[w8,w0,w3,w405,w14,w24],[w8,w406,w0,w3,w14,w24],[w8,w0,w253,w3,w407,w14,w24],[w8,w0,w3,w407,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_96 : LevelN true s23_T 6 s23_d_6_96 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 164 [5148818631695627063,1663486454948508532,5081233870034960711,16437581055568969828,8206822971867340273,1748667970874385010,16468409440845185343,8728293966787818161,7000607044986488947,7282620448506389014,13405995819349988642,29330054225990160,6]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_97 : List (List Nat) := [[w408,w8,w0,w253,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_97 : LevelN true s23_T 6 s23_d_6_97 := levelStep_fast (nl := 337) (nx := s23_x_5) (decHints s23_P 6 [11867490]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_d_6 : List (List Nat) := ((((((s23_d_6_0 ++ (s23_d_6_1 ++ s23_d_6_2)) ++ (s23_d_6_3 ++ (s23_d_6_4 ++ s23_d_6_5))) ++ ((s23_d_6_6 ++ (s23_d_6_7 ++ s23_d_6_8)) ++ (s23_d_6_9 ++ (s23_d_6_10 ++ s23_d_6_11)))) ++ (((s23_d_6_12 ++ (s23_d_6_13 ++ s23_d_6_14)) ++ (s23_d_6_15 ++ (s23_d_6_16 ++ s23_d_6_17))) ++ ((s23_d_6_18 ++ (s23_d_6_19 ++ s23_d_6_20)) ++ (s23_d_6_21 ++ (s23_d_6_22 ++ s23_d_6_23))))) ++ ((((s23_d_6_24 ++ (s23_d_6_25 ++ s23_d_6_26)) ++ (s23_d_6_27 ++ (s23_d_6_28 ++ s23_d_6_29))) ++ ((s23_d_6_30 ++ (s23_d_6_31 ++ s23_d_6_32)) ++ (s23_d_6_33 ++ (s23_d_6_34 ++ s23_d_6_35)))) ++ (((s23_d_6_36 ++ (s23_d_6_37 ++ s23_d_6_38)) ++ (s23_d_6_39 ++ (s23_d_6_40 ++ s23_d_6_41))) ++ ((s23_d_6_42 ++ (s23_d_6_43 ++ s23_d_6_44)) ++ ((s23_d_6_45 ++ s23_d_6_46) ++ (s23_d_6_47 ++ s23_d_6_48)))))) ++ (((((s23_d_6_49 ++ (s23_d_6_50 ++ s23_d_6_51)) ++ (s23_d_6_52 ++ (s23_d_6_53 ++ s23_d_6_54))) ++ ((s23_d_6_55 ++ (s23_d_6_56 ++ s23_d_6_57)) ++ (s23_d_6_58 ++ (s23_d_6_59 ++ s23_d_6_60)))) ++ (((s23_d_6_61 ++ (s23_d_6_62 ++ s23_d_6_63)) ++ (s23_d_6_64 ++ (s23_d_6_65 ++ s23_d_6_66))) ++ ((s23_d_6_67 ++ (s23_d_6_68 ++ s23_d_6_69)) ++ (s23_d_6_70 ++ (s23_d_6_71 ++ s23_d_6_72))))) ++ ((((s23_d_6_73 ++ (s23_d_6_74 ++ s23_d_6_75)) ++ (s23_d_6_76 ++ (s23_d_6_77 ++ s23_d_6_78))) ++ ((s23_d_6_79 ++ (s23_d_6_80 ++ s23_d_6_81)) ++ (s23_d_6_82 ++ (s23_d_6_83 ++ s23_d_6_84)))) ++ (((s23_d_6_85 ++ (s23_d_6_86 ++ s23_d_6_87)) ++ (s23_d_6_88 ++ (s23_d_6_89 ++ s23_d_6_90))) ++ ((s23_d_6_91 ++ (s23_d_6_92 ++ s23_d_6_93)) ++ ((s23_d_6_94 ++ s23_d_6_95) ++ (s23_d_6_96 ++ s23_d_6_97)))))))
set_option maxRecDepth 16384 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_6_0 (LevelN_append s23_l_6_1 s23_l_6_2)) (LevelN_append s23_l_6_3 (LevelN_append s23_l_6_4 s23_l_6_5))) (LevelN_append (LevelN_append s23_l_6_6 (LevelN_append s23_l_6_7 s23_l_6_8)) (LevelN_append s23_l_6_9 (LevelN_append s23_l_6_10 s23_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_12 (LevelN_append s23_l_6_13 s23_l_6_14)) (LevelN_append s23_l_6_15 (LevelN_append s23_l_6_16 s23_l_6_17))) (LevelN_append (LevelN_append s23_l_6_18 (LevelN_append s23_l_6_19 s23_l_6_20)) (LevelN_append s23_l_6_21 (LevelN_append s23_l_6_22 s23_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_6_24 (LevelN_append s23_l_6_25 s23_l_6_26)) (LevelN_append s23_l_6_27 (LevelN_append s23_l_6_28 s23_l_6_29))) (LevelN_append (LevelN_append s23_l_6_30 (LevelN_append s23_l_6_31 s23_l_6_32)) (LevelN_append s23_l_6_33 (LevelN_append s23_l_6_34 s23_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_36 (LevelN_append s23_l_6_37 s23_l_6_38)) (LevelN_append s23_l_6_39 (LevelN_append s23_l_6_40 s23_l_6_41))) (LevelN_append (LevelN_append s23_l_6_42 (LevelN_append s23_l_6_43 s23_l_6_44)) (LevelN_append (LevelN_append s23_l_6_45 s23_l_6_46) (LevelN_append s23_l_6_47 s23_l_6_48)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_6_49 (LevelN_append s23_l_6_50 s23_l_6_51)) (LevelN_append s23_l_6_52 (LevelN_append s23_l_6_53 s23_l_6_54))) (LevelN_append (LevelN_append s23_l_6_55 (LevelN_append s23_l_6_56 s23_l_6_57)) (LevelN_append s23_l_6_58 (LevelN_append s23_l_6_59 s23_l_6_60)))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_61 (LevelN_append s23_l_6_62 s23_l_6_63)) (LevelN_append s23_l_6_64 (LevelN_append s23_l_6_65 s23_l_6_66))) (LevelN_append (LevelN_append s23_l_6_67 (LevelN_append s23_l_6_68 s23_l_6_69)) (LevelN_append s23_l_6_70 (LevelN_append s23_l_6_71 s23_l_6_72))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_6_73 (LevelN_append s23_l_6_74 s23_l_6_75)) (LevelN_append s23_l_6_76 (LevelN_append s23_l_6_77 s23_l_6_78))) (LevelN_append (LevelN_append s23_l_6_79 (LevelN_append s23_l_6_80 s23_l_6_81)) (LevelN_append s23_l_6_82 (LevelN_append s23_l_6_83 s23_l_6_84)))) (LevelN_append (LevelN_append (LevelN_append s23_l_6_85 (LevelN_append s23_l_6_86 s23_l_6_87)) (LevelN_append s23_l_6_88 (LevelN_append s23_l_6_89 s23_l_6_90))) (LevelN_append (LevelN_append s23_l_6_91 (LevelN_append s23_l_6_92 s23_l_6_93)) (LevelN_append (LevelN_append s23_l_6_94 s23_l_6_95) (LevelN_append s23_l_6_96 s23_l_6_97)))))))
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 777 = s23_d_6.length := by decide +kernel
def s23_d_7_0 : List (List Nat) := [[w5,w0,w9,w3,w14,w24],[w0,w9,w3,w6,w14,w24],[w0,w9,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_0 : LevelN true s23_T 7 s23_d_7_0 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 163 [1234796787773019367,170593700158732145,16174521816663450142,10186585806124089364,72195083807515376,16943420861776526512,3315809989242072754,13220294491732904207,12963245455070855413,1106648700214287129,2746963910261365540,13288754668021246827,5104947905743586998,13382092051994388178,16005600621690039042,13771774130752550774,2847481]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_1 : List (List Nat) := [[w0,w9,w3,w14,w24,w109],[w8,w71,w0,w9,w3,w14,w24],[w8,w71,w9,w3,w14,w24],[w29,w8,w0,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_1 : LevelN true s23_T 7 s23_d_7_1 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 284 [2257751823705003895,5914679956684821799,6135685161122342181,2288380708657714530,3099244133141656568,18069003689328239882,2382810454459279171,1090171436044124897,1531031556246409244,1302123038037382481,17704251305022587410,10517249922864140802,14000598336031640690,14045966516730593524,12763777555521613652,18090767346123759871,2163078362215436721,2562793623647744210,16496774310548808997,8165271656167898159,93486302861791527,1230064689181564849,1234005067213986560,429445197268655618,84038226]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_2 : List (List Nat) := [[w25,w8,w9,w3,w14,w24],[w8,w9,w3,w14,w18,w24],[w42,w8,w0,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_2 : LevelN true s23_T 7 s23_d_7_2 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 202 [8071013973706801266,2315599035750466055,17447540900325818882,16285579214912152112,2184334124170348792,3739872405533961650,12961981102560602919,9758041118492821174,7728777579644532407,13164555120832737822,8596002948375276324,1160154165496033611,5409155528470391568,16480094128517630721,1303423921907830800,13262620877874994690,460904183079]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_3 : List (List Nat) := [[w42,w8,w9,w3,w14,w24],[w8,w43,w9,w3,w14,w24],[w44,w8,w9,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_3 : LevelN true s23_T 7 s23_d_7_3 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 195 [16841011883878599499,7721054732282117904,13020270784626921297,13195351519047600900,13296515825487048932,8873542301405983926,3886695074849909611,6156718020077467312,1126640840809215346,73485744304466468,369899151518144399,1005886972856784160,11020486350361219690,8246902847431528528,11100804149936616162,13485252985176519202,2679119644180664866,17461831008081993646,17679777371204411314,320931]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_4 : List (List Nat) := [[w8,w0,w50,w9,w3,w14,w24],[w8,w0,w50,w3,w14,w24],[w12,w8,w0,w9,w3,w14,w24],[w266,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_4 : LevelN true s23_T 7 s23_d_7_4 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 272 [8105302511971664386,2678831577314631681,16306446225726817473,6194334188005852146,12817809697572042335,5931968579755996656,11958399270092146002,792638757651116157,2379348393964388940,144680337589870855,13308382139376591362,10352383520131494896,360481533188108479,5814603760024993087,13909216822232622960,7710374626068840964,5936292200705970256,152561636972823042,5959936447180643106,2892651136597426770,7099957955753097714,16293462710029525586,792829256110583302,508579920]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_5 : List (List Nat) := [[w8,w0,w51,w9,w3,w24],[w8,w0,w3,w14,w409,w24],[w79,w8,w0,w9,w3,w14,w24],[w79,w8,w0,w9,w3,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_5 : LevelN true s23_T 7 s23_d_7_5 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 228 [2446055872211104994,10312719670463058658,5425548283909320226,2459442732598451819,3618276293480882724,16299145918423675442,2191878788414039730,12818654263783460338,5918682218083591350,5436209080693115747,7347740899754161934,16479204759899791104,4569761964346198816,7720171477799134386,3354941389145843378,1038966685226967711,7730982643112289573,16480253363894007147,6875302012448270003,5414422629746216444,13055455047724610123,3325114630172255204,2460410341102856543,1987109]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_6 : List (List Nat) := [[w79,w8,w0,w3,w14,w24],[w79,w8,w0,w3,w24],[w8,w0,w3,w14,w24,w242],[w139,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_6 : LevelN true s23_T 7 s23_d_7_6 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 206 [5437173284332681035,220325498817054391,3941330327716217055,13141045479907069430,2370778358401216484,5934070806734392139,13029158975013785074,6385956891610833910,5427091232434097771,11505867989603806030,6832206775236012537,1005745684721147467,6602266014735553130,14553706504035282914,153687734109740633,16203714111470051813,8220570643573088035,6647121002456633877,2908867229486764112,5916649430430198110,6135350908832524623,2187036350196360482,777445599]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_7 : List (List Nat) := [[w8,w0,w9,w3,w14,w23,w24],[w33,w8,w0,w9,w3,w14,w24],[w8,w0,w9,w3,w14,w24,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_7 : LevelN true s23_T 7 s23_d_7_7 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 223 [504411316206568192,481888480935408311,1004337905702854401,8939072107794522346,16071342520882225003,7711456970749643232,13694866270103139040,8985451880560446320,17752962279061844279,16000710798513150899,8065399328592325403,7772487262759224144,99031858037342059,853706524444766315,17777008913337223936,12684024317594257635,30129854574693878,8070579565229977093,16163434795103169392,4572928722747217,17679377672457941074,17356597421707059065,360552810791714308,94493021858590]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_8 : List (List Nat) := [[w70,w8,w0,w9,w3,w14,w24],[w8,w0,w9,w3,w14,w24,w117],[w262,w8,w0,w3,w14,w24],[w8,w246,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_8 : LevelN true s23_T 7 s23_d_7_8 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 266 [14030948005393141239,16075863711040214902,16078503941821012464,17579437601975130864,16281322239784562799,6869492737988814188,6141508017076262227,6225465208496018884,366761479768170325,7714944157123564368,8482514460743259499,17777233213019599659,17461038612254643560,17777233337775142169,5922871597536414989,17356603543611696627,7734568483584765710,12790507584201953643,8430432896422175,12838392409210905057,12733330490983066400,5074246279999669,1256818786810605057,144121819538917377,16145422325298299152,144641901660598454]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_9 : List (List Nat) := [[w8,w0,w3,w14,w249,w24],[w241,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w250],[w410,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_9 : LevelN true s23_T 7 s23_d_7_9 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 239 [12888135689187766817,2583900144209719789,8204170778766278947,12835592852615928027,16068881957578136333,2223393591484416769,16234092054772327266,2157754027486548227,5425542455502167888,1509798013380256945,2306425621828188128,2461141517727873838,3148317483296887335,13506685001134750481,10379583464672787382,13474807470905750016,9377201115268486511,76846934935026418,279541039123902849,16265641462549623326,206268947893178]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_10 : List (List Nat) := [[w5,w8,w71,w3,w14,w24],[w25,w5,w8,w3,w14,w24],[w5,w8,w3,w14,w18,w24],[w42,w5,w8,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_10 : LevelN true s23_T 7 s23_d_7_10 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 207 [1231471813978049553,12834697186635132432,12758716763072511269,463692660863630879,8070575740665289533,1314500991816433937,2513026253247742208,7719837952718004318,1306762636922257665,3977221294708236580,12830105368682290035,12775322750731428623,9562474286887412205,16479035476202179447,13525120961946509680,1734249870096681748,18283972238087256878,973778]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_11 : List (List Nat) := [[w5,w8,w43,w3,w14,w24],[w44,w5,w8,w3,w14,w24],[w33,w5,w8,w0,w3,w14,w24],[w5,w8,w0,w248,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_11 : LevelN true s23_T 7 s23_d_7_11 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 233 [12961765522280617233,1256804956124167711,1165889057673847264,2588362387672145841,842379544046057403,16072990377219439547,2382719467187466769,12763569758226415906,13487753130132839355,13474975722472808222,2319918618040515328,2319372530582515984,843782470586338737,12612330815381364843,15780628168302396418,6604231851641598432,1158193667173798107,13475899291573552736,1157455579829305440,12734977981337549744,205737753818557]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_12 : List (List Nat) := [[w70,w5,w8,w0,w3,w14,w24],[w5,w8,w0,w3,w14,w24,w117],[w247,w5,w8,w0,w3,w14,w24],[w8,w411,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_12 : LevelN true s23_T 7 s23_d_7_12 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 245 [1225552083539587344,1225014879773176503,360303044278988987,45042632065306446,8001682701411182320,12805338163044158394,7608424466465431025,6004217637563998529,13672285732665520823,1303143087061794234,12707763346466350514,1255868485145964781,13521795902866858683,17297113470673689527,12913708056952152349,10213521978026996149,13669932657392991158,1665696051236682685,207530818675396940,16225100230887125534,1734202178748379507,16213264396234907409,100173050764808]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_13 : List (List Nat) := [[w412,w8,w0,w3,w14,w24],[w8,w0,w3,w6,w14,w18,w24],[w8,w0,w3,w6,w14,w24,w173],[w44,w8,w0,w3,w6,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_13 : LevelN true s23_T 7 s23_d_7_13 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 199 [1184574109789454448,16149908678217040000,2184333644345434145,2821225890644516098,17437939964827271425,2166145694031864006,3027739029001994275,83078007673192489,967997246715076097,2458419016023148806,2810248495118790656,6944869342081057394,18063694160332858336,39690171194221242,16149910467085729794,688807800899]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_14 : List (List Nat) := [[w69,w8,w0,w3,w14,w24],[w145,w8,w0,w3,w14,w24],[w8,w0,w3,w6,w14,w24,w117],[w247,w8,w0,w3,w6,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_14 : LevelN true s23_T 7 s23_d_7_14 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 280 [3610497615800677235,2317153923739906,18160233226153171811,14065779591108899871,233641565093999423,12683177028202987952,13794298816633221123,551349471913062833,266751427551043057,2440700866449356551,10445749555726020505,1992502239913772746,12725750742798462122,265777265206398977,14817319657616180144,8750983091077198095,2315003638955989803,1946030255564004147,1975099960596136368,1040104671739648873,12041248448376871684,750519696620658810,11653822827453874272,13068069125063159482,1993523048463479633,10]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_15 : List (List Nat) := [[w262,w10,w8,w0,w3,w14,w24],[w10,w8,w0,w27,w3,w14,w24],[w8,w0,w27,w3,w14,w24],[w266,w10,w8,w0,w3,w14,w24],[w10,w267,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_15 : LevelN true s23_T 7 s23_d_7_15 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 241 [793229524197900832,1018341084300837296,1153061145537261472,12613196200730996769,9605879052886062,13314201992053858832,12835294275772555858,11687718383636186912,2307815542234479346,3593601894435666727,513975515120533509,2752226185095618816,17303971019100399144,281605173170402,9447972241204621858,16186661767559781154,802383032602010145,2314885551939646750,190028526093668352,10100320707971615787,12694247673134777271,809378728913665]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_16 : List (List Nat) := [[w267,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w153,w24],[w8,w0,w3,w14,w153,w24],[w269,w10,w8,w0,w3,w14,w24],[w269,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_16 : LevelN true s23_T 7 s23_d_7_16 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 293 [1159428513490776433,17370807151971800849,1232876965310087965,1347186666555253216,12958461234002137134,12914283831224283573,9286914116016718256,3106131015220562955,2314926009066391307,13315467390264740619,3509178452107522976,12930682750992863987,12804209507818614579,3533948191000805808,17703722562755801394,12804718025988838429,12732151926334129008,6967942948947217457,9345451030840300787,836274297715559963,12804219773409688075,3400413101872427696,13766175785272586431,3103854371800292147,17506507266727260722,16209410501256373196,806622806391612607,800263093571728099,1957758704792843035,12905938891672591155,49]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_17 : List (List Nat) := [[w275,w10,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w24,w147],[w8,w0,w3,w14,w24,w147],[w276,w10,w8,w0,w3,w14,w24],[w276,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_17 : LevelN true s23_T 7 s23_d_7_17 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 276 [13403311660377489594,837874734464739008,18017565861915274069,2159927511413598823,17924830818048379923,286272592519334983,13188557500055186090,8102170008223920819,795998168607670704,14604514754764319450,14384663969890228897,13930160970742494136,2159935374504566257,10476813047625132357,10790503496577577362,8793693508798606330,14453546093849975306,13162337219424624113,12806735416494125744,12875995400371286192,286272841202705072,14609443659232049675,9919918335982743958,17978578686769749771,11581738903941065987,795898032198564395,833371100052401963,45527767465]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_18 : List (List Nat) := [[w10,w8,w148,w0,w3,w14,w24],[w10,w8,w71,w0,w3,w14,w24],[w25,w10,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w18,w24],[w42,w10,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_18 : LevelN true s23_T 7 s23_d_7_18 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 281 [12161230477409700492,18017677709559172170,2450497561974519707,12257568252555100272,175764699001629227,1154383713349497202,5899525024430342177,13866720343780446384,2157226077127049732,2165034739854073638,1688980711275167755,2315378485184431888,2310348816722698272,12777239202994633664,4049600424725054032,2500115869849488259,3472878030380987643,2918088604846813808,11550390678496997899,9664153879194033138,525596789261926657,1153285486169489998,10142994711556148043,64378274913449912,17294050175257419339,52375]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_19 : List (List Nat) := [[w10,w8,w43,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w24,w173],[w311,w10,w8,w0,w3,w14,w24],[w44,w10,w8,w0,w3,w14,w24],[w33,w10,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_19 : LevelN true s23_T 7 s23_d_7_19 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 284 [53306381150785536,13093092284433499983,573678921974457925,2313444824268802567,4765127340913068159,5899595348379189727,12961972095610661780,8246777150987951906,12682736927031549730,1154172607677530624,3131421214851514384,1153486312803983472,2781364588413722880,7381926640653607904,135796453689832034,2157831641002352699,2386358878609854359,3126671406703845906,144715962368990714,10142303176106183922,796604386763043703,13402777478240433947,4264921916436947121,6626070602178310328,1945585808231642123,480276316371712]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_20 : List (List Nat) := [[w10,w8,w0,w248,w3,w14,w24],[w70,w10,w8,w0,w3,w14,w24],[w10,w8,w0,w3,w14,w24,w117],[w247,w10,w8,w0,w3,w14,w24],[w165,w0,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_20 : LevelN true s23_T 7 s23_d_7_20 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 281 [14558864869408722944,820793175097112182,12101447795633449978,13419497644158028455,10422367730299575200,826030614509939723,11538793375859261227,383615325033929531,8933183860176012218,4268017182340178105,13066545270667348491,14141503599937815349,3767487652932439864,10951842485821879067,10740505345719541792,4293353144396313055,12008315262070798875,6697057612165406604,14744978737042848423,3711869570827033514,5340049400690813544,9548445423702056436,17487620149861712612,5310503421246450540,11181078445713121118,1206949772751332]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_21 : List (List Nat) := [[w8,w71,w0,w3,w14,w73,w24],[w8,w0,w3,w11,w14,w73,w24],[w29,w8,w0,w3,w14,w73,w24],[w25,w8,w0,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_21 : LevelN true s23_T 7 s23_d_7_21 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 251 [3131610567554740919,13991599604606393164,2457587743337005282,5196577117654057784,9358298922905612593,12804434079514330357,49552082111373601,2705807634455526527,2500090574676324978,1016443189593235995,10052561250057060784,147914215549155762,12805802562511863588,3178264920356036082,9807502440557295650,12804069765754327473,12851966299496991161,2457677851500878625,1946030088631951643,2460973609860082639,158192244615231532,3526921193374302363,1955163339288724194,2308940044896575777,1573858130]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_22 : List (List Nat) := [[w8,w413,w0,w3,w14,w24],[w8,w0,w3,w14,w73,w409,w24],[w241,w8,w0,w3,w14,w73,w24],[w414,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_22 : LevelN true s23_T 7 s23_d_7_22 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 209 [1851287385023807857,11180663442075934766,1157724244758567346,1626326204969064216,11204398289963062801,15784671626717784862,3612770475549867443,10511290701255717467,3797857521401705271,3785589892430116171,11033241960385309515,12186163651772886451,12879329422464487903,1374359563175571940,3502460972973011747,2893320435203630256,16077886000762857256,2676871177144118673,16839771112190387746,24145]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_23 : List (List Nat) := [[w8,w43,w0,w3,w14,w73,w24],[w8,w0,w3,w14,w73,w24,w173],[w311,w8,w0,w3,w14,w73,w24],[w44,w8,w0,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_23 : LevelN true s23_T 7 s23_d_7_23 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 264 [4680852203033654439,17589725402862077098,18226983866546583837,6175017712639230273,1881930363696190897,4774416369034986928,2389755478149637934,2161586724017422881,7646537817925005386,12935325635972669919,3005741662655452770,2376108258154652571,8481046252688726898,4087612535697945671,6464093821966332291,2387240139599076130,12739027437062406692,8377864587757101573,2158435479045489700,4661752574865694698,7233258048748546180,4909576644220008884,4761697548633198146,12698776502504735780,3118289898934755074,106634740]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_24 : List (List Nat) := [[w33,w8,w0,w3,w73,w24],[w8,w0,w171,w3,w14,w24],[w8,w0,w3,w14,w73,w415,w24],[w269,w8,w0,w3,w14,w73,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_24 : LevelN true s23_T 7 s23_d_7_24 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 240 [1959544613801931635,1961163376188405896,1960684060753539507,16139845326160302019,3502618473651352193,3106909520779778819,12817133496120351643,2159671594725536182,16112660236977511323,1984318369219427249,11172053653610267063,12757324020989008667,800263093395495721,2157683676100139803,11172088300601204554,829145066176519116,13158281211247720886,12803929151723123121,7940613265983386032,12840654907333850060,3328635320776465201,2158406830484370428,3817678088869721051,5977184572137419187,6787685709904822323,11182635355666094891,16241552839618995]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_25 : List (List Nat) := [[w8,w0,w248,w3,w14,w73,w24],[w8,w0,w3,w14,w73,w24,w74],[w70,w8,w0,w3,w14,w73,w24],[w36,w8,w0,w3,w14,w73,w24],[w8,w0,w3,w14,w73,w24,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_25 : LevelN true s23_T 7 s23_d_7_25 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 295 [6567344075810962029,5063880277345240324,4943715742095515123,16436732021124570612,13969970609657373857,13199569238665531234,9168235865342155633,12817062149231018428,17996869862145336756,4734438802336742173,16076505110624771140,16239484863079617,1971552020560281627,14030896328346443255,10967254952453715830,11079381993171950491,13959392731779293427,17595333165770924537,14461585466242126012,12804860396630121973,16112242939944479297,11260604511978744769,4629850246000538696,4943715716237630963,2158637106378066541,1964697193321022570,6792346548090202692,11185167082396005275,11665197369638385971,259911649334631235]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_26 : List (List Nat) := [[w8,w0,w3,w14,w24,w236],[w66,w8,w0,w3,w14,w24],[w416,w8,w0,w3,w14,w73,w24],[w8,w71,w0,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_26 : LevelN true s23_T 7 s23_d_7_26 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 274 [12939733506177757875,11050476978737263426,3616719570775258155,4948081545946866353,11389375033037001881,11203438115654147648,3006629489494231195,15122834359088894431,9524301742394153873,17994727815224207259,12228570041217038962,11064487332351288388,9952384824622403023,2159961572841217865,13555264862168237243,4774329393500238916,1221675967597098027,12890485496534539572,7220566748531282745,16090549971964347206,14262148790227858897,15122878820099892516,16111858424311782902,16076186467895843281,15122833685304286161,17086078720748890797,14245659724816044511,140722]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_27 : List (List Nat) := [[w8,w0,w3,w11,w14,w24,w109],[w29,w8,w0,w3,w14,w24,w109],[w25,w8,w0,w3,w14,w24,w109],[w8,w0,w3,w14,w18,w24,w109],[w42,w8,w0,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_27 : LevelN true s23_T 7 s23_d_7_27 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 298 [2173309136532875042,2458193578189988129,2761379602045657567,12691194456198619306,17490136126308948881,16087461266634395165,16111937826259768801,6135351138676446945,12722837799969563285,13988868904971869073,2460695358500626244,5972426355925721232,49551832826126930,2674620179291057084,16439304415161250418,11393528860478483218,9388600806042630434,13340264259919176579,16090163129621881407,9015630616803458273,1879858541429383065,16075915399855530463,13034744566710444273,3249267640468223159,2157736533248778529,17428652583411638063,17428698802431033812,308405]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_28 : List (List Nat) := [[w8,w0,w3,w14,w24,w109,w173],[w311,w8,w0,w3,w14,w24,w109],[w8,w417,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w109,w242],[w410,w8,w0,w3,w14,w24,w109]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_28 : LevelN true s23_T 7 s23_d_7_28 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 265 [17448958331445208610,2459293744149983005,11859264423716350310,8224261705134359588,10837760381253917298,1306737778877613461,7359416318683477274,11859113658755916193,16258805481842241830,279595510340394498,1231753325905510673,1270826514066577175,2473130277516697089,11070941529355252191,14132808323512738458,3068343680817553185,16305594995290297681,2457297350209250643,38111829101226]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_29 : List (List Nat) := [[w180,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w23,w24,w109],[w33,w8,w0,w3,w14,w24,w109],[w8,w0,w3,w14,w24,w109,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_29 : LevelN true s23_T 7 s23_d_7_29 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 236 [17438504978248524402,9377232325110304541,2157382422645338722,17428654640405340703,2260332371268017658,17601250636103897848,11164950181019045661,4076268457217508500,16111919083291252280,16101128117708000753,10851780570916202449,13695326738475295593,4846750596381014689,16072396005175139652,792828980202392561,3713651864308517264,11131344077946512723,362146063739515359,7594789237447208437,11859219605749303978,8073399943909459092,7117424]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_30 : List (List Nat) := [[w70,w8,w0,w3,w14,w24,w109],[w8,w0,w326,w3,w14,w24],[w8,w0,w3,w14,w24,w109,w418],[w276,w8,w0,w3,w14,w24,w109],[w8,w0,w3,w14,w24,w109,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_30 : LevelN true s23_T 7 s23_d_7_30 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 254 [17449609803523291799,8621741890433589293,11990085737443397792,2059557945051313766,5279267736204764822,2083594851616811626,16071952447146957354,12016705564779084513,8807818947085918120,11725098062183074426,10532688698151926110,5340031838281378466,12208302481136557129,10503707333175083743,12219930634522122900,3919638739455748382,5700978666930206310,10500821566770927962,11854745831387470154,5124333832226694762,34887]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_31 : List (List Nat) := [[w8,w0,w3,w14,w24,w109,w236],[w114,w8,w0,w3,w14,w24],[w8,w0,w163,w3,w14,w24],[w419,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_31 : LevelN true s23_T 7 s23_d_7_31 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 230 [2502481476440046123,3794918107841730857,7166216884258550250,766485099915211876,8828213756546644483,11791455390768792691,16094532710389004852,17524021331928396769,12268987654871473949,2819859533263053892,2803000589626057790,2666939274636698654,5044839870405681184,17799034174991394664,8147382748246736941,9300304320007308257,16145709303755530609,6775294081326263105,486]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_32 : List (List Nat) := [[w183,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w185,w24],[w165,w8,w71,w0,w3,w14,w24],[w29,w165,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_32 : LevelN true s23_T 7 s23_d_7_32 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 260 [5839895946282691706,829900800559805010,8540144504760042207,14900841432245057030,801188451141290918,6079018232786453215,206896485546984159,12921810723837702335,16433903600539864885,13068072159786685553,4774171920565396565,16438470631816586305,9690591931027813377,3543757936864360070,5846254049873367775,6176053767552958469,1359894870276645420,13871613846176091254,8155442928693880100,3311712727592342239,1591269218293536161,13215339567872079340,14705061208515179186,23945308470072910,2428948029074566224,5921887323482451186,85]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_33 : List (List Nat) := [[w42,w165,w8,w0,w3,w14,w24],[w165,w8,w0,w3,w14,w23,w24],[w33,w165,w8,w0,w3,w14,w24],[w8,w71,w0,w81,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_33 : LevelN true s23_T 7 s23_d_7_33 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 249 [2167040093602050401,17602120456082010491,7219009480660123949,8872398805840329595,5168127060312830222,4820180394235204319,8882264270888967755,17335616633903641723,16072010065087066157,27026427056787202,13198768357310853300,4913077695563445314,1974342746378593516,3131801298730758580,4837674289038489387,206886119609355972,1359817982985125960,14143700049076372608,3311345423268044623,1495512909207225346,801082051069561886,17637452797673429851,13977783559999541549,17371829479934914845,1496533281307320877,3196248605589573678,3310242632923160053,146]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_34 : List (List Nat) := [[w8,w0,w81,w3,w14,w24],[w71,w0,w81,w3,w14,w24],[w0,w81,w3,w14,w24],[w339,w71,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_34 : LevelN true s23_T 7 s23_d_7_34 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 227 [16162331513766793745,4043654937279394481,15122853679918658754,1666637607413173285,13984259661727012641,16081102759474431172,9420161389469496449,3313754182274261727,3310388042772176850,13840456588708409586,3320053287354576381,15857490608303183692,2167694730134942177,1810184761616249567,13093565769673740334,11758328199027830256,796067169074623199,72422751374871387,3310659395378749361,16131035343960563683,17456761241965817922,15876365113505035309,3310273466772762096,4818812655294595204,16145708958660774938,3320492457500760865,16077315968060821776,4818748117340781378,1027629259979555101,1527470859]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_35 : List (List Nat) := [[w25,w8,w71,w0,w14,w24],[w25,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w110,w24],[w111,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_35 : LevelN true s23_T 7 s23_d_7_35 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 211 [1163582438456168928,16502312829556167262,76842698740336385,1153484480464420872,1224998194654482464,12762733914356715536,3328353655770538239,2158344860963299127,1373880467030143853,2283750251899720385,3174829788672830715,373218276326735916,3184820165285175051,7204364283221860531,16232430955017474417,16077308340168693617,17372180233321313618,9015629086340485475,5971595027447623155,228606631602236423]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_36 : List (List Nat) := [[w8,w71,w0,w3,w14,w24,w78],[w8,w71,w0,w3,w14,w78],[w8,w0,w3,w14,w24,w78],[w8,w0,w3,w14,w78]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_36 : LevelN true s23_T 7 s23_d_7_36 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 236 [17382842526343507441,10168551546895316013,16081177650853502780,5625490693612968274,16176384599606504949,2683595978039438834,12881898871306170544,1527528505504378389,1275066121483841852,16085744456057953793,1225790423032909138,7661431184430276529,12751148454028120081,17294879565213119920,5891769899115357725,1359897737878698300,7124547057401557962,1247867636513385968,1240229277965102581,5784361280695767397,10378091103655387871,18013079105461248735,9352114812734768685,1901327306356764153,7052355799515217694,7124480185273217987,2283607593185047499,18101706266013200891,3310398811105799664,8277610648385335542,1]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_37 : List (List Nat) := [[w399,w8,w0,w3,w14,w24],[w105,w8,w71,w0,w3,w14,w24],[w105,w8,w71,w0,w3,w14],[w105,w8,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_37 : LevelN true s23_T 7 s23_d_7_37 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 206 [16228490301585428849,9300490786266027889,135485318684139281,16238173807470906142,2695173420912827913,17317149936989691669,14220242127057942317,3665672960730010306,3313191232956637606,5900069533394212247,5971841344838718175,3311641842357531359,17412374050749937079,6733689781565347629,17370941263992512347,3310604717158134317,801078958709924308,2283625190116776795,1289751353886839825,6651624640435216742,5367433943942056689,1113197267282624769]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_38 : List (List Nat) := [[w8,w71,w0,w11,w14,w24],[w8,w71,w0,w3,w14,w24,w173],[w44,w8,w71,w0,w3,w14,w24],[w33,w8,w71,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_38 : LevelN true s23_T 7 s23_d_7_38 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 204 [3310196397640124385,16502734973284507912,2387225755493798417,16091665069917671710,78863511259779682,154213446464905953,9430276906900202028,12837355564982731042,2382734245919993333,1161385622743756273,7354719237485707771,2328361080919822593,1738451063461251867,775224445377304,3310412005236584885,199760187110458212,38281645575571486,3311272545918149343,3196160584072814839]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_39 : List (List Nat) := [[w8,w71,w0,w248,w3,w14,w24],[w8,w71,w0,w14,w24,w74],[w70,w8,w71,w0,w3,w14,w24],[w70,w8,w71,w0,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_39 : LevelN true s23_T 7 s23_d_7_39 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 235 [723518430795476464,72339422412927493,12682248705180839413,1612294588810134528,17317149876877975376,16163947018546669613,3521753274480911606,361147783213699504,2296948501316296558,3310955317646516048,6994126198148112488,9430256905231664480,198352665381507081,13882419376934805248,12889314228347612934,459374183719109632,12889390141720771358,17729278716345331184,13271533083088549677,2162256396368675410,3313822231778894559,17345173084075000036,15059986436012707650,17299784055385701125,3313333070203680045,5787213939295080645,5548429669712]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_40 : List (List Nat) := [[w8,w71,w0,w3,w14,w24,w117],[w247,w8,w71,w0,w3,w14,w24],[w57,w8,w0,w3,w14,w24],[w294,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_40 : LevelN true s23_T 7 s23_d_7_40 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 292 [6573358658198121971,16079454152617734415,12337763690545790594,9668658146025221619,2679064925859898809,13453689266031145265,16102671000952508954,6137371376970939778,1252668662056403653,2382780605376886197,5878005703351751954,4818670401682101548,9607615459159071546,7373965089023158323,16317069571001752405,2893346225521932033,16275765125618433826,2572083406244546082,144682192482272622,5781218602099388930,9165304024548938463,37075541520025405,17517625287603927824,4251462932852193581,16082832710310949667,2315413309786239201,4251463172830739232,1953235325100032944,83]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_41 : List (List Nat) := [[w294,w8,w0,w3,w24],[w296,w8,w0,w3,w14,w24],[w8,w0,w3,w11,w14,w24,w117],[w8,w297,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_41 : LevelN true s23_T 7 s23_d_7_41 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 247 [265749771496321458,153217576138920880,16164015126552969275,17678161272479883298,12948132474117041693,16092865959998586883,12683174636184687506,5787729299539656483,12835296330024762112,2184249873785699075,1968832327940174675,1968550302931530213,10583236166209875982,16083764961102616196,1275052075075765138,3108523744437543470,16080983986048762335,1668338551312295137,17489759336612787121,13154031237085498524,7113597100263087602,2387225704090633137,16076447350268342331,726620289426]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_42 : List (List Nat) := [[w8,w71,w0,w3,w14,w24],[w8,w0,w3,w14,w167,w24],[w8,w0,w3,w14,w24,w299],[w29,w25,w8,w0,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_42 : LevelN true s23_T 7 s23_d_7_42 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 242 [13970572251323744625,5486160790893367572,1734187953816789330,7053014346325221150,469182906185613590,12683175862721495749,17542394883558208307,16084009992951395228,1232597825436523538,270130194664853891,12684453223884391344,12758991944755657475,3898764541862010673,12778143920424850143,12849015670770479107,16275893763744045393,1161808719272343446,1608089706066941200,265716433454085713,13353176965440582576,2054131343571819345,16215260967935714015,2441235075778551308,508944734]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_43 : List (List Nat) := [[w29,w8,w0,w3,w14,w24,w173],[w29,w44,w8,w0,w3,w14,w24],[w70,w29,w8,w0,w14,w24],[w29,w8,w0,w3,w14,w24,w117],[w247,w29,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_43 : LevelN true s23_T 7 s23_d_7_43 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 281 [1230643443266560289,1288636621181554965,4468978214128128017,3310727460951273506,1450072223177056536,157064334723323153,2461830679590183647,1301857080811002651,11736261560539348993,17415460599959183251,265777378078837293,833974325622267707,6126649230169750331,11047809689080099248,17532998599137625349,1983082202813667629,7041774398646857203,1950935580228563265,1969510486176338500,124145974412159915,7039607069691981851,1249280960679228689,23945306592390642,17533950791740496720,9455401227050002733,89837379741014]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_44 : List (List Nat) := [[w8,w59,w0,w3,w14,w24],[w8,w0,w3,w14,w237,w24],[w420,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w300]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_44 : LevelN true s23_T 7 s23_d_7_44 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 196 [32334920565841952,6953593011180695664,17988185397701648384,3810231162081990157,11736106850649842482,2407952877215546,3819666045875572232,17293928379041161951,16317424510053698093,2333466393686573762,16150791047570726962,361145323005018163,2563075016718890245,16163542209819464220,136515496312832030,8674344968]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_45 : List (List Nat) := [[w341,w8,w0,w3,w14,w24],[w33,w25,w8,w0,w3,w14,w24],[w70,w25,w8,w0,w3,w14,w24],[w25,w8,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_45 : LevelN true s23_T 7 s23_d_7_45 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 229 [9400751793387004530,153650711842401778,2314852408035778562,22523498648510496,2884574287524540901,13547109292000283419,3314843067610779648,1580775583296716808,801090719635524848,6994618125866935007,72093126850949728,361696152712363013,5764713420930866990,16082354615955247104,16084808569703324066,306919146947034018,2500191537850364419,13984266974473311531,13570753808264998395,770533]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_46 : List (List Nat) := [[w359,w8,w0,w3,w14,w24],[w42,w8,w0,w3,w18,w24],[w8,w43,w3,w14,w18,w24],[w44,w8,w3,w14,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_46 : LevelN true s23_T 7 s23_d_7_46 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 202 [2826250167896468259,12749048271968797691,2465227880362311092,2531936526420663075,2223404031238134574,2223459570229587445,4474194846231855585,3696104317239955730,9079870481630106162,16087336015885574706,2182133658043040434,9295712335567136034,2328431506105861140,9791997549325860928,16304236278004876004,17600597713234304577,4910863302833486637]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_47 : List (List Nat) := [[w8,w0,w101,w3,w14,w24],[w8,w0,w3,w14,w18,w24,w74],[w70,w8,w0,w3,w14,w18,w24],[w8,w0,w3,w14,w24,w421]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_47 : LevelN true s23_T 7 s23_d_7_47 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 265 [3314569266214506272,796133292730184267,3017938565694500031,144150407361863941,3207339061081669664,13092773337552130092,17316356149427462064,14034632278597659437,12683256050902238546,4264332703094287874,16091533000999762689,6212724748409767602,12899752114862622053,12793369684457108146,3829009341742285903,11938849165584051698,14043353958923296597,13043840360580691397,3617013191042924611,3618418216112702002,4766009223622615607,4229688347196666686,167243153680638512]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_48 : List (List Nat) := [[w282,w8,w0,w3,w14,w24],[w42,w8,w179,w0,w3,w14,w24],[w8,w179,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_48 : LevelN true s23_T 7 s23_d_7_48 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 215 [5225619600979613042,6360578354864002120,1102747668169900373,6135382988728648738,4909197664896296004,1217297103512159317,12754476794110062923,1494265847692320534,16480558574549929547,9804869343958146544,8899364337114984928,16075230608585843167,16479035298818297266,16480557681200548626,5437173090403360243,13775136933722142743,3976198445751121086,3169177288748954294,3310545172756959254,12712372141957452300,3310211894117936630,31895628]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_49 : List (List Nat) := [[w8,w0,w113,w3,w14,w24],[w42,w8,w0,w3,w14,w24,w118],[w8,w0,w3,w14,w24,w118],[w422,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_49 : LevelN true s23_T 7 s23_d_7_49 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 261 [17325348247547567873,16005223330743443691,1155190931487645597,1229500359447154945,3310146140583755904,16121967672031436892,1088660406071445186,12788883827033379095,17632497506536755047,1445963081100029469,16175657830044957470,9488130236223774517,1086864019486966355,1115567567453024263,2159888404680079767,125025444694030846,13236384398133252353,5167453418138814487,10378458257289822380,6642238807530666240,6375879343008414464,14041967581230450754,5841187478158381342,8882000193589980177,4934676388379720505,123]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_50 : List (List Nat) := [[w42,w8,w0,w3,w14,w364,w24],[w42,w8,w43,w3,w14,w24],[w42,w8,w0,w3,w14,w24,w173],[w42,w44,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_50 : LevelN true s23_T 7 s23_d_7_50 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 232 [4684026262682545649,4706562305844496305,4014876328525253421,16247715424082870545,231857288251313,5168016369926503240,16077313797505867643,4474345024975147202,17383100662203224340,1365122979601665325,12761000225541318580,76879095307927047,12835580276206805249,12788834344732085028,4046521890538129335,1157726448178934033,13022072884392825872,8900752093916356631,2382835741783567860,1243314627580863506,135768714581937]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_51 : List (List Nat) := [[w42,w44,w8,w3,w14,w24],[w42,w33,w8,w0,w3,w24],[w42,w8,w0,w248,w3,w14,w24],[w70,w42,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_51 : LevelN true s23_T 7 s23_d_7_51 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 249 [14042183153535921275,8868753152931876625,2196469287372697979,1766228781585598384,16696006981922587153,12684300927200658497,16157572959373340679,17861426205491473907,338670795003841581,15194893597388177840,16182541776275562296,7926373686199836468,17296869174593180383,16103465996410436653,8864260571488328658,5166962286376191328,9258128716603654445,16179317433250477179,17090581214034331571,1226600736729411056,3310509883255873355,13869698169890009118,9931245542247970949,3310674180171493376,6872651704701026421,554016286254325507,16068851969441094656,378082]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_52 : List (List Nat) := [[w42,w8,w0,w3,w24,w117],[w8,w0,w170,w3,w14,w24],[w0,w170,w3,w14,w24],[w311,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_52 : LevelN true s23_T 7 s23_d_7_52 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 240 [9596602051462869931,16098036341149510539,15194999644761225410,7048941878698736482,10033227957252610742,5166560187652865931,13311154760675177291,12841076984384280503,5167004122246496842,9852137516020654815,2164580922049040776,4945775900449185274,1157450535123621350,1590963835896540658,18229028079682849446,16070082029343376554,1519140128948618978,5561366282629353488,16089077641220855316,712376899860736226,1662132926305142278,1734190524607303742,16591860210033877345,2088931606033]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_53 : List (List Nat) := [[w106,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w39,w24],[w8,w43,w0,w3,w14,w173],[w33,w8,w43,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_53 : LevelN true s23_T 7 s23_d_7_53 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 233 [1288048668123857008,6953749336983371822,16145537636579389440,1157739997002063682,16347835754224877825,4075565378726551563,14935957549378191281,1445938059679123279,4927326687177478465,3311271918298128192,7525058753126072494,2171898586633999976,9087669071161393889,6624282619920276998,12550951832750067970,451591416850682128,1134970752664527583,17293887637930314127,9800059485921263149,4908365043032145984,4]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_54 : List (List Nat) := [[w155,w8,w0,w3,w14,w24],[w311,w8,w0,w3,w14,w173],[w8,w0,w3,w14,w23,w24,w173],[w33,w8,w0,w3,w14,w24,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_54 : LevelN true s23_T 7 s23_d_7_54 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 198 [2508266564774687202,2999924164600668192,16108856601567460280,3148616653771776881,13527509447502918111,16140388629795814178,3310694243824562418,13481512234018126639,2440984083893913313,3098527283844473182,296675733524050835,9475762929712104452,2441038056904495203,4905019377070517762,7384942359346660864,3612370629886422515,12463696270422121250,4629700482132330995,128901104418422814,17547021167330635787,51319385901]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_55 : List (List Nat) := [[w8,w0,w3,w14,w24,w173,w74],[w8,w0,w3,w14,w173,w74],[w70,w8,w0,w3,w14,w24,w173],[w36,w8,w0,w3,w14,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_55 : LevelN true s23_T 7 s23_d_7_55 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 194 [12682733782879070614,933053269824388610,3311603704334917633,296187845023162591,20035233510326720,11664178303115333648,17678423900270497269,17573063338461356196,14258659400834129709,16069515131100448087,2671358822187009394,5268163110746659106,4274956343288336864,7377002108612900186,5764675648027124169,367244472499024,5362131241724644865,23736798295228901]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_56 : List (List Nat) := [[w8,w0,w307,w3,w14,w24,w173],[w8,w0,w307,w3,w14,w24],[w381,w8,w0,w3,w14,w24,w173],[w8,w0,w3,w14,w24,w173,w117],[w256,w8,w0,w3,w14,w24,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_56 : LevelN true s23_T 7 s23_d_7_56 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 279 [4819420058026907106,1324866815430438393,207728940614112480,2315413162781778443,156764756391485335,5949830322557231280,2314852409136931344,279108875437744160,16110419894183260339,73591272218951266,16081773748686949120,2314948704953449977,18085033273200641,2172814055690014800,12836349997140157152,3311081411858788897,4712565550264521791,295924305825251620,4464554080897099273,4693921260207760992,8011324732850997313,3614213885812415488,16117290680747942450,4463666481192880882,653265099576656]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_57 : List (List Nat) := [[w256,w8,w0,w3,w14,w24],[w8,w309,w0,w3,w14,w24],[w8,w0,w310,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_57 : LevelN true s23_T 7 s23_d_7_57 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 226 [8330003392172520307,14407823590705291907,8872715805152510721,17519886041102338760,4770196318179230237,2540693357344267387,12414092886553375299,8870996681893797683,3321328602800059515,2157983069720678690,1248945506513908394,5899874107634315890,2821604139225929813,2671217389182866770,361707456328348961,362258325108167141,825862956072766238,1225278170371002853,36047557705601040,395756016340336720,485]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_58 : List (List Nat) := [[w8,w0,w3,w14,w289,w24],[w8,w0,w3,w14,w24,w173],[w311,w44,w8,w0,w3,w14],[w311,w33,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_58 : LevelN true s23_T 7 s23_d_7_58 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 230 [8305540033692242769,1157447323437200211,6059664870785421617,23363502449116225,4054458285385909508,2468535688058389842,72376942614158948,12395083068947382561,2307922044505161824,1928248874248331266,7269098840717653550,16149368292644053278,12686659805651411521,3508372212115636561,16080877075471828192,10808643572474428419,13970241008497023849,2449]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_59 : List (List Nat) := [[w311,w70,w8,w0,w3,w14,w24],[w311,w8,w0,w3,w14,w24,w117],[w8,w220,w0,w3,w14,w24],[w8,w0,w40,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_59 : LevelN true s23_T 7 s23_d_7_59 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 209 [5775023201972846849,289643248655458384,1154334456992227110,7124859538470879329,13084755259778163136,2918725669449128017,12370054007211770148,10396874479841142358,2629581453065078368,2315456237600499266,4765285452746555168,2460124425268717160,18303718784693097183,16609361671811133,3315183975523021883,265777265139647490,1990715]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_60 : List (List Nat) := [[w8,w67,w0,w3,w14,w24],[w8,w67,w0,w14,w24],[w8,w0,w3,w14,w76,w24],[w8,w0,w3,w76,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_60 : LevelN true s23_T 7 s23_d_7_60 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 228 [824740639480733554,155496244359334783,17620084986726130143,1161402045949995549,16071976245117077094,2189793954965766931,2313211867968253424,4701177762510028832,16095872094873837323,8159944380858656275,17449655111440743922,3310680376432522390,17947934412999959159,5072848949034131773,4291687858225098226,10889127389600751090,17614778964148876356,6567851234138790685,5207359443091735618,12771632691697436738,3548260374702800372,6855066349741270532,4391778136008552996,4048157611341725172,7213972696632798706,16595505004161135646,5]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_61 : List (List Nat) := [[w44,w8,w0,w3,w14,w23,w24],[w33,w44,w8,w0,w3,w14,w24],[w44,w8,w0,w3,w14,w74],[w423,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_61 : LevelN true s23_T 7 s23_d_7_61 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 245 [16070037558152674804,7531227025592583187,16068845935505170528,4521478234181280,289923642547240964,4833452304411768420,19160231941681766,17610838238018409462,4628297761219211325,5481970656823467787,3106910553074829444,306315681047249924,2189945971622756416,281018945411276896,5412750943185731590,5031619383124042,12840217744638946817,8319195281303998496,2584844133949258947,12696404242502381747,12915413113191996931,12694241830953298738,4252436241607537586,52113840]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_62 : List (List Nat) := [[w8,w94,w0,w3,w14,w24],[w20,w8,w0,w3,w14,w24],[w70,w8,w0,w14,w23,w24],[w126,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_62 : LevelN true s23_T 7 s23_d_7_62 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 241 [8165657180783898993,2162028529212055921,16127141755330960940,108512868997921584,2584803506197283201,5625773156180824342,504933949420468192,576751058773541376,152561636501619200,10513035414728991310,2584793923295126495,266903718471418009,6655265293851402014,4637586772596884404,12972900455027981808,12698750425281836483,16112511535254730643,13996608232576908785,12950109540496507538,17429076091108112451,4251462971783364109,16112123606594864580,12972904624408251440,265716433457710003,24767743040]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_63 : List (List Nat) := [[w8,w31,w0,w3,w14,w24],[w269,w33,w8,w0,w3,w14,w24],[w111,w33,w8,w0,w3,w14,w24],[w8,w0,w424,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_63 : LevelN true s23_T 7 s23_d_7_63 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 249 [18175649445267487939,1959940066448093995,3610500602522710451,8323135033670046130,16082831140485051139,16076499567950019875,3682585224978546402,6558146175398264347,4464254648415531779,1959544338924127202,3682591766031839667,122453826294985499,1135752571448918051,4463084010610932766,3617480391699717891,1959066048628109358,3508832081514869171,153810829551214636,153124586382204448,9371991383442727344,2749486827204249600,5787213598094140706,30]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_64 : List (List Nat) := [[w420,w33,w8,w0,w3,w14,w24],[w8,w182,w0,w3,w14,w24],[w425,w33,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w85],[w222,w33,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_64 : LevelN true s23_T 7 s23_d_7_64 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 268 [777093183844608,3612733401677905396,2176700639784743344,1665138939711718144,16263026286691365855,17441877246673554929,1734185027284181727,5998215336209496856,351592005788328209,3737736018622930782,6558159449289187767,4936857735879832580,4734466507318448867,6980366406059832932,1980169180651851257,13194220434553947166,4747279114662801633,17500869717481426588,1955038443083789461,13385177796532511153,4901187472041198001,13387020933342708892,6557772552166818227,4162349967089091587,12804652057264069422,12978024139262637105,1781937]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_65 : List (List Nat) := [[w222,w8,w0,w3,w14,w24],[w33,w8,w0,w248,w3,w14,w24],[w33,w8,w0,w14,w24,w74],[w70,w33,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_65 : LevelN true s23_T 7 s23_d_7_65 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 275 [1401711246331212659,3737763682767221339,6570874150187021772,811655374213689779,11325976050154543899,3335226978776422724,9549430033876038074,4734972312844524611,16087934556944352283,12970438271567939249,613694836855571907,16263694813805346880,1989575284150611969,1004567557534137188,11261751909991334036,11241049542096961988,4464204069360894976,5315640907620540450,4277358870818457659,16084120670346566713,4614804499426488387,9807496607991642171,266844121773226496,12948049459522968416,4268017284789694643,4878436589812056075,1895070675888]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_66 : List (List Nat) := [[w70,w33,w8,w0,w14,w24],[w33,w8,w0,w3,w24,w117],[w8,w0,w3,w274,w14,w24],[w8,w0,w3,w346,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_66 : LevelN true s23_T 7 s23_d_7_66 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 294 [4463267652294810379,807338337189694244,816345536553829343,1948680998065243588,4463542983032233739,12973492956027566947,14170279080593833825,2025570642079456757,13962367014301228100,3329387481389810753,9742375726823789279,3910843301449393288,3869448544631108656,12817020529375245083,16076473374435308602,1964698843284590242,235390337858614239,1098493366872064067,5201081315103106671,3311626019383911829,5163036651015791821,2160184237353025017,6946634628203850268,8224261351330160670,397124916413080610,7351669270266667520,16069987108587449842,17447653043532598835,6917817527951459389,30]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_67 : List (List Nat) := [[w426,w8,w0,w3,w14,w24],[w70,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w372,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_67 : LevelN true s23_T 7 s23_d_7_67 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 178 [76846935441494385,12759085947125059969,1289800099095911955,11666018885654417454,2676563671535503047,6671450320661789456,14139895708552126596,4251512594749088933,4268009152183534848,5989334170074329180,16088879049222075827,5887624313016107457,4702392724952576484,9359750227657236068,470210802799363524]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_68 : List (List Nat) := [[w315,w8,w0,w3,w14,w24],[w8,w138,w0,w3,w14,w24],[w427,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_68 : LevelN true s23_T 7 s23_d_7_68 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 186 [521027923095523808,13349759515020966686,13463730610851552754,16157508786859779778,1994430263063192497,3111436133657075626,4252436243304612272,1664673404495201200,1663829665168180191,12804261579544649502,15208075411827307957,1295655775083970069,1545543118948000129,16086329772153574942,367988218951245042,1288094768458498055,1161929118328029312,3315350839434805760,31821314]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_69 : List (List Nat) := [[w8,w0,w3,w14,w24,w74,w117],[w245,w8,w0,w3,w14,w24],[w70,w8,w98,w0,w3,w14,w24],[w8,w98,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_69 : LevelN true s23_T 7 s23_d_7_69 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 289 [17629703871686357865,13068154791800829997,17527433722742198353,288705658413783910,4890657717611947110,1946690303135802989,13969939215933769156,593085519004501813,14095313024512965406,12683174721326352453,3586163016147530563,266840203141004804,4464263752840119216,12390169401197446356,4463826710929832618,6043554988568849140,14335203466118177521,5807792406085546166,6043703285236368901,11736284069308859970,17072198699851070963,9155240501077000890,10084327211304924874,18060198436491096762,3108241493879033901,3416677900419338930,16083829787132373890,11796827566915105875,12839529355999194615,15005416414868549106,17054780236650783482,2853186836605548]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_70 : List (List Nat) := [[w276,w70,w8,w0,w3,w14,w24],[w399,w70,w8,w0,w3,w14,w24],[w70,w8,w0,w209,w3,w14,w24],[w8,w0,w209,w3,w14,w24],[w341,w70,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_70 : LevelN true s23_T 7 s23_d_7_70 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 284 [813649622494648234,12226132492624566601,836163559994079596,763818330673483961,37504304375857189,16109446283178936010,10615230192548812386,10428371982735457776,3110615153355448331,5836667477513072786,2284800531318637045,14212785768278327296,3311647350533961045,14147560172199171358,22047269003851093,23437050577286715,2460973272850899461,144282511177540096,5774180069604860418,9809510767815713314,585577765101498850,4890627855139676161,17658616221984097537,4612776275837523517,2472521460623623435,52085606651780873,5498912462080]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_71 : List (List Nat) := [[w70,w8,w99,w0,w3,w14,w24],[w8,w99,w0,w3,w14,w24],[w70,w8,w0,w3,w14,w218,w24],[w8,w0,w3,w14,w218,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_71 : LevelN true s23_T 7 s23_d_7_71 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 253 [5113366648266290287,371052122723123717,3908543935447522109,4251404843026013962,27086486203784960,40685426063475423,7196496087053779935,16145714661426075413,17438746258292716497,18093229168433960262,3320860551505084689,1233971863288262928,12705744393497957856,10684140005323901744,1982785341298546116,3310340041378495003,7296921141402161226,10672153705360634032,12923993096395097630,11249415120615639857,12732856766081921907,1378964277045539249,16083300141869318667,1965898513305520691,4464276916305409035,9528221546364388470]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_72 : List (List Nat) := [[w222,w70,w8,w0,w3,w14,w24],[w70,w8,w0,w3,w14,w24,w117],[w8,w428,w0,w3,w14,w24],[w8,w0,w429,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_72 : LevelN true s23_T 7 s23_d_7_72 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 222 [4635623041074702404,10471958959604414788,17551728808008343443,13333780926086890301,3754624679143157232,10981565164495918047,9819566309606047220,17629701946845990976,4901329141917931565,4919727078942569620,2162887137605402768,7253684581083840997,2163763086503514174,7515009976413734715,433477159368484710,2188814305929659318,2611532539212202496,5620780411266393666,432633636408263176,124510]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_73 : List (List Nat) := [[w8,w430,w0,w3,w14,w24],[w8,w0,w3,w14,w317,w24],[w8,w0,w3,w317,w24],[w8,w0,w3,w14,w24,w117,w236]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_73 : LevelN true s23_T 7 s23_d_7_73 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 203 [2162028339486871921,76846934054446516,7053026112599839105,2188861433459048726,2158425141614936912,8420638339035866316,1172062164840736324,16672308743901220,37066771345193787,7534066843010707515,16087895823787296360,6935634548686629219,7184279598097513312,4845384115074834016,4126199082940478515,3790680980764639667,7]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_74 : List (List Nat) := [[w214,w8,w0,w3,w14,w24],[w8,w129,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w117,w421],[w422,w8,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_74 : LevelN true s23_T 7 s23_d_7_74 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 186 [307392957463665988,8386938858238768132,12910468503123035252,16081202178620140338,7946394695230469538,8198308280028492145,16437576862927020401,1231198005417229845,3320347089893331224,2176420793794171156,4126199081078023220,3766241007579840947,10600123605533803023,12340764734134695235,302273550213675947,74828988527619]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_75 : List (List Nat) := [[w431,w8,w0,w3,w14,w24],[w8,w0,w104,w3,w14,w24],[w8,w0,w3,w14,w24,w117,w432],[w222,w8,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_75 : LevelN true s23_T 7 s23_d_7_75 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 174 [4630899178619544692,5063845092723515200,6793647140662174852,4674458229289140706,8410174615098166769,5700162142014422516,2600517378704978355,17430068668876407828,5063814295517945389,4845560957151492936,5995896404037906915,4464032877888422964,5972718910778393812,11259973501818521011,4847055462957531203,9323332]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_76 : List (List Nat) := [[w8,w347,w0,w3,w14,w24],[w8,w0,w433,w3,w14,w24],[w8,w434,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_76 : LevelN true s23_T 7 s23_d_7_76 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 173 [15225045512459990630,3576476378430065201,11753611375482515626,6882308949181630068,3693486345735873247,4891597637559672420,5386905770653541410,4764843793669104614,9662022778507502120,1663261020208679620,16221513555038560318,9331758944642732291,16169577787525501281,15973]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_77 : List (List Nat) := [[w8,w0,w253,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_77 : LevelN true s23_T 7 s23_d_7_77 := levelStep_fast (nl := 777) (nx := s23_x_6) (decHints s23_P 66 [17326437909206529370,13410494624095147837,16079276400855112768,1968515998799958643,9533667808904782559,13116318867801201675,11413348628242843747]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_d_7 : List (List Nat) := ((((((s23_d_7_0 ++ s23_d_7_1) ++ (s23_d_7_2 ++ s23_d_7_3)) ++ ((s23_d_7_4 ++ s23_d_7_5) ++ (s23_d_7_6 ++ (s23_d_7_7 ++ s23_d_7_8)))) ++ (((s23_d_7_9 ++ s23_d_7_10) ++ (s23_d_7_11 ++ (s23_d_7_12 ++ s23_d_7_13))) ++ ((s23_d_7_14 ++ s23_d_7_15) ++ (s23_d_7_16 ++ (s23_d_7_17 ++ s23_d_7_18))))) ++ ((((s23_d_7_19 ++ s23_d_7_20) ++ (s23_d_7_21 ++ (s23_d_7_22 ++ s23_d_7_23))) ++ ((s23_d_7_24 ++ s23_d_7_25) ++ (s23_d_7_26 ++ (s23_d_7_27 ++ s23_d_7_28)))) ++ (((s23_d_7_29 ++ s23_d_7_30) ++ (s23_d_7_31 ++ (s23_d_7_32 ++ s23_d_7_33))) ++ ((s23_d_7_34 ++ s23_d_7_35) ++ (s23_d_7_36 ++ (s23_d_7_37 ++ s23_d_7_38)))))) ++ (((((s23_d_7_39 ++ s23_d_7_40) ++ (s23_d_7_41 ++ s23_d_7_42)) ++ ((s23_d_7_43 ++ s23_d_7_44) ++ (s23_d_7_45 ++ (s23_d_7_46 ++ s23_d_7_47)))) ++ (((s23_d_7_48 ++ s23_d_7_49) ++ (s23_d_7_50 ++ (s23_d_7_51 ++ s23_d_7_52))) ++ ((s23_d_7_53 ++ s23_d_7_54) ++ (s23_d_7_55 ++ (s23_d_7_56 ++ s23_d_7_57))))) ++ ((((s23_d_7_58 ++ s23_d_7_59) ++ (s23_d_7_60 ++ (s23_d_7_61 ++ s23_d_7_62))) ++ ((s23_d_7_63 ++ s23_d_7_64) ++ (s23_d_7_65 ++ (s23_d_7_66 ++ s23_d_7_67)))) ++ (((s23_d_7_68 ++ s23_d_7_69) ++ (s23_d_7_70 ++ (s23_d_7_71 ++ s23_d_7_72))) ++ ((s23_d_7_73 ++ s23_d_7_74) ++ (s23_d_7_75 ++ (s23_d_7_76 ++ s23_d_7_77)))))))
set_option maxRecDepth 16384 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_7_0 s23_l_7_1) (LevelN_append s23_l_7_2 s23_l_7_3)) (LevelN_append (LevelN_append s23_l_7_4 s23_l_7_5) (LevelN_append s23_l_7_6 (LevelN_append s23_l_7_7 s23_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s23_l_7_9 s23_l_7_10) (LevelN_append s23_l_7_11 (LevelN_append s23_l_7_12 s23_l_7_13))) (LevelN_append (LevelN_append s23_l_7_14 s23_l_7_15) (LevelN_append s23_l_7_16 (LevelN_append s23_l_7_17 s23_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_7_19 s23_l_7_20) (LevelN_append s23_l_7_21 (LevelN_append s23_l_7_22 s23_l_7_23))) (LevelN_append (LevelN_append s23_l_7_24 s23_l_7_25) (LevelN_append s23_l_7_26 (LevelN_append s23_l_7_27 s23_l_7_28)))) (LevelN_append (LevelN_append (LevelN_append s23_l_7_29 s23_l_7_30) (LevelN_append s23_l_7_31 (LevelN_append s23_l_7_32 s23_l_7_33))) (LevelN_append (LevelN_append s23_l_7_34 s23_l_7_35) (LevelN_append s23_l_7_36 (LevelN_append s23_l_7_37 s23_l_7_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_7_39 s23_l_7_40) (LevelN_append s23_l_7_41 s23_l_7_42)) (LevelN_append (LevelN_append s23_l_7_43 s23_l_7_44) (LevelN_append s23_l_7_45 (LevelN_append s23_l_7_46 s23_l_7_47)))) (LevelN_append (LevelN_append (LevelN_append s23_l_7_48 s23_l_7_49) (LevelN_append s23_l_7_50 (LevelN_append s23_l_7_51 s23_l_7_52))) (LevelN_append (LevelN_append s23_l_7_53 s23_l_7_54) (LevelN_append s23_l_7_55 (LevelN_append s23_l_7_56 s23_l_7_57))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s23_l_7_58 s23_l_7_59) (LevelN_append s23_l_7_60 (LevelN_append s23_l_7_61 s23_l_7_62))) (LevelN_append (LevelN_append s23_l_7_63 s23_l_7_64) (LevelN_append s23_l_7_65 (LevelN_append s23_l_7_66 s23_l_7_67)))) (LevelN_append (LevelN_append (LevelN_append s23_l_7_68 s23_l_7_69) (LevelN_append s23_l_7_70 (LevelN_append s23_l_7_71 s23_l_7_72))) (LevelN_append (LevelN_append s23_l_7_73 s23_l_7_74) (LevelN_append s23_l_7_75 (LevelN_append s23_l_7_76 s23_l_7_77)))))))
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 314 = s23_d_7.length := by decide +kernel
def s23_d_8_0 : List (List Nat) := [[w8,w0,w9,w3,w14,w24],[w5,w8,w0,w3,w14,w24],[w8,w0,w3,w6,w14,w24],[w10,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_0 : LevelN true s23_T 8 s23_d_8_0 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 257 [3348663224075932647,2447657914763998767,1099426326268510450,17514258295493672153,2243844981194563392,2256582493981636278,6832635213947859454,6247406935515473695,8460859583572997183,266058763353581405,10211365815075739695,15525986752486699617,2419259904346934901,2387909585149041743,1031057472874582239,8643812548322987055,16167486944064235405,12181656703362663922,8241310855366448624,4252436240679320439,12710204907387042568,1987197614663398323,8717033089437234015,7642034757232883855,11592169752410683791,7827501948052945145,16115002686210702479,13069321271259914672,14765323369157358515,14750406643118635359,4556509173708283707,175702078702524]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_1 : List (List Nat) := [[w8,w0,w3,w14,w73,w24],[w8,w0,w3,w14,w24,w109],[w165,w8,w0,w3,w14,w24],[w8,w71,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_1 : LevelN true s23_T 8 s23_d_8_1 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 254 [17503107429191528311,4178037713053736729,15402556243352072680,8939075395738406397,16747192395641779359,13898068927670961649,17562266546251625406,9106232206134545677,16425983398896593015,17184565707283079067,16113050404108855158,15928663018382686928,13401146098984023581,16116992381953170591,16096391321336533984,17933579622361724640,7186236473706520077,18221809877781307615,8511378750555299299,7351834363669902950,17763902332849578934,7198751094791890454,17673601641863640951,16095598935378513677,16104606147375679216,8415803696932059376,2447655347251048671,17493492782481928524,14470311120995093517,1945342849179519732,9422497024070122369,134844234611154785,17654637226588380658,12770848378971381789,134847138195521283,463594436354617113,14442810965141157743,38642]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_2 : List (List Nat) := [[w8,w0,w3,w11,w14,w24],[w29,w8,w0,w3,w14,w24],[w25,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w18,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_2 : LevelN true s23_T 8 s23_d_8_2 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 291 [4253433497667699232,1955300156909763440,12698790785967787506,2314885646695545603,4252436240632360992,1287763665159959472,12626750878217431795,17561528480463928071,10012541507068850461,12948331561548493744,12948307553681650051,4251463039942979939,1007697028500381467,4252437357543559085,17373514833582956016,12698747629750383046,2013423432302523315,2243111331188187615,2931830095552907014,443616310604193544,158173569557146543,13556854290466744623,16069882457143548402,847241887546063633,9375919445891157615,6857943341132293564,2823143929011461921,18099884622088839647,12834684093196082818,15140538661869384274,2440761605993997234,2761243360760290046,6739640406143]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_3 : List (List Nat) := [[w42,w8,w0,w3,w14,w24],[w8,w43,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w173],[w311,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_3 : LevelN true s23_T 8 s23_d_8_3 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 298 [13118725344484587339,266058738926389364,17668148423059017647,5433647788077441821,5405641780349425935,15928656529450765967,5730971332388118347,1887535541800503427,17938666247778332863,9800991642204237892,7449938264294647576,46037741576984087,5719886419344705887,7499266352104539669,72451667589939679,17746770640932822865,6944616528564590151,17484647523462291040,2820993691230585433,2954888589062861549,9179078339555241071,13826326571023398244,16095934784115534532,4260776740774608705,14375318153118819570,4980409581397650538,17686028216421405151,5698849536591619357,6347632218083506944,7779492647284970943,1120004256931190097,17723389638718787058,17681503020384348495,13050851319554504292,441627363836162144]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_4 : List (List Nat) := [[w44,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w23,w24],[w33,w8,w0,w3,w14,w24],[w8,w0,w248,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_4 : LevelN true s23_T 8 s23_d_8_4 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 272 [7403748971135104630,3415482716708092702,17465486461348748787,1090546658819061277,12966467999422607907,11165051236829522420,7260679944098476610,7370281235427868462,4252857658250259647,13187578144823458560,1005762704955137011,12719887114695729247,13542571404858243843,17560573140277637608,4253151900342976763,10948734463063936827,8031315732018848223,1993671660554547635,13125492590975550159,1992830130048146929,12952296796758212550,18196948636333182451,12949167720108117663,13779881207194511091,9816589932623633908,9736214493320912376,12144023433264067039,11990663374853525333,7251025057597569851,17756974110202781518,4495794148241783654,13287430285473375695,6981624447547162851,8157608806]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_5 : List (List Nat) := [[w8,w0,w3,w14,w24,w74],[w70,w8,w0,w3,w14,w24],[w36,w8,w0,w3,w14,w24],[w8,w0,w3,w14,w24,w117]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_5 : LevelN true s23_T 8 s23_d_8_5 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 289 [17997422065798169584,12496941368841411853,584891493994492854,1018340182845322992,17351232497151701148,4262689964925628524,4279461642513920944,4043658774702174267,2158270972426434204,9358329133640137544,14409104984288232693,5744374279177433167,2159577616334444530,9640658264618295272,7837097628611120699,6659933200644520763,13632214611502435830,9212946259023164339,17561160626334557634,7366647770472636411,4283035167366716987,2157289123755002831,9240043986679476281,16406729020043901755,16612866454173824,373237907729019963,4252443000696600068,1221291397764854704,17960092493077868591,1134359506869632784,8146980903380284513,1287931604404608500,7495148604676513279,2159917884449224575,16090850990759116713,4043659086424607889,17563704128208923343,9827954153203169565,34950]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8_6 : List (List Nat) := [[w247,w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8_6 : LevelN true s23_T 8 s23_d_8_6 := levelStep_fast (nl := 314) (nx := s23_x_7) (decHints s23_P 59 [2159025730090759798,7185042586593551898,5716653321582278203,17430652945567014831,9360202432151156118,150111397209630]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_d_8 : List (List Nat) := ((s23_d_8_0 ++ (s23_d_8_1 ++ s23_d_8_2)) ++ ((s23_d_8_3 ++ s23_d_8_4) ++ (s23_d_8_5 ++ s23_d_8_6)))
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := (LevelN_append (LevelN_append s23_l_8_0 (LevelN_append s23_l_8_1 s23_l_8_2)) (LevelN_append (LevelN_append s23_l_8_3 s23_l_8_4) (LevelN_append s23_l_8_5 s23_l_8_6)))
def s23_x_8 := toC16 s23_d_8
theorem s23_n_8 : 25 = s23_d_8.length := rfl
def s23_d_9 : List (List Nat) := [[w8,w0,w3,w14,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_9 : LevelN true s23_T 9 s23_d_9 := levelStep_fast (nl := 25) (nx := s23_x_8) (decHints s23_P 40 [9042057496936412631,4752176670568478599,4681545620262803727,10219300349749097759,10293103388432397583,1823]) s23_cfg s23_l_8 s23_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 10 := lowSearch s23_B s23_l_9 (by decide +kernel)

def stop_T : Nat := 14757174115280683168
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,5,13),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[3,2,4,0,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,4,1,2,5],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,10,[2,5,4,1,0],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,8,[3,2,4,0,5],false),(12297829382473034410,8,[3,4,1,2,5],false),(71777214294589695,10,[2,5,4,1,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[5,7,16,18,21,22,23,26,31,33,35,41,51,59],[1,2,4,13,15,19,20,27,29,34,43,45,48,49,53])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,65536,262144,2097152,4194304,8388608,67108864,2147483648,8589934592,34359738368,2199023255552,2251799813685248,576460752303423488]
def stop_QM : List Nat := [2,4,16,8192,32768,524288,1048576,134217728,536870912,17179869184,8796093022208,35184372088832,281474976710656,562949953421312,9007199254740992]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 3 3 32767 14 15 32768 (ofL [35185445863425,35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1]]
def stop_d_10 : List (List Nat) := [[w8,w0,w3,w14,w24,w435]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 39 [2314852408030662689,72340172840116256,34326249729]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14757174115280683168
def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [17, 10]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 16) (p1 := 17) (p2 := 21) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127769__k13

theorem PEqualNP.Outside.V_meta_127769__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757174115280683168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757174115280683168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127769__k13.upper, PEqualNP.Outside.V_meta_127769__k13.lower⟩

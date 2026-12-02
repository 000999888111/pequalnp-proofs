import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128994__k12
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
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 5787213827046133840
def w4 : Nat := 18374966859414961920
def w5 : Nat := 3674993371882992384
def w6 : Nat := 12249977906276641280
def w7 : Nat := 287948901242044416
def w8 : Nat := 6269106340270987008
def w9 : Nat := 12322036599842974464
def w10 : Nat := 18446739679958006784
def w11 : Nat := 12393809420386019328
def w12 : Nat := 18158790778715962368
def w13 : Nat := 18446462603027742720
def w14 : Nat := 12153149036796881064
def w15 : Nat := 6076574518398440532
def w16 : Nat := 12105860519143974912
def w17 : Nat := 6052930259571987456
def w18 : Nat := 6124988953138320640
def w19 : Nat := 18229723555195321596
def w20 : Nat := 6123863036051346684
def w21 : Nat := 12176793295623334140
def w22 : Nat := 6076759957906455804
def w23 : Nat := 18229630835441313960
def w24 : Nat := 18229445395933298688
def w25 : Nat := 278159262022908
def w26 : Nat := 12297641735351828480
def w27 : Nat := 18446650250148948650
def w28 : Nat := 187647121205930
def w29 : Nat := 6148820867675914240
def w30 : Nat := 216176080698999552
def w31 : Nat := 18374686483949813760
def w32 : Nat := 280375465148160
def w33 : Nat := 18216212550151634124
def w34 : Nat := 868082074056920076
def w35 : Nat := 14699973487531969536
def w36 : Nat := 1080880403494997760
def w37 : Nat := 6196671613727866880
def w38 : Nat := 13889313184910721216
def w39 : Nat := 3472328296227680304
def w40 : Nat := 71776119077928960
def w41 : Nat := 12249978636421081770
def w42 : Nat := 723401728380766730
def w43 : Nat := 18432388630850633676
def w44 : Nat := 17216961135462248174
def w45 : Nat := 1012762419733073422
def w46 : Nat := 18085043209519168250
def w47 : Nat := 18422818335611355050
def w48 : Nat := 18446742978492890880
def w49 : Nat := 4919131752989213764
def w50 : Nat := 14757244849212900352
def w51 : Nat := 18442521884633399280
def w52 : Nat := 3689292520605548544
def w53 : Nat := 18446686903399861248
def w54 : Nat := 14757394382794312704
def w55 : Nat := 7378697629483820646
def w56 : Nat := 9838263505978427528
def w57 : Nat := 66992066674950382
def w58 : Nat := 1085097073538173450
def w59 : Nat := 14757170082422194176
def w60 : Nat := 17149969068787297792
def w61 : Nat := 14757432788391882478
def w62 : Nat := 12659513689564487840
def w63 : Nat := 14738254668489084040
def w64 : Nat := 281105609588650
def w65 : Nat := 9857404096456984780
def w66 : Nat := 3689311212303225088
def w67 : Nat := 18446556061516125440
def w68 : Nat := 6149008514797120170
def w69 : Nat := 18442521541036015520
def w70 : Nat := 868084281670110734
def w71 : Nat := 14700010870927322624
def w72 : Nat := 57421917464559854
def w73 : Nat := 14757245141270676548
def w74 : Nat := 4340410370284600380
def w75 : Nat := 9982943851654580874
def w76 : Nat := 3746713415867891712
def w77 : Nat := 3732415143318664140
def w78 : Nat := 3689348595698578176
def w79 : Nat := 18446463479201071308
def w80 : Nat := 57421771435671756
def w81 : Nat := 9847833801217706154
def w82 : Nat := 13522827173100698538
def w83 : Nat := 3689517697150995660
def w84 : Nat := 18446687779573189836
def w85 : Nat := 13527593556008217258
def w86 : Nat := 17578658688232845552
def w87 : Nat := 18389322083230547712
def w88 : Nat := 9838301035402668714
def w89 : Nat := 14700029562624999168
def w90 : Nat := 3743336746938728688
def w91 : Nat := 14703351238792891404
def w92 : Nat := 18446463633819894000
def w93 : Nat := 14757170958595522764
def w94 : Nat := 1085350949055099120
def w95 : Nat := 72056494543077120
def w96 : Nat := 13527612247705893802
def w97 : Nat := 9838263652007315626
def w98 : Nat := 18446612720724707464
def w99 : Nat := 8608349214746279936
def w100 : Nat := 16204198715729174752
def w101 : Nat := 17216698429492559872
def w102 : Nat := 262705969688302
def w103 : Nat := 18446500132451983906
def w104 : Nat := 15986934255957377024
def w105 : Nat := 2459565876494606882
def w106 : Nat := 18446537661876225092
def w107 : Nat := 13527405908887011328
def w108 : Nat := 17072280789786094828
def w109 : Nat := 5497853135693827148
def w110 : Nat := 18420003542893920160
def w111 : Nat := 6845575888801652480
def w112 : Nat := 18446639212082995360
def w113 : Nat := 6872211557990727680
def w114 : Nat := 11574427654092267680
def w115 : Nat := 1085086035472220160
def w116 : Nat := 15914838024376868060
def w117 : Nat := 10127624197330734220
def w118 : Nat := 18446550907555369040
def w119 : Nat := 12659337080509235200
def w120 : Nat := 18446727516610621680
def w121 : Nat := 17207390840222969548
def w122 : Nat := 4957412933946328268
def w123 : Nat := 18082228416801733360
def w124 : Nat := 5832250510525092080
def w125 : Nat := 18446649520004508160
def w126 : Nat := 3684563667122271010
def w127 : Nat := 18422537230001766400
def w128 : Nat := 15982393049595305420
def w129 : Nat := 17721934948970067440
def w130 : Nat := 11596945995831746800
def w131 : Nat := 12321567108377804800
def w132 : Nat := 17216923606038006988
def w133 : Nat := 4919281870686178508
def w134 : Nat := 18085032171453214960
def w135 : Nat := 5787390436101386480
def w136 : Nat := 18422817605466914560
def w137 : Nat := 6125175870115086080
def w138 : Nat := 14757320200119158920
def w139 : Nat := 3689330050029789730
def w140 : Nat := 17361553176610775200
def w141 : Nat := 15987159432502824140
def w142 : Nat := 9838338564826909900
def w143 : Nat := 18446674533894045888
def w144 : Nat := 4557361348983324672
def w145 : Nat := 18446475848706886668
def w146 : Nat := 17578393774649966592
def w147 : Nat := 264913582878960
def w148 : Nat := 13455272147882261178
def w149 : Nat := 18388477864458649392
def w150 : Nat := 14916149568230969088
def w151 : Nat := 18446515585744318512
def w152 : Nat := 14974187289516638208
def w153 : Nat := 18226345803934399728
def w154 : Nat := 3526372316402430192
def w155 : Nat := 18432107379212156928
def w156 : Nat := 281251638476748
def w157 : Nat := 18389041707765399552
def w158 : Nat := 17577817561837401072
def w159 : Nat := 13902824189954408688
def w160 : Nat := 18446518678120772352
def w161 : Nat := 14771525306237779968
def w162 : Nat := 225176545447116
def w163 : Nat := 67555025218437360
def w164 : Nat := 13889366167627297008
def w165 : Nat := 14770906264011328764
def w166 : Nat := 18378908608601456640
def w167 : Nat := 18229670572478745804
def w168 : Nat := 868294004923223244
def w169 : Nat := 18442520853841248000
def w170 : Nat := 1081144286285725440
def w171 : Nat := 17361376567555522560
def w172 : Nat := 14757382013288497344
def w173 : Nat := 3689345503322124336
def w174 : Nat := 14757448241684217084
def w175 : Nat := 14757183328101338124
def w176 : Nat := 14974412466062085324
def w177 : Nat := 13889326430589865164
def w178 : Nat := 18432332555757604044
def w179 : Nat := 57646071807790284
def w180 : Nat := 18442505391958978800
def w181 : Nat := 67818908009165040
def w182 : Nat := 14757451334060670924
def w183 : Nat := 17361657973812822000
def w184 : Nat := 17361377598347673840
def w185 : Nat := 14771750482783227084
def w186 : Nat := 14699974363705298124
def w187 : Nat := 47851476196393130
def w188 : Nat := 17294086455919964160
def w189 : Nat := 18085043205308416000
def w190 : Nat := 1157442769182060784
def w191 : Nat := 1229764147764330240
def w192 : Nat := 1013009672410427118
def w193 : Nat := 18446744069414584320
def w194 : Nat := 18441957903887695616
def w195 : Nat := 17216961131453612032
def w196 : Nat := 16927600440168677376
def w197 : Nat := 18445336677334449920
def w198 : Nat := 289360695293570798
def w199 : Nat := 360293472041762800
def w200 : Nat := 18445336673307856640
def w201 : Nat := 17216945682169913568
def w202 : Nat := 18446738550634250240
def w203 : Nat := 264917625139440
def w204 : Nat := 17361376567555584240
def w205 : Nat := 360293472026033920
def w206 : Nat := 18085043209350738160
def w207 : Nat := 289618986036817646
def w208 : Nat := 17216956720235806720
def w209 : Nat := 1013009672410369550
def w210 : Nat := 1083695196212432650
def w211 : Nat := 18370463191067066096
def w212 : Nat := 18446738554423931120
def w213 : Nat := 6148914689804861440
def w214 : Nat := 17433715567867527152
def w215 : Nat := 1225259474395135744
def w216 : Nat := 18446481363444957184
def w217 : Nat := 17361394228461047824
def w218 : Nat := 1229764104815706096
def w219 : Nat := 18374141194901844208
def w220 : Nat := 12658122847609163520
def w221 : Nat := 17365863666171248640
def w222 : Nat := 17364456273855181040
def w223 : Nat := 12658122851635756800
def w224 : Nat := 17361641477096079360
def w225 : Nat := 262688789819114
def w226 : Nat := 18373277983784500986
def w227 : Nat := 17215835218375274218
def w228 : Nat := 18373277979506638848
def w229 : Nat := 1011636502646099466
def w230 : Nat := 17215572529585455104
def w231 : Nat := 17215835214366900224
def w232 : Nat := 1230908855047684096
def w233 : Nat := 18373277983548961008
def w234 : Nat := 1229501462983278576
def w235 : Nat := 281406257299440
def w236 : Nat := 3688504376926679856
def w237 : Nat := 17361658034195005440
def w238 : Nat := 17361656930388410368
def w239 : Nat := 18374403900635672816
def w240 : Nat := 18438018216285503456
def w241 : Nat := 1157701056152533754
def w242 : Nat := 275951648832250
def w243 : Nat := 4210752250
def w244 : Nat := 361700864106168320
def w245 : Nat := 289618982095613678
def w246 : Nat := 18084767257870336000
def w247 : Nat := 18446738550381608960
def w248 : Nat := 18446468117765816320
def w249 : Nat := 18446462598732840960
def w250 : Nat := 281470681743360
def w251 : Nat := 18084767253659648000
def w252 : Nat := 18446738554676510720
def w253 : Nat := 275951648768000
def w254 : Nat := 361695349368094720
def w255 : Nat := 18446727516357980400
def w256 : Nat := 275955859520250
def w257 : Nat := 17361658038237327600
def w258 : Nat := 2236634293273763594
def w259 : Nat := 1225260204539576234
def w260 : Nat := 18422818331321958400
def w261 : Nat := 17363048873454469120
def w262 : Nat := 1083959766197927850
def w263 : Nat := 17339139675023015850
def w264 : Nat := 1083695200249511850
def w265 : Nat := 17361658016762494970
def w266 : Nat := 18446462963805061120
def w267 : Nat := 281109898919850
def w268 : Nat := 18446650245854003200
def w269 : Nat := 17361646996129054720
def w270 : Nat := 17361647000171376880
def w271 : Nat := 18446479155831767040
def w272 : Nat := 2242545357458243584
def w273 : Nat := 18374388447579140336
def w274 : Nat := 17288772516221685504
def w275 : Nat := 17216886076613765802
def w276 : Nat := 1084821053169864448
def w277 : Nat := 1230045643930599424
def w278 : Nat := 17361656934430736126
def w279 : Nat := 18062524863574179840
def w280 : Nat := 18084954904991541930
def w281 : Nat := 1081145317077876720
def w282 : Nat := 12297917687000660730
def w283 : Nat := 12659524727630441130
def w284 : Nat := 18085043208171727530
def w285 : Nat := 18446650248717314730
def w286 : Nat := 12658122847357501440
def w287 : Nat := 12658122850304700330
def w288 : Nat := 18446479095702163200
def w289 : Nat := 18446744069666246400
def w290 : Nat := 193144679346090
def w291 : Nat := 1009069022735560430
def w292 : Nat := 12297829379609722880
def w293 : Nat := 11577242444114165760
def w294 : Nat := 17216956720235866858
def w295 : Nat := 18441958865960370144
def w296 : Nat := 1225013183790456576
def w297 : Nat := 5787219344731668480
def w298 : Nat := 18442521884617670400
def w299 : Nat := 1080880407521591040
def w300 : Nat := 17213005032495046880
def w301 : Nat := 1083695196128545290
def w302 : Nat := 13527600178847789232
def w303 : Nat := 360568345738673920
def w304 : Nat := 67555029245030640
def w305 : Nat := 360568349932977920
def w306 : Nat := 18397485201154441040
def w307 : Nat := 1085102592318504960
def w308 : Nat := 1080880407537319920
def w309 : Nat := 281410551218160
def w310 : Nat := 18374386239965949678
def w311 : Nat := 216229063415575344
def w312 : Nat := 13527611216913742522
def w313 : Nat := 6148909193678356480
def w314 : Nat := 5787213829741015280
def w315 : Nat := 1081145381502324480
def w316 : Nat := 12655308057587265440
def w317 : Nat := 12297818387356712960
def w318 : Nat := 360381793834108160
def w319 : Nat := 217070189811019824
def w320 : Nat := 18446727512315658240
def w321 : Nat := 17433981649917313024
def w322 : Nat := 17216713882784894478
def w323 : Nat := 1012762423505907438
def w324 : Nat := 18446738554676574970
def w325 : Nat := 93823560581120
def w326 : Nat := 16927600444109941482
def w327 : Nat := 2233819500556328704
def w328 : Nat := 16204198711956340736
def w329 : Nat := 1012762419497271296
def w330 : Nat := 1220494122279768304
def w331 : Nat := 1296775004620324864
def w332 : Nat := 1157690018086580464
def w333 : Nat := 18062524867779689130
def w334 : Nat := 1152657617521213440
def w335 : Nat := 17365598692207165440
def w336 : Nat := 1085367505901322240
def w337 : Nat := 16204214169021509358
def w338 : Nat := 16204198715964976878
def w339 : Nat := 18422724877122972330
def w340 : Nat := 72057589742960640
def w341 : Nat := 18422818334185269930
def w342 : Nat := 18442521884381737200
def w343 : Nat := 262709978263278
def w344 : Nat := 17216698429492621038
def w345 : Nat := 18014673391583296000
def w346 : Nat := 18374966855136706560
def w347 : Nat := 18014673387388928000
def w348 : Nat := 12610271374108307200
def w349 : Nat := 18446550903260446720
def w350 : Nat := 18446550904607887440
def w351 : Nat := 18446655747707088810
def w352 : Nat := 17365775344212091050
def w353 : Nat := 17723336826295808240
def w354 : Nat := 17723336822169272320
def w355 : Nat := 12297923203170304000
def w356 : Nat := 5788621222057082880
def w357 : Nat := 18446465910152626176
def w358 : Nat := 18229723550950883328
def w359 : Nat := 18446515581449404416
def w360 : Nat := 17362485914911113216
def w361 : Nat := 17361658025352429564
def w362 : Nat := 18446462817776173056
def w363 : Nat := 17578658684139995136
def w364 : Nat := 14757451549668016128
def w365 : Nat := 13527612320434006698
def w366 : Nat := 17578661999602102512
def w367 : Nat := 16927600444379429626
def w368 : Nat := 13889313185719185648
def w369 : Nat := 18446518897164091392
def w370 : Nat := 1085089346892005376
def w371 : Nat := 3689348813882916864
def w372 : Nat := 1152641060690657520
def w373 : Nat := 18442521880339415040
def w374 : Nat := 18446462663157350400
def w375 : Nat := 14754017507706719424
def w376 : Nat := 6148909172203540560
def w377 : Nat := 12297923206033615530
def w378 : Nat := 18446463629524992000
def w379 : Nat := 18446463629540720880
def w380 : Nat := 18086450604530117290
def w381 : Nat := 17365863670213570800
def w382 : Nat := 18446727581035069440
def w383 : Nat := 264978007326720
def w384 : Nat := 71777214277877760
def w385 : Nat := 18446463698244403200
def w386 : Nat := 14973571339666640844
def w387 : Nat := 18086362279875422890
def w388 : Nat := 18230514997409074380
def w389 : Nat := 1081145381250662400
def w390 : Nat := 720586938358868650
def w391 : Nat := 4222189075169280
def w392 : Nat := 16557098926080
def w393 : Nat := 18442521880591077120
def w394 : Nat := 18446727516610560000
def w395 : Nat := 17365599787422842880
def w396 : Nat := 67555089627217920
def w397 : Nat := 1152641125099438080
def w398 : Nat := 3688504376923534080
def w399 : Nat := 1085086039514480640
def w400 : Nat := 3689345503322112000
def w401 : Nat := 18442505387664998400
def w402 : Nat := 17361641541520588800
def w403 : Nat := 1085086099896729600
def w404 : Nat := 18084954904991562490
def w405 : Nat := 88304527626320
def w406 : Nat := 5787213825698693120
def w407 : Nat := 12659530243715891200
def w408 : Nat := 17339123139398922400
def w409 : Nat := 11574515958619894000
def w410 : Nat := 14974415773995368448
def w411 : Nat := 17348130476094714048
def w412 : Nat := 1084258154755919628
def w413 : Nat := 18432388626559008768
def w414 : Nat := 18442240478376099840
def w415 : Nat := 18379189044211875840
def w416 : Nat := 18374967890207113200
def w417 : Nat := 18374702976624234240
def w418 : Nat := 264913582817280
def w419 : Nat := 12659530246579202730
def w420 : Nat := 18446479160126668800
def w421 : Nat := 17361640450346250240
def w422 : Nat := 1085102528146640640
def w423 : Nat := 18446742974197923840
def w424 : Nat := 17294086455935693040

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 15625477333024561368
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [2,4,32]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 5998886239397237568
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (18374966859414961920,3,[2,0,1],true) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[2,0,1],true)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[6,9,12],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [64,512,4096]
def s2_QM : List Nat := [2,4,16,128,2048,8192]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 2 2 63 3 6 64 4161 262143 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_3 : List (List Nat) := [[w3,w1,w2,w4],[w5,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 4 [12816]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 16303279419382882880
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (18374966859414961920,3,[1,2,0],false) := mkSlice (w := 8) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17361641481138401520,3,[0,3,1],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(18374966859414961920,3,[1,2,0],false),(17361641481138401520,3,[0,3,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0,2]],[6,9,15],[1,2,4,7,8,11])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,512,32768]
def s3_QM : List Nat := [2,4,16,128,256,2048]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 63 3 6 64 4161 262143 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,0,3,1]]
def s3_d_3 : List (List Nat) := [[w6,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 1 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 1) (nx := s3_x_3) (decHints s3_P 4 [12816]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 6124709677184800512
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3674993371882992384,3,[2,0,4],true) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1080880403494997760,3,[1,0,4],true) := mkSlice (w := 8) s4_B s1_B s1_L (by decide +kernel)
def s4_Z : List SliceD := [(3674993371882992384,3,[2,0,4],true),(13889313184910721216,3,[0,3,4],false),(1080880403494997760,3,[1,0,4],true)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[8,9,10,12,16,18,21,23,26,28],[0,1,2,5,11,13,24,25,29,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [256,512,1024,4096,65536,262144,2097152,8388608,67108864,268435456]
def s4_QM : List Nat := [1,2,4,32,2048,8192,16777216,33554432,536870912,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 3 3 1023 10 10 1024 (ofL [1127000493261825,1074791425]) (ofL [1152921504606846975,1099511627775]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,4,5,2,6,10,7,8,9,11,12,13,15,16],[14,17,18,21,22,19,20,23,46,26,28,30,29]]
def s4_d_1 : List (List Nat) := [[w7,w8],[w9,w10],[w11,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 3 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w8,w12,w13],[w7,w14,w4],[w9,w12,w13],[w15,w4,w10],[w7,w16,w4],[w17,w4,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 3) (nx := s4_x_1) (decHints s4_P 8 [1126445858]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 6 = s4_d_2.length := rfl
def s4_d_3_0 : List (List Nat) := [[w18,w6,w19,w13],[w16,w19,w4,w13],[w20,w19,w4,w13],[w17,w19,w4,w13],[w21,w19,w4,w13],[w22,w0,w4,w13],[w0,w23,w4,w13],[w15,w14,w4,w13],[w8,w19,w4,w13],[w14,w12,w4,w13],[w14,w24,w4,w13],[w9,w19,w4,w13],[w15,w12,w4,w13],[w25,w15,w4,w13],[w0,w19,w4,w10],[w7,w0,w19,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_0 : LevelN true s4_T 3 s4_d_3_0 := levelStep_fast (nl := 6) (nx := s4_x_2) (decHints s4_P 8 [912540450]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3_1 : List (List Nat) := [[w16,w12,w4,w13],[w17,w12,w4,w13],[w0,w12,w4,w10],[w7,w0,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3_1 : LevelN true s4_T 3 s4_d_3_1 := levelStep_fast (nl := 6) (nx := s4_x_2) (decHints s4_P 6 [9016450]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_d_3 : List (List Nat) := (s4_d_3_0 ++ s4_d_3_1)
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := (LevelN_append s4_l_3_0 s4_l_3_1)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 20 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w18,w6,w1,w2,w13],[w6,w0,w19,w4,w13],[w6,w19,w4,w13],[w18,w0,w19,w4,w13],[w18,w19,w4,w13],[w26,w0,w19,w4,w13],[w0,w19,w4,w13,w27],[w28,w0,w19,w4,w13],[w29,w0,w19,w4,w13],[w14,w0,w19,w4,w13],[w14,w19,w4,w13],[w15,w0,w19,w4,w13],[w15,w19,w4,w13],[w0,w12,w19,w4,w13],[w0,w12,w4,w13],[w30,w0,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 20) (nx := s4_x_3) (decHints s4_P 58 [1152965905978901282,8154631000900989353,12805480525619115543,10016287852278036147,70043]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w0,w24,w19,w4,w13],[w25,w0,w19,w4,w13],[w0,w19,w31,w4,w13],[w32,w0,w19,w4,w13],[w0,w19,w4,w13],[w0,w33,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 20) (nx := s4_x_3) (decHints s4_P 10 [8445425586621227]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 22 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w6,w0,w1,w2,w4,w13],[w6,w1,w2,w4,w13],[w18,w0,w1,w2,w4,w13],[w18,w1,w2,w4,w13],[w26,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w27],[w28,w0,w1,w2,w4,w13],[w29,w0,w1,w2,w4,w13],[w0,w1,w19,w4,w13],[w0,w19,w4,w13],[w34,w0,w2,w4,w13],[w0,w35,w2,w4,w13],[w36,w0,w1,w4,w13],[w0,w1,w2,w31,w4,w13],[w32,w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 22) (nx := s4_x_4) (decHints s4_P 94 [5765278491487502898,13192469002846289416,85006542496076032,302785372091428865,12754312114772547680,12754364606357117623,106680657080577548,10193710]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 15 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 15) (nx := s4_x_5) (decHints s4_P 51 [10980902007544807696,18091716287054680186,127525825556776368,1882686383012624]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 8597502876133128016
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[4,6,8,9,10,13],[0,5,11])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [16,64,256,512,1024,8192]
def s5_QM : List Nat := [1,32,2048]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 6 3 8 37449 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16127636353814945744
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[2,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[4,7,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,128,256,512]
def s6_QM : List Nat := [1,2,4,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 6138499958182008112
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,5,8,12],[0,6,9,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,256,4096]
def s7_QM : List Nat := [1,64,512,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8448600070797882624
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18446462603027742720,5,[2,3,0,1],true) := mkSlice (w := 16) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (17361641481138401520,4,[1,0,4,3],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(18446462603027742720,5,[2,3,0,1],true),(12297829382473034410,5,[1,3,2,4],false),(868082074056920076,3,[0,3,4],false),(17361641481138401520,4,[1,0,4,3],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,4,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(1,[]),(0,[(0,1,2)]),(2,[]),(3,[]),(1,[(0,0,2)]),(4,[]),(0,[(0,0,3)]),(5,[]),(1,[(3,0,2)]),(0,[(2,0,3)]),(1,[(3,1,3)]),(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[8,13,14,16,18,19,20,21,26,29,30],[0,3,5,6,9,15,22,23,27])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [256,8192,16384,65536,262144,524288,1048576,2097152,67108864,536870912,1073741824]
def s8_QM : List Nat := [1,8,32,64,512,32768,4194304,8388608,134217728]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 13 13 511 11 9 512 (ofL [18049651735527937,1075843080]) (ofL [1152921504606846975,549755813887]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,6,4,3,8,12,14,15,16,2,13,17,18,11,0,5],[7,9,10,19]]
def s8_d_4 : List (List Nat) := [[w37,w6,w1,w2,w4],[w6,w38,w2,w4,w13],[w39,w6,w2,w4,w13],[w40,w6,w1,w2,w4],[w40,w0,w38,w2,w4],[w40,w39,w0,w2,w4],[w40,w41,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [59]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w6,w1,w2,w4,w13],[w0,w38,w2,w4,w13],[w39,w0,w2,w4,w13],[w40,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 40 [1302866455963281664,3633121856203371057,12878137190677969699,432]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 4 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 4) (nx := s8_x_5) (decHints s8_P 30 [1447697437054510816,3337785465006986260,8]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 18326552424675081812
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,16,512]
def s9_QM : List Nat := [1,2,8,256]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 3 4 16 273 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 18307411834196524560
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,3,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,3,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,9,10,12],[0,5,6,8])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,512,1024,4096]
def s10_QM : List Nat := [1,32,64,256]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 6077418582551516160
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,5,[0,3,1,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[10,12,17,18,20],[1,2,4,8,11,13,19,21,25])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [1024,4096,131072,262144,1048576]
def s11_QM : List Nat := [2,4,16,256,2048,8192,524288,2097152,33554432]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 5 9 512 68853957121 35184372088831 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1248]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 17862674584841811940
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,6,9,10,12,15],[1,4,11])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,512,1024,4096,32768]
def s12_QM : List Nat := [2,16,2048]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 2 2 7 6 3 8 37449 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_3 : List (List Nat) := [[w42,w0,w1,w4],[w0,w1,w2,w43]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decHints s12_P 4 [12816]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 8313490157799961408
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false),(264913582878960,3,[0,1,3],false),(361700864190383365,3,[1,3,4],false),(18446462603027742720,5,[2,3,1,0],true),(57421771435671756,3,[0,2,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,0,3)]),(4,[]),(3,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[6,9,12,17,18,20,24,29,30],[1,2,4,7,21,23,26,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [64,512,4096,131072,262144,1048576,16777216,536870912,1073741824]
def s13_QM : List Nat := [2,4,16,128,2097152,8388608,67108864,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 255 9 8 256 (ofL [72340172838076673,16]) (ofL [1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,4,2,5,3,6,7]]
def s13_d_5 : List (List Nat) := [[w3,w1,w2,w4,w13],[w40,w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 14 [153423782719205632]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 2 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 2) (nx := s13_x_5) (decHints s13_P 29 [2386383409378256608,8152712775627641620]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 6291624682010466128
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[4,6,8,9,10],[0,2,5,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [16,64,256,512,1024]
def s14_QM : List Nat := [1,4,32,2048]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 5 4 16 69905 1048575 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18435766382111555544
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[3,4,8,9],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,16,256,512]
def s15_QM : List Nat := [1,2,4,32]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 6148912402018947904
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[2,4,1,0],true) := mkSlice (w := 8) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (1080880403494997760,3,[4,0,1],true) := mkSlice (w := 8) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(217020518514230019,3,[0,4,3],false),(1085102592571150095,4,[0,1,3,4],false),(3689348814741910323,4,[0,2,4,3],false),(18374966859414961920,4,[2,4,1,0],true),(281470681808895,5,[0,1,2,3],false),(6148914691236517205,4,[1,2,3,4],false),(1080880403494997760,3,[4,0,1],true)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,1,3)]),(4,[(3,1,3)]),(5,[]),(4,[]),(6,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,8,9,12,14,18,20,26],[0,1,2,4,7,10,11,13,17,19,21,25])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,256,512,4096,16384,262144,1048576,67108864]
def s16_QM : List Nat := [1,2,4,16,128,1024,2048,8192,131072,524288,2097152,33554432]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 9 9 4095 8 12 4096 (ofL [281543712968705,16781313]) (ofL [1152921504606846975,68719476735]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[2,7,3,6,1,0,5,9,4,10,11,12,13,14,8]]
def s16_d_4 : List (List Nat) := [[w5,w0,w44,w2,w13],[w45,w0,w1,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [5]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 2 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w0,w1,w44,w2,w4,w13],[w0,w1,w2,w46,w4,w13],[w18,w0,w1,w2,w4,w13],[w0,w1,w2,w43,w13],[w5,w0,w1,w2,w4,w13],[w5,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 2) (nx := s16_x_4) (decHints s16_P 28 [2892861411787036999,94585112454658]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 6 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 6) (nx := s16_x_5) (decHints s16_P 48 [1374621683131024243,1225737418257219664,2382757233005052176,8465]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 8592999207785232192
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,9,10],[2,4,5,7,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [64,512,1024]
def s17_QM : List Nat := [4,16,32,128,2048]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 31 3 5 32 1057 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8598628793220101972
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,4,8,9,13],[0,1,3,5,11])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,16,256,512,8192]
def s18_QM : List Nat := [1,2,8,32,2048]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 5 5 32 1082401 33554431 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 8608442948112569664
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,10,12,17,18,20,29],[2,4,7,9,11,13,19,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,1024,4096,131072,262144,1048576,536870912]
def s19_QM : List Nat := [4,16,128,512,2048,8192,524288,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 3 3 255 7 8 256 282578800148737 72057594037927935 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,3,4]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w47,w13],[w0,w1,w2,w13,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [39651406586640]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 18302626278554992032
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s20_B s12_B s12_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,5,[0,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[5,7,11,12,17,19,20,24,27,29],[1,3,4,6,9,25])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,128,2048,4096,131072,524288,1048576,16777216,134217728,536870912]
def s20_QM : List Nat := [2,8,16,64,512,33554432]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2016]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 18140776105324379072
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [64,128,256,2048,4096]
def s21_QM : List Nat := [4,8,16,32,1024]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 31 5 5 32 1082401 33554431 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 8304764433519899456
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,8,12,14],[2,4,7,10,11])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,256,4096,16384]
def s22_QM : List Nat := [4,16,128,1024,2048]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 31 4 5 32 33825 1048575 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 8607298081629881344
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,18,22),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[2,1,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(1080880403494997760,3,[0,1,4],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[14,16,21,22,25,26],[0,6,9,12,15,18,23,27])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16384,65536,2097152,4194304,33554432,67108864]
def s23_QM : List Nat := [1,64,512,4096,32768,262144,8388608,134217728]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 255 6 8 256 1103823438081 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,4,5,3]]
def s23_d_4 : List (List Nat) := [[w49,w1,w2,w4,w13],[w0,w35,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 12 [581801673351216]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 8607298124579554314
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,3,[0,1,4],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (47851476196393130,3,[4,1,2],true) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (4222189076152335,3,[1,4,0],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_6 : SliceProp true s24_R s24_T (723401728380766730,3,[4,1,3],true) := mkSlice (w := 1) s24_B s1_B s1_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,3,[0,1,4],false),(47851476196393130,3,[4,1,2],true),(4222189076152335,3,[1,4,0],false),(361700864190383365,3,[1,3,4],false),(17294086455919964160,3,[0,1,4],false),(1080880403494997760,3,[0,1,4],false),(723401728380766730,3,[4,1,3],true)]
set_option maxRecDepth 16384 in
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_6
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,10,14,16,17,21,22,25,26,28],[0,2,4,5,6,7,8,9,11,12,15,18,19,23,27,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,1024,16384,65536,131072,2097152,4194304,33554432,67108864,268435456]
def s24_QM : List Nat := [1,4,16,32,64,128,256,512,2048,4096,32768,262144,524288,8388608,134217728,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 7 7 65535 11 16 65536 (ofL [281479271743489,4503668347895824,1099528405248]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,2,3,5,4,0,6,10,8,9,7,14,37,11,12,13],[27,28,29,31,35,36,38,39,42,46,15,16,17,18,21,22],[23,24,30,32,33,34,40,41,43,44,45,47,48,49,52,54],[56,57,58,61,62,125,127,133,134,162,19,20,25,26,50,51],[53,59,60,63,55,64,65,69,70,79,80,85,86,91,92,105],[106,107,108,109,114,115,116,123,124,126,128,129,130,131,132,135],[136,137,138,139,140,141,142,143,144,157,158,159,160,161,163,164],[171,178,183,190,199,66,67,68,71,72,73,74,75,76,77,78],[81,82,83,84,87,88,89,90,93,94,95,96,97,98,99,100],[101,102,103,104,110,111,112,113,117,118,119,120,121,122,145,146],[147,148,149,150,151,152,153,154,155,156,165,166,167,168,169,170],[172,173,174,175,176,177,179,180,181,182,184,185,186,187,188,189],[191,192,193,194,195,196,197,198,200,201]]
def s24_d_3 : List (List Nat) := [[w0,w50,w51,w13],[w52,w0,w51,w53],[w0,w54,w51,w53],[w52,w0,w54,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 4 = s24_d_3.length := rfl
def s24_d_4_0 : List (List Nat) := [[w55,w1,w2,w4,w13],[w45,w56,w1,w4,w13],[w57,w56,w1,w2,w13],[w56,w1,w47,w51,w13],[w58,w56,w1,w4,w13],[w0,w59,w60,w2,w13],[w52,w0,w60,w2,w13],[w49,w61,w2,w4,w13],[w0,w62,w1,w4,w13],[w0,w63,w1,w51,w13],[w64,w0,w1,w51,w13],[w65,w0,w1,w51,w13],[w0,w50,w2,w4,w13],[w66,w0,w2,w4,w13],[w0,w1,w51,w13,w67],[w68,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 2 [170]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w0,w1,w69,w13],[w70,w0,w61,w4,w13],[w0,w71,w61,w2,w13],[w72,w0,w61,w2,w13],[w0,w61,w4,w51,w13],[w0,w73,w4,w51,w13],[w74,w0,w1,w4,w13],[w34,w75,w1,w4,w13],[w52,w0,w2,w4,w53],[w0,w1,w51,w13,w53],[w0,w54,w2,w4,w53],[w0,w1,w51,w53],[w76,w0,w1,w2,w48],[w77,w0,w1,w2,w13],[w0,w35,w59,w51,w13],[w52,w0,w35,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 8 [2240386440]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_2 : List (List Nat) := [[w78,w0,w35,w2,w13],[w0,w1,w51,w13,w79],[w80,w81,w1,w2,w13],[w82,w59,w2,w4,w13],[w52,w82,w2,w4,w13],[w83,w0,w1,w2,w4],[w83,w0,w2,w4,w13],[w0,w1,w51,w84,w48],[w85,w1,w86,w4,w13],[w85,w1,w2,w87,w13],[w88,w1,w86,w4,w13],[w88,w1,w2,w87,w13],[w88,w89,w1,w2,w13],[w88,w1,w4,w51,w13],[w0,w89,w1,w86,w13],[w52,w0,w1,w51,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_2 : LevelN true s24_T 4 s24_d_4_2 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 3 [1808]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_3 : List (List Nat) := [[w90,w0,w1,w4,w13],[w52,w0,w54,w2,w4],[w0,w91,w1,w51,w13],[w0,w1,w51,w13,w92],[w0,w54,w1,w51,w13],[w0,w54,w51,w13],[w0,w93,w1,w51,w13],[w94,w0,w1,w4,w13],[w95,w0,w1,w2,w13],[w78,w96,w2,w4,w13],[w78,w97,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_3 : LevelN true s24_T 4 s24_d_4_3 := levelStep_fast (nl := 4) (nx := s24_x_3) (decHints s24_P 5 [497415]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := ((s24_d_4_0 ++ s24_d_4_1) ++ (s24_d_4_2 ++ s24_d_4_3))
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append (LevelN_append s24_l_4_0 s24_l_4_1) (LevelN_append s24_l_4_2 s24_l_4_3))
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 59 = s24_d_4.length := rfl
def s24_d_5_0 : List (List Nat) := [[w0,w1,w2,w4,w13,w98],[w99,w0,w1,w2,w4,w13],[w56,w1,w44,w2,w4,w13],[w56,w1,w2,w4,w47,w13],[w56,w1,w2,w4,w13,w27],[w56,w0,w1,w4,w51,w13],[w0,w59,w44,w2,w4,w13],[w52,w0,w44,w2,w4,w13],[w0,w1,w100,w4,w13],[w45,w0,w1,w4,w13],[w0,w1,w60,w2,w13],[w57,w0,w1,w2,w13],[w0,w1,w101,w2,w4,w13],[w102,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w103],[w0,w1,w104,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_0 : LevelN true s24_T 5 s24_d_5_0 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 23 [338398275616348322,9167591775602718]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_1 : List (List Nat) := [[w105,w49,w1,w2,w4,w13],[w105,w0,w1,w4,w51,w13],[w0,w1,w2,w4,w13,w106],[w0,w107,w1,w2,w4,w13],[w28,w49,w1,w2,w4,w13],[w49,w0,w59,w2,w4,w13],[w52,w49,w0,w2,w4,w13],[w0,w1,w108,w2,w4,w13],[w109,w0,w1,w2,w4,w13],[w0,w1,w2,w110,w13],[w111,w0,w1,w2,w13],[w0,w1,w2,w4,w13,w112],[w113,w0,w1,w2,w4,w13],[w34,w114,w0,w1,w4,w13],[w115,w114,w0,w1,w4,w13],[w0,w1,w116,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_1 : LevelN true s24_T 5 s24_d_5_1 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 27 [598891066040410,1402152207581505]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_2 : List (List Nat) := [[w117,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w118],[w0,w119,w1,w2,w4,w13],[w3,w0,w1,w4,w13,w120],[w0,w1,w121,w2,w4,w13],[w122,w0,w1,w2,w4,w13],[w0,w1,w123,w4,w13],[w124,w0,w1,w4,w13],[w0,w1,w2,w4,w13,w125],[w37,w0,w1,w2,w4,w13],[w80,w6,w0,w1,w2,w13],[w0,w63,w1,w2,w4,w13],[w126,w0,w1,w2,w4,w13],[w0,w1,w47,w51,w13],[w0,w1,w2,w4,w127,w13],[w64,w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_2 : LevelN true s24_T 5 s24_d_5_2 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 26 [504618791462637489,13984833529487032576,1]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_3 : List (List Nat) := [[w0,w1,w128,w2,w4,w13],[w65,w0,w1,w2,w4,w13],[w0,w1,w129,w4,w13],[w130,w0,w1,w4,w13],[w0,w1,w2,w4,w13,w67],[w0,w131,w1,w2,w4,w13],[w18,w0,w1,w51,w13],[w18,w0,w1,w2,w13,w48],[w0,w1,w132,w2,w4,w13],[w133,w0,w1,w2,w4,w13],[w0,w1,w134,w4,w13],[w135,w0,w1,w4,w13],[w0,w1,w2,w136,w13],[w137,w0,w1,w2,w13],[w26,w1,w2,w4,w13,w27],[w26,w0,w1,w4,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_3 : LevelN true s24_T 5 s24_d_5_3 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 33 [13839558356391690284,1248975098378722819,90283180117]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_4 : List (List Nat) := [[w0,w138,w1,w2,w4,w13],[w139,w0,w1,w2,w4,w13],[w0,w1,w140,w4,w13],[w58,w0,w1,w4,w13],[w0,w1,w61,w2,w4,w13],[w0,w61,w2,w4,w13],[w0,w73,w1,w2,w4,w13],[w0,w73,w2,w4,w13],[w28,w29,w1,w2,w4,w13],[w28,w0,w1,w4,w51,w13],[w0,w1,w141,w2,w4,w13],[w142,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w143],[w144,w0,w1,w2,w4,w13],[w0,w38,w1,w19,w4,w13],[w0,w38,w1,w4,w13,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_4 : LevelN true s24_T 5 s24_d_5_4 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 31 [4692944510953832464,6566513305247068720,554230187794638514]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_5 : List (List Nat) := [[w0,w1,w2,w24,w4,w13],[w25,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w145],[w0,w1,w2,w146,w4,w13],[w34,w39,w0,w1,w4,w13],[w147,w34,w0,w1,w4,w13],[w148,w1,w2,w4,w13],[w75,w1,w2,w4,w13],[w0,w1,w2,w149,w13],[w0,w1,w150,w2,w13],[w0,w1,w2,w4,w13,w151],[w0,w1,w152,w2,w4,w13],[w0,w1,w153,w4,w13],[w154,w0,w1,w4,w13],[w0,w1,w2,w4,w13,w53],[w0,w1,w2,w4,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_5 : LevelN true s24_T 5 s24_d_5_5 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 35 [1259899607211246404,4084764931849720129,738760301708]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_6 : List (List Nat) := [[w76,w0,w1,w2,w4,w13],[w76,w0,w1,w2,w4],[w0,w35,w1,w2,w43,w13],[w0,w35,w59,w2,w4,w13],[w52,w0,w35,w2,w4,w13],[w0,w35,w1,w51,w13],[w0,w35,w1,w2,w13,w48],[w0,w1,w2,w4,w155,w13],[w156,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w79],[w0,w1,w2,w4,w157,w13],[w80,w5,w0,w1,w2,w13],[w80,w0,w1,w51,w13],[w32,w80,w0,w1,w2,w13],[w82,w1,w2,w4,w13],[w81,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_6 : LevelN true s24_T 5 s24_d_5_6 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 52 [10029995392152222128,12685172027675377851,14606040817595009969,14822491359362015308,13369357]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_7 : List (List Nat) := [[w0,w1,w158,w4,w13],[w0,w159,w1,w4,w13],[w0,w1,w2,w4,w13,w160],[w0,w1,w161,w2,w4,w13],[w5,w0,w59,w2,w4,w13],[w5,w52,w0,w2,w4,w13],[w162,w0,w59,w2,w4,w13],[w162,w0,w1,w2,w4,w13],[w52,w0,w59,w1,w2,w4],[w52,w0,w1,w2,w4,w13],[w0,w59,w1,w2,w4,w84],[w0,w59,w2,w4,w13,w84],[w0,w59,w1,w4,w51,w13],[w163,w0,w59,w1,w4,w13],[w162,w0,w1,w2,w4,w84],[w52,w0,w2,w4,w13,w84]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_7 : LevelN true s24_T 5 s24_d_5_7 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 23 [4755816341350506560,1857033257009]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_8 : List (List Nat) := [[w0,w1,w4,w51,w13,w84],[w163,w0,w1,w4,w13,w84],[w0,w1,w2,w4,w84,w48],[w40,w0,w1,w2,w4,w84],[w0,w59,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w84],[w162,w52,w0,w1,w2,w4],[w162,w52,w0,w2,w4,w13],[w162,w0,w1,w4,w51,w13],[w162,w163,w0,w1,w4,w13],[w52,w85,w1,w2,w4,w13],[w85,w1,w2,w4,w13],[w52,w88,w1,w2,w4,w13],[w88,w1,w2,w4,w13],[w52,w0,w1,w86,w4,w13],[w0,w1,w86,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_8 : LevelN true s24_T 5 s24_d_5_8 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 30 [947180677305684203,2598349326713225686,384230115813172178]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_9 : List (List Nat) := [[w52,w0,w164,w1,w4,w13],[w0,w164,w1,w4,w13],[w52,w0,w1,w2,w87,w13],[w0,w1,w2,w87,w13],[w52,w0,w89,w1,w2,w13],[w0,w89,w1,w2,w13],[w52,w0,w1,w4,w51,w13],[w163,w52,w0,w1,w4,w13],[w52,w0,w1,w2,w4,w48],[w40,w52,w0,w1,w2,w4],[w163,w0,w1,w4,w13],[w163,w0,w1,w51,w13],[w0,w1,w51,w13,w48],[w32,w0,w1,w51,w13],[w0,w1,w165,w2,w4,w13],[w0,w91,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_9 : LevelN true s24_T 5 s24_d_5_9 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 71 [3473455027762312230,15195168297790145875,5909163567419052115,30698364921011456,8139518506366402941,22536196685160789,109]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_10 : List (List Nat) := [[w0,w1,w2,w4,w13,w92],[w0,w1,w2,w4,w166,w13],[w163,w0,w1,w165,w4,w13],[w163,w0,w91,w1,w4,w13],[w0,w1,w4,w51,w13],[w163,w0,w1,w4,w13,w92],[w163,w0,w1,w4,w166,w13],[w0,w1,w2,w167,w4,w13],[w168,w0,w1,w2,w4,w13],[w0,w1,w2,w169,w13],[w170,w0,w1,w2,w13],[w0,w1,w171,w4,w13,w120],[w0,w172,w1,w2,w4,w13],[w173,w0,w1,w2,w4,w13],[w0,w1,w174,w2,w4,w13],[w0,w175,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_10 : LevelN true s24_T 5 s24_d_5_10 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 29 [9008624565415116925,234760936715719009,1]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_11 : List (List Nat) := [[w147,w115,w0,w1,w4,w13],[w0,w1,w176,w2,w4,w13],[w0,w177,w1,w2,w4,w13],[w0,w1,w2,w4,w178,w13],[w179,w0,w1,w2,w4,w13],[w0,w1,w4,w180,w13],[w181,w0,w1,w4,w13],[w0,w1,w2,w31,w13,w48],[w0,w54,w1,w2,w4,w13],[w0,w54,w2,w4,w13],[w78,w0,w1,w2,w4,w13],[w78,w0,w2,w4,w13],[w0,w1,w182,w2,w4,w13],[w0,w93,w1,w2,w4,w13],[w0,w1,w183,w4,w13],[w0,w1,w184,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_11 : LevelN true s24_T 5 s24_d_5_11 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 45 [17712799119908798621,4756741354768145504,6679740607034805041,1100585405701]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_d_5_12 : List (List Nat) := [[w32,w40,w0,w1,w2,w13],[w0,w1,w185,w2,w4,w13],[w0,w186,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5_12 : LevelN true s24_T 5 s24_d_5_12 := levelStep_fast (nl := 59) (nx := s24_x_4) (decHints s24_P 2 [2063]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_d_5 : List (List Nat) := (((s24_d_5_0 ++ (s24_d_5_1 ++ s24_d_5_2)) ++ (s24_d_5_3 ++ (s24_d_5_4 ++ s24_d_5_5))) ++ ((s24_d_5_6 ++ (s24_d_5_7 ++ s24_d_5_8)) ++ ((s24_d_5_9 ++ s24_d_5_10) ++ (s24_d_5_11 ++ s24_d_5_12))))
set_option maxRecDepth 16384 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := (LevelN_append (LevelN_append (LevelN_append s24_l_5_0 (LevelN_append s24_l_5_1 s24_l_5_2)) (LevelN_append s24_l_5_3 (LevelN_append s24_l_5_4 s24_l_5_5))) (LevelN_append (LevelN_append s24_l_5_6 (LevelN_append s24_l_5_7 s24_l_5_8)) (LevelN_append (LevelN_append s24_l_5_9 s24_l_5_10) (LevelN_append s24_l_5_11 s24_l_5_12))))
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 195 = s24_d_5.length := by decide +kernel
def s24_d_6_0 : List (List Nat) := [[w56,w0,w1,w2,w4,w13],[w0,w1,w44,w2,w4,w13],[w105,w0,w1,w2,w4,w13],[w49,w0,w1,w2,w4,w13],[w114,w0,w1,w2,w4,w13],[w0,w1,w2,w46,w4,w13],[w42,w0,w1,w2,w4,w13],[w3,w0,w1,w2,w4,w13],[w6,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w47,w13],[w187,w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_0 : LevelN true s24_T 6 s24_d_6_0 := levelStep_fast (nl := 195) (nx := s24_x_5) (decHints s24_P 279 [9413088576643596322,10386341064056373904,6921945768881299936,1139459084265717772,3463867347855474703,2793850259953140226,17298593212891406336,7735776810805231648,1153074438751715451,1196579544845326529,16145406979397562625,152566309331271713,7062312720437219586,19813500448760418,14703059676091321264,13896982558127689728,936764875881582606,1102826656091734480,6917810764715716611,2314850539265786624,3738023013065433104,0]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_1 : List (List Nat) := [[w18,w0,w1,w2,w4,w13],[w26,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w27],[w28,w0,w1,w2,w4,w13],[w29,w0,w1,w2,w4,w13],[w0,w38,w1,w2,w4,w13],[w0,w1,w2,w19,w4,w13],[w34,w0,w1,w2,w4,w13],[w39,w0,w1,w2,w4,w13],[w0,w35,w1,w2,w4,w13],[w0,w1,w2,w4,w43,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_1 : LevelN true s24_T 6 s24_d_6_1 := levelStep_fast (nl := 195) (nx := s24_x_5) (decHints s24_P 281 [30698389621501952,2163714664670693329,2886563409636134145,738328840058837519,1080877375327780658,16195208154404941868,17577566998999651313,17429495835754694144,2455674785642991380,16208457649308574465,6945940772906610447,72304915436986384,8426517546307510534,148934545379394801,3675469532913213186,4688810319432422640,5385266439299019524,17298662568890605377,17370402737479880916,2733990573721522676,17365938300104351505,6869662752171950133,17293895104111964166,585186965940739921,3554747493832917506,64180658844465]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_2 : List (List Nat) := [[w80,w0,w1,w2,w4,w13],[w5,w0,w1,w2,w4,w13],[w0,w59,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w84],[w162,w0,w1,w2,w4,w13],[w52,w0,w1,w2,w4,w13],[w0,w1,w188,w2,w4,w13],[w0,w1,w2,w4,w51,w13],[w0,w1,w4,w51,w13],[w163,w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_2 : LevelN true s24_T 6 s24_d_6_2 := levelStep_fast (nl := 195) (nx := s24_x_5) (decHints s24_P 310 [13110879097725132802,17667781811090867699,60218055815542177,17366150578579760624,2233828227794599942,5404884705344233225,15002336175776050539,1364643197180965371,3387272287570869677,4827259703569224432,218195208999015727,1742801933813277171,14820663563268587844,3959459002985937455,3449026080662374128,8005552169523048217,8002174418262126346,15129314611532331998,17509484847011192253,4544136709290586175,6935561018672414722,1239355287334297617,1373951108754362640,17170002574258481,17298061242514342285,17451190518890321265,5831356614316928834,6917899912365409087,1725178824090580721,15064563023060477937,68423710]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6_3 : List (List Nat) := [[w163,w0,w1,w4,w13],[w36,w0,w1,w2,w4,w13],[w0,w1,w171,w2,w4,w13],[w0,w1,w2,w4,w13,w120],[w147,w0,w1,w2,w4,w13],[w115,w0,w1,w2,w4,w13],[w0,w1,w2,w31,w4,w13],[w0,w1,w2,w4,w13,w48],[w32,w0,w1,w2,w4,w13],[w40,w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6_3 : LevelN true s24_T 6 s24_d_6_3 := levelStep_fast (nl := 195) (nx := s24_x_5) (decHints s24_P 264 [18361536257117478913,3315214921152065875,3410055251151028738,1166488242490503933,1153765942472213823,9797439247108542512,1909245976046010641,144919210621866260,17385240313609535775,6917829401283674467,4684042756533901297,2306533446164541718,1225876592341088244,10317191763853591579,5255722270059407601,2317615482425848800,17535029304200757744,3743960852992045928,16155309631536705845,52056380851394804,122142548511738097,10318309873412867135,8282123224580263741,10166238269759]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_d_6 : List (List Nat) := ((s24_d_6_0 ++ s24_d_6_1) ++ (s24_d_6_2 ++ s24_d_6_3))
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := (LevelN_append (LevelN_append s24_l_6_0 s24_l_6_1) (LevelN_append s24_l_6_2 s24_l_6_3))
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 42 = s24_d_6.length := rfl
def s24_d_7 : List (List Nat) := [[w0,w1,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 42) (nx := s24_x_6) (decHints s24_P 42 [935353765352667530,14250730350576479260,13242754120798900470,13524796462835812552,16050774980287056844,464]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def stop_T : Nat := 72321386398416880
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,0,4),(3,0,8),(4,9,25),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (47851476196393130,3,[4,5,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,2,1,3],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,2,5,4],true) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1229782938247303441,3,[5,2,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966855153418495,7,[4,0,1,3,2],false) := mkEqSlice (src := 3) (dst := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,4,1,2,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,0,1,5],true) := mkSlice (w := 24) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3674993371882992384,5,[0,2,5,4],true) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],true) := mkSlice (w := 40) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641477348724495,6,[4,0,1,2,3],false) := mkEqSlice (src := 2) (dst := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,7,[4,5,0,2,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,2,1,3,0],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (57421771435671756,4,[4,5,0,2],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,5,0,3,2],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (56294136361779,5,[5,2,0,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (217020518514230019,4,[4,0,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (9838263505978427528,4,[4,5,3,2],false) := mkSlice (w := 3) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (281470681808895,6,[5,1,0,2,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1095216660735,4,[1,5,0,2],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214294589695,6,[4,5,1,0,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (93823560602965,4,[5,1,2,3],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,1,3,2],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18374687579166474495,8,[3,5,1,0,2],false) := mkEqSlice (src := 3) (dst := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,1,0,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (281470681743360,4,[2,1,3,0],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14355442858917939,4,[4,5,0,2],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,2,3,0],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3689292520605548544,4,[5,0,3,2],false) := mkSlice (w := 16) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4919131752989213764,4,[4,5,3,2],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17298308644996116495,6,[4,5,1,0,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s23_B s23_L (by decide +kernel)
def stop_Z : List SliceD := [(47851476196393130,3,[4,5,2],false),(6148914689804861440,5,[4,2,1,3],false),(6124988953138320640,5,[1,2,5,4],true),(1229782938247303441,3,[5,2,3],false),(18374966855153418495,7,[4,0,1,3,2],false),(6148914691236517205,7,[5,4,1,2,3],false),(18374686483949813760,4,[2,0,1,5],true),(3674993371882992384,5,[0,2,5,4],true),(18374966855136706560,4,[0,1,2,4],true),(17361641477348724495,6,[4,0,1,2,3],false),(3689348814741910323,7,[4,5,0,2,3],false),(18446744069414584320,7,[4,2,1,3,0],false),(57421771435671756,4,[4,5,0,2],false),(14757395258967641292,6,[4,5,0,3,2],false),(56294136361779,5,[5,2,0,3],false),(217020518514230019,4,[4,0,5,3],false),(9838263505978427528,4,[4,5,3,2],false),(281470681808895,6,[5,1,0,2,3],false),(1095216660735,4,[1,5,0,2],false),(71777214294589695,6,[4,5,1,0,2],false),(93823560602965,4,[5,1,2,3],false),(6148820867675914240,4,[5,1,3,2],false),(18374687579166474495,8,[3,5,1,0,2],false),(1085102592318504960,4,[4,1,0,3],false),(281470681743360,4,[2,1,3,0],false),(14355442858917939,4,[4,5,0,2],false),(3689348813882916864,4,[4,2,3,0],false),(3689292520605548544,4,[5,0,3,2],false),(4919131752989213764,4,[4,5,3,2],false),(17298308644996116495,6,[4,5,1,0,2],false)]
set_option maxRecDepth 16384 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(3,1,3)]),(2,[(2,1,2)]),(3,[]),(4,[(1,1,2)]),(5,[(0,1,2),(3,2,3)]),(2,[(0,1,2)]),(6,[(1,1,2)]),(7,[(0,0,3)]),(5,[(0,1,2),(1,3,4)]),(1,[(0,0,2)]),(5,[(0,1,2),(0,0,3)]),(5,[(3,3,4),(3,1,2)]),(1,[(3,0,2)]),(5,[(3,1,2),(0,0,3)]),(5,[]),(2,[]),(1,[(1,1,3)]),(8,[(1,0,1)]),(5,[(3,3,4),(0,0,3)]),(9,[(1,1,2)]),(10,[(3,0,2),(2,2,3)]),(11,[(1,3,4),(1,2,4)]),(12,[]),(13,[(1,3,4)]),(13,[]),(2,[(0,0,3)]),(10,[(3,3,4)]),(10,[]),(14,[(1,1,3)]),(15,[]),(10,[(1,2,3),(3,0,2)]),(5,[(3,1,2)]),(13,[(1,2,4)]),(16,[]),(10,[(1,2,3),(0,5,1)]),(1,[]),(5,[(0,0,3)]),(10,[(0,0,2),(2,1,2)]),(5,[(0,1,2)]),(13,[(2,1,2)]),(17,[(2,0,2)]),(18,[]),(5,[(3,3,4),(0,1,2)]),(14,[(3,1,3)]),(6,[]),(9,[]),(11,[]),(10,[(3,3,4),(3,0,2)]),(10,[(3,0,2)]),(2,[(2,0,3)]),(10,[(3,0,2),(1,3,4)]),(5,[(3,1,2),(1,3,4)]),(19,[(1,2,3)]),(13,[(2,2,4)]),(10,[(2,2,3)]),(10,[(0,0,2)]),(10,[(0,1,2)]),(10,[(1,3,4)]),(5,[(3,3,4)]),(5,[(3,1,3)]),(20,[]),(10,[(3,1,2)]),(10,[(0,2,3)]),(13,[(1,2,3)]),(17,[(1,1,2)]),(11,[(1,2,4)]),(11,[(1,2,4),(1,1,3)]),(7,[]),(5,[(0,2,3),(3,5,4)]),(21,[]),(5,[(2,2,3),(3,5,0)]),(13,[(1,0,3)]),(22,[(1,2,3)]),(10,[(0,0,3),(3,5,2)]),(10,[(2,0,3),(3,5,1)]),(4,[(1,1,4)]),(4,[(2,3,4)]),(23,[]),(22,[(1,3,4),(0,5,1)]),(24,[]),(8,[]),(10,[(3,3,4),(1,1,3)]),(11,[(3,1,3),(1,1,3)]),(11,[(3,1,3)]),(10,[(0,0,3)]),(22,[(1,0,4),(2,5,2)]),(25,[]),(4,[(0,3,4)]),(11,[(3,1,3),(1,0,1)]),(11,[(1,1,3)]),(14,[]),(10,[(2,0,3)]),(26,[]),(11,[(1,0,1)]),(10,[(1,2,3)]),(27,[]),(10,[(2,1,2)]),(19,[(2,1,3)]),(5,[(0,2,3)]),(19,[]),(5,[(2,2,3)]),(22,[]),(10,[(1,0,3)]),(10,[(3,0,3)]),(10,[(0,1,3)]),(10,[(2,1,3)]),(10,[(3,0,1)]),(22,[(1,2,3),(1,0,3)]),(10,[(0,0,1)]),(22,[(1,2,3),(0,0,1)]),(22,[(2,2,3)]),(22,[(1,3,4)]),(22,[(1,0,3),(2,5,4)]),(22,[(1,0,3),(0,0,1)]),(22,[(2,1,3)]),(28,[]),(11,[(1,1,2),(1,1,3)]),(7,[(0,1,2)]),(11,[(1,1,2)]),(19,[(3,0,1)]),(29,[]),(22,[(1,0,4),(0,0,1)]),(22,[(1,0,4)]),(22,[(2,0,4)]),(11,[(1,0,1),(2,5,2)]),(22,[(3,0,1),(0,1,4)]),(11,[(3,0,3)]),(22,[(3,3,4)]),(22,[(1,0,3)]),(22,[(1,0,2)]),(11,[(3,2,3)]),(11,[(1,0,2)]),(22,[(0,1,4)]),(22,[(2,1,4)]),(22,[(0,0,1)]),(22,[(3,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,9,10,11,12,20,21,22,24,28,29,30,31,33,35,37,38,40,41,42,45,46,47,56],[0,1,2,3,16,17,18,25,26,27,32,34,36,44,48,49,51,53,54,57,58,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,512,1024,2048,4096,1048576,2097152,4194304,16777216,268435456,536870912,1073741824,2147483648,8589934592,34359738368,137438953472,274877906944,1099511627776,2199023255552,4398046511104,35184372088832,70368744177664,140737488355328,72057594037927936]
def stop_QM : List Nat := [1,2,4,8,65536,131072,262144,33554432,67108864,134217728,4294967296,17179869184,68719476736,17592186044416,281474976710656,562949953421312,2251799813685248,9007199254740992,18014398509481984,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 137 137 33554431 27 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,25,15,0,28,30,23,70,47,53,65,1,36,42,7,8],[34,91,6,61,45,100,102,78,24,27,59,3,66,68,29,67],[84,60,90,58,37,80,87,20,46,49,9,17,81,12,50,73],[103,22,64,13,56,10,26,35,105,106,18,19,33,94,39,116],[32,57,95,137,138,40,55,98,140,2,92,104,139,189,44,63],[147,152,155,75,85,107,142,146,149,154,159,171,181,97,141,144],[148,151,153,156,169,175,177,178,186,338,120,143,145,150,157,161],[162,166,167,170,172,174,179,180,182,184,188,204,248,276,289,339],[404,409,96,99,101,109,165,168,173,176,183,185,187,190,191,192],[195,203,213,216,226,231,233,241,252,263,264,319,320,322,334,335],[354,366,385,391,93,158,160,163,164,21,41,194,197,198,212,214],[215,217,224,228,230,232,237,242,243,244,246,254,255,257,261,262],[269,277,278,279,281,288,297,298,299,312,314,316,317,318,321,323],[333,336,344,351,359,361,386,387,398,406,408,4,43,193,196,199],[200,201,219,220,221,227,229,235,236,239,240,247,249,253,256,259],[260,268,270,271,272,273,280,283,286,306,308,311,313,327,328,329],[330,332,337,340,345,349,352,355,360,362,363]]
def stop_d_3 : List (List Nat) := [[w102,w45,w189,w51],[w190,w101,w189,w4],[w191,w44,w2,w189],[w192,w189,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w100,w101,w2,w189,w4],[w100,w44,w189,w51,w13],[w102,w45,w46,w51,w193],[w102,w45,w2,w189,w4],[w45,w44,w189,w51,w13],[w102,w101,w2,w189,w4],[w101,w44,w2,w189,w194],[w190,w101,w46,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 4 [38909569039]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w101,w195,w2,w189,w4],[w101,w44,w2,w189,w51],[w196,w101,w2,w189,w4],[w101,w44,w2,w189,w197],[w102,w44,w2,w189,w51],[w102,w198,w2,w189,w4],[w102,w44,w2,w189,w197],[w190,w44,w189,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 5 [652882244097079567]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w192,w46,w51,w13,w193],[w44,w171,w189,w51,w13],[w115,w44,w189,w51,w13],[w199,w44,w2,w189,w13],[w44,w2,w189,w200,w13],[w192,w2,w189,w4,w13],[w201,w2,w189,w4,w13],[w44,w2,w4,w13,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 5 [58826135732026639]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w203,w44,w189,w4,w13],[w44,w204,w189,w4,w13],[w205,w44,w189,w206,w13],[w207,w2,w189,w4,w13],[w208,w2,w189,w4,w13],[w209,w46,w4,w13,w193],[w210,w44,w211,w13,w193],[w210,w44,w183,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w64,w192,w2,w4,w193],[w36,w44,w13,w212,w193],[w213,w101,w195,w2,w51],[w102,w0,w2,w214,w193],[w215,w0,w2,w216,w193],[w0,w101,w217,w51,w193],[w102,w218,w0,w2,w193],[w0,w2,w219,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 2 [195]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w190,w0,w101,w51,w193],[w220,w44,w2,w221,w13],[w36,w44,w221,w206,w13],[w36,w44,w222,w221,w13],[w223,w44,w224,w2,w13],[w225,w2,w226,w51,w193],[w227,w2,w228,w51,w13],[w225,w229,w2,w51,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w230,w231,w2,w51,w193],[w232,w230,w2,w51,w193],[w227,w233,w51,w13,w193],[w234,w227,w2,w13,w193],[w235,w236,w0,w2,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ ((stop_d_4_3 ++ stop_d_4_4) ++ (stop_d_4_5 ++ stop_d_4_6)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append (LevelN_append stop_l_4_3 stop_l_4_4) (LevelN_append stop_l_4_5 stop_l_4_6)))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 53 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w102,w1,w2,w46,w51,w193],[w102,w36,w1,w2,w46,w193],[w1,w44,w2,w189,w51,w13],[w36,w1,w44,w2,w189,w13],[w1,w44,w2,w189,w197,w13],[w205,w1,w44,w2,w189,w13],[w213,w1,w101,w2,w51,w193],[w36,w213,w1,w101,w2,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 1 [175]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w102,w0,w1,w2,w238,w4],[w0,w1,w239,w51,w13,w193],[w45,w100,w46,w4,w13,w193],[w100,w101,w2,w46,w4,w193],[w100,w44,w46,w51,w13,w193],[w100,w44,w2,w189,w4,w13],[w100,w44,w46,w240,w13,w193],[w102,w45,w2,w46,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 10 [1096548510527193311,14358899822840]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w45,w44,w46,w51,w13,w193],[w45,w44,w2,w189,w4,w13],[w102,w45,w46,w4,w13,w193],[w102,w45,w46,w4,w193],[w45,w195,w46,w4,w13,w193],[w241,w44,w2,w4,w13,w193],[w102,w101,w2,w46,w4,w193],[w242,w101,w44,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 13 [807044820692562207,222182716219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w101,w44,w2,w189,w4,w13],[w241,w101,w44,w2,w4,w193],[w101,w44,w2,w46,w194,w193],[w101,w195,w2,w46,w4,w193],[w101,w44,w2,w46,w51,w193],[w101,w44,w2,w189,w4,w193],[w101,w44,w2,w189,w4],[w102,w44,w2,w189,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 33 [3387820395350586235,1436872715906838724,17511107721787269059,2282674160110007168,47768219452]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w102,w44,w2,w46,w51,w193],[w102,w44,w2,w189,w4,w193],[w102,w44,w2,w189,w4],[w44,w46,w239,w4,w13,w193],[w190,w44,w46,w4,w13,w193],[w195,w44,w2,w189,w4,w13],[w44,w171,w46,w51,w13,w193],[w115,w44,w46,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 30 [4260189250060939551,15997031287159509235,17595294515771724280,15051583211219328865,29168]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w44,w2,w189,w46,w51,w13],[w44,w2,w189,w51,w13,w193],[w44,w2,w189,w51,w13],[w243,w44,w2,w46,w51,w13],[w244,w44,w2,w51,w13,w193],[w242,w36,w44,w2,w13,w193],[w36,w44,w2,w189,w13,w193],[w36,w44,w2,w189,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 31 [2268542296168267984,8214037074500375036,12901422976707604347,792899491860791095]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w192,w2,w46,w4,w13,w193],[w44,w171,w2,w189,w4,w13],[w201,w2,w46,w4,w13,w193],[w44,w2,w189,w4,w13,w120],[w147,w44,w2,w189,w4,w13],[w44,w2,w237,w46,w4,w13],[w242,w115,w44,w2,w4,w193],[w115,w44,w2,w189,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 17 [16281493034857068335,8055875079457677115,7470283]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w245,w2,w46,w4,w13,w193],[w44,w2,w246,w189,w4,w13],[w44,w2,w4,w13,w247,w193],[w44,w2,w4,w13,w247],[w242,w44,w2,w189,w4,w13],[w243,w242,w44,w2,w4,w13],[w44,w2,w4,w13,w248,w193],[w44,w2,w189,w46,w197,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 9 [1143368070131300275]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w44,w2,w189,w197,w13,w193],[w205,w44,w2,w189,w13,w193],[w44,w2,w189,w4,w249,w13],[w250,w44,w2,w189,w4,w13],[w196,w44,w2,w189,w4,w13],[w198,w44,w2,w189,w4,w13],[w44,w2,w189,w197,w13],[w205,w44,w2,w189,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 35 [6049376907349917904,8873205205277482956,1008097661472288635,4013605464619093883,771827]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w44,w2,w251,w189,w4,w13],[w44,w2,w189,w4,w13,w252],[w253,w44,w2,w189,w4,w13],[w254,w44,w2,w189,w4,w13],[w44,w46,w4,w13,w255,w193],[w203,w44,w46,w4,w13,w193],[w256,w44,w2,w4,w13,w193],[w44,w257,w46,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 14 [4273695818701919987,39853936164812]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w44,w204,w46,w4,w13,w193],[w258,w44,w2,w4,w13,w193],[w100,w101,w2,w4,w47,w193],[w102,w45,w2,w4,w47,w193],[w44,w2,w211,w47,w13,w193],[w210,w60,w44,w2,w13,w193],[w259,w44,w2,w4,w13,w193],[w64,w101,w44,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 8 [13204400169100244543,1203]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w259,w101,w44,w2,w4,w193],[w101,w195,w2,w4,w47,w193],[w210,w101,w44,w2,w4,w193],[w101,w44,w2,w4,w260,w193],[w102,w210,w44,w2,w4,w193],[w102,w44,w2,w4,w260,w193],[w64,w36,w44,w2,w13,w193],[w36,w44,w2,w260,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 8 [15479913974690892603,15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w44,w2,w261,w4,w13,w193],[w32,w210,w44,w2,w13,w193],[w192,w2,w4,w47,w13,w193],[w262,w44,w2,w4,w13,w193],[w64,w44,w171,w2,w4,w193],[w44,w263,w2,w4,w13,w193],[w44,w2,w237,w4,w47,w13],[w264,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 6 [3106324677938955]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w44,w224,w2,w4,w260,w13],[w44,w2,w265,w4,w13,w193],[w44,w2,w4,w13,w266,w193],[w64,w44,w2,w4,w249,w193],[w32,w44,w2,w47,w249,w193],[w267,w44,w2,w4,w13,w193],[w102,w45,w2,w4,w27,w193],[w101,w195,w2,w4,w27,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 5 [62005184208]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w101,w44,w2,w51,w27,w193],[w102,w58,w44,w2,w4,w193],[w102,w44,w2,w4,w268,w193],[w58,w44,w2,w51,w13,w193],[w44,w2,w51,w13,w268,w193],[w36,w58,w44,w2,w13,w193],[w36,w44,w2,w13,w268,w193],[w44,w2,w269,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 2 [8650351]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w44,w224,w2,w4,w13,w268],[w44,w2,w4,w13,w212,w193],[w44,w2,w270,w4,w13,w193],[w213,w100,w101,w2,w4,w193],[w102,w45,w213,w2,w4,w193],[w45,w213,w195,w2,w4,w13],[w102,w213,w101,w2,w4,w193],[w213,w101,w195,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 6 [219911044923]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w213,w101,w44,w2,w194,w193],[w213,w101,w195,w2,w4],[w213,w101,w44,w2,w51,w193],[w102,w213,w44,w2,w51,w193],[w213,w195,w44,w2,w51,w13],[w192,w213,w2,w4,w13,w193],[w213,w201,w2,w4,w13,w193],[w213,w44,w2,w4,w13,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 9 [17307104872247790604,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w213,w44,w2,w237,w4,w13],[w272,w0,w101,w2,w4,w193],[w215,w0,w100,w2,w13,w193],[w0,w100,w101,w2,w51,w193],[w36,w0,w100,w101,w2,w193],[w102,w45,w0,w2,w51,w193],[w102,w45,w36,w0,w2,w193],[w102,w0,w2,w211,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 10 [27920032943459123]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w102,w0,w2,w273,w4,w193],[w0,w44,w2,w214,w13,w193],[w102,w215,w0,w2,w193],[w215,w0,w195,w2,w13,w193],[w250,w215,w0,w44,w2,w193],[w0,w101,w217,w2,w4,w193],[w0,w101,w2,w4,w216,w193],[w102,w0,w101,w2,w51,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 27 [15343979107125769777,13889999280211050342,17562419880690073360,162]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w102,w36,w0,w101,w2,w193],[w218,w0,w44,w2,w13,w193],[w0,w44,w274,w2,w13,w193],[w101,w275,w44,w2,w51,w193],[w276,w0,w101,w44,w2,w193],[w0,w101,w44,w2,w214,w193],[w215,w277,w0,w44,w2,w193],[w190,w0,w101,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 13 [894315492409326902,12297615331084]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w0,w101,w195,w2,w51,w193],[w36,w0,w101,w195,w2,w193],[w0,w101,w195,w224,w2,w4],[w218,w0,w101,w44,w2,w193],[w0,w101,w44,w274,w2,w193],[w0,w44,w278,w51,w13,w193],[w0,w44,w2,w238,w4,w13],[w0,w44,w217,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 6 [738488066384261167]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w102,w0,w44,w2,w237,w4],[w102,w0,w44,w278,w51,w193],[w102,w0,w44,w2,w238,w4],[w102,w0,w44,w217,w51,w193],[w0,w44,w239,w51,w13,w193],[w190,w0,w44,w51,w13,w193],[w44,w2,w279,w4,w13,w193],[w44,w2,w280,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 4 [582154815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w192,w0,w2,w51,w13,w193],[w281,w0,w44,w2,w13,w193],[w0,w201,w2,w51,w13,w193],[w282,w44,w2,w51,w13,w193],[w283,w44,w2,w51,w13,w193],[w0,w44,w2,w237,w51,w13],[w44,w2,w284,w51,w13,w193],[w44,w2,w51,w13,w285,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 4 [2070132527]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w286,w44,w2,w4,w13,w193],[w287,w44,w2,w13,w288,w193],[w287,w44,w2,w13,w289],[w290,w36,w44,w2,w13,w193],[w36,w286,w44,w2,w13,w193],[w291,w36,w0,w2,w13,w193],[w36,w292,w44,w2,w221,w13],[w42,w36,w44,w2,w221,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 14 [795836095586680786,48314384336]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w36,w293,w44,w2,w221,w13],[w28,w36,w44,w2,w221,w13],[w192,w36,w0,w2,w13,w193],[w36,w0,w201,w2,w13,w193],[w36,w0,w44,w2,w237,w13],[w36,w0,w44,w13,w255,w193],[w203,w36,w0,w44,w13,w193],[w192,w0,w2,w4,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 4 [55495097391]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w0,w201,w171,w2,w4,w193],[w94,w0,w44,w2,w4,w193],[w201,w294,w2,w4,w13,w193],[w0,w201,w2,w295,w13,w193],[w296,w0,w201,w2,w13,w193],[w0,w201,w2,w4,w249,w193],[w297,w44,w2,w237,w4,w13],[w44,w2,w284,w298,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 9 [8877636879159856140]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w299,w292,w44,w224,w2,w13],[w0,w300,w2,w4,w13,w193],[w301,w44,w2,w4,w13,w193],[w209,w0,w2,w4,w13,w193],[w0,w302,w2,w51,w13,w193],[w36,w0,w302,w2,w13,w193],[w0,w1,w171,w189,w51,w13],[w115,w0,w1,w189,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 6 [32086083142693167]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w199,w0,w1,w2,w189,w13],[w287,w1,w2,w46,w13,w289],[w36,w0,w1,w2,w13,w247],[w0,w1,w2,w189,w200,w13],[w170,w0,w1,w2,w189,w13],[w0,w1,w2,w4,w13,w202],[w299,w0,w1,w2,w189,w13],[w303,w0,w1,w2,w189,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 9 [13183127869585405999,51]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w205,w0,w1,w2,w189,w13],[w304,w0,w1,w189,w4,w13],[w203,w0,w1,w189,w4,w13],[w0,w1,w204,w189,w4,w13],[w205,w105,w1,w2,w189,w13],[w205,w0,w1,w189,w206,w13],[w305,w0,w1,w2,w189,w13],[w0,w1,w2,w237,w306,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 7 [1063173318000435]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w36,w0,w1,w13,w212,w193],[w236,w0,w2,w237,w4,w13],[w32,w236,w0,w2,w249,w193],[w235,w0,w1,w2,w237,w4],[w227,w2,w226,w51,w13,w193],[w229,w227,w2,w51,w13,w193],[w230,w227,w2,w51,w193],[w225,w227,w2,w51,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 25 [18437542515320289343,15199753454940273635,4599287597631780019,993244094]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_30 : List (List Nat) := [[w231,w227,w2,w51,w13,w193],[w232,w227,w2,w51,w13,w193],[w307,w227,w2,w51,w13,w193],[w236,w2,w280,w51,w13,w193],[w281,w236,w0,w2,w13,w193],[w236,w0,w2,w237,w51,w13],[w235,w115,w236,w0,w2,w193],[w308,w236,w0,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_30 : LevelN true stop_T 5 stop_d_5_30 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 10 [17565076897836061023,569515986]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_31 : List (List Nat) := [[w235,w236,w0,w2,w249,w193],[w309,w236,w0,w2,w13,w193],[w2,w280,w310,w51,w13,w193],[w311,w281,w0,w2,w13,w193],[w0,w312,w2,w51,w13,w193],[w235,w0,w1,w2,w237,w51],[w250,w115,w0,w1,w224,w51],[w0,w1,w224,w257,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_31 : LevelN true stop_T 5 stop_d_5_31 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 1 [543]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_32 : List (List Nat) := [[w313,w1,w2,w221,w4,w13],[w0,w220,w1,w2,w221,w13],[w36,w0,w1,w221,w206,w13],[w36,w314,w0,w1,w221,w13],[w36,w313,w1,w2,w13,w193],[w315,w0,w1,w2,w221,w13],[w0,w316,w1,w2,w221,w13],[w36,w0,w1,w222,w221,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_32 : LevelN true stop_T 5 stop_d_5_32 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 3 [52608367663]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_33 : List (List Nat) := [[w281,w0,w1,w2,w221,w13],[w36,w317,w1,w2,w221,w13],[w36,w313,w1,w2,w221,w13],[w36,w294,w2,w13,w120,w193],[w318,w36,w1,w2,w13,w193],[w94,w173,w0,w2,w4,w193],[w319,w94,w0,w2,w4,w193],[w294,w2,w4,w13,w320,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_33 : LevelN true stop_T 5 stop_d_5_33 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_34 : List (List Nat) := [[w0,w1,w2,w237,w298,w13],[w0,w223,w1,w224,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_34 : LevelN true stop_T 5 stop_d_5_34 := levelStep_fast (nl := 53) (nx := stop_x_4) (decHints stop_P 1 [303]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16))))) ++ ((((stop_d_5_17 ++ stop_d_5_18) ++ (stop_d_5_19 ++ stop_d_5_20)) ++ ((stop_d_5_21 ++ stop_d_5_22) ++ (stop_d_5_23 ++ (stop_d_5_24 ++ stop_d_5_25)))) ++ (((stop_d_5_26 ++ stop_d_5_27) ++ (stop_d_5_28 ++ stop_d_5_29)) ++ ((stop_d_5_30 ++ stop_d_5_31) ++ (stop_d_5_32 ++ (stop_d_5_33 ++ stop_d_5_34))))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_17 stop_l_5_18) (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append (LevelN_append stop_l_5_21 stop_l_5_22) (LevelN_append stop_l_5_23 (LevelN_append stop_l_5_24 stop_l_5_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_26 stop_l_5_27) (LevelN_append stop_l_5_28 stop_l_5_29)) (LevelN_append (LevelN_append stop_l_5_30 stop_l_5_31) (LevelN_append stop_l_5_32 (LevelN_append stop_l_5_33 stop_l_5_34))))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 274 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w102,w1,w2,w46,w4,w13,w193],[w102,w1,w2,w46,w4,w193],[w1,w195,w2,w46,w4,w13,w193],[w1,w44,w2,w46,w51,w13,w193],[w36,w1,w44,w2,w46,w13,w193],[w1,w44,w2,w189,w4,w13,w193],[w1,w44,w2,w189,w4,w13],[w45,w1,w2,w4,w13,w27,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 60 [1148714726141791730,1093784211106631153,5427500949709885688,17946822434946027339,12739598891045672144,15401419832716744631,13606989465665615292,3674109440934133989,11039]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w1,w44,w2,w51,w13,w27,w193],[w36,w1,w44,w2,w13,w27,w193],[w58,w1,w44,w2,w4,w13,w193],[w1,w44,w2,w4,w13,w268,w193],[w45,w213,w1,w2,w4,w13,w193],[w213,w1,w101,w2,w4,w193],[w213,w1,w44,w2,w51,w13,w193],[w36,w213,w1,w44,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 31 [3628523907606858555,17514495636774189779,12514835918506385933,5425503775730630511,287506870335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w2,w321,w4,w13,w193],[w45,w0,w1,w2,w51,w13,w193],[w45,w36,w0,w1,w2,w13,w193],[w0,w1,w101,w2,w51,w193],[w36,w0,w1,w101,w2,w193],[w0,w1,w101,w224,w2,w4,w193],[w307,w0,w1,w101,w2,w4,w193],[w0,w1,w2,w278,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 50 [13853069139340164096,14176681698513958079,7371068102385486691,3126675834072410934,1493788660844159775,155862673593931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w1,w2,w4,w13,w216,w193],[w102,w36,w0,w1,w2,w13,w193],[w102,w0,w1,w2,w278,w4,w193],[w102,w0,w1,w217,w2,w4,w193],[w102,w0,w1,w2,w4,w216,w193],[w102,w0,w1,w2,w51,w193],[w102,w36,w0,w1,w2,w193],[w102,w0,w1,w224,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 49 [15077941515645935361,11197038019854011896,1008166098827272155,3521774514670669619,220102878435675635,17738993882352170598,28110943965348621]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w102,w307,w0,w1,w2,w4,w193],[w0,w1,w2,w239,w4,w13,w193],[w0,w1,w195,w2,w51,w13,w193],[w36,w0,w1,w195,w2,w13,w193],[w0,w1,w195,w224,w2,w4,w13],[w0,w1,w201,w2,w4,w13,w193],[w0,w1,w322,w2,w4,w13,w193],[w323,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 16 [10386498133607586847,8481]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w100,w44,w2,w46,w4,w13,w193],[w100,w44,w46,w4,w13,w193],[w45,w44,w2,w46,w4,w13,w193],[w45,w44,w46,w4,w13,w193],[w101,w44,w2,w46,w4,w13,w193],[w101,w44,w2,w46,w4,w193],[w102,w44,w2,w46,w4,w13,w193],[w102,w44,w2,w46,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 113 [15129050552237175007,3401960303752061939,17533063250710301494,3828026644010246064,17883637933316705058,4548526980952351539,8022022813710023535,3799300432788124476,13464306810118487407,17598716542025938100,4548570699639234417,4523917923432217403,10199871605942989804,897405565483835]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w195,w44,w2,w46,w4,w13,w193],[w44,w2,w46,w51,w13,w193],[w36,w44,w2,w46,w13,w193],[w44,w171,w2,w46,w4,w13,w193],[w44,w2,w46,w4,w13,w120,w193],[w147,w44,w2,w46,w4,w13,w193],[w115,w44,w2,w46,w4,w13,w193],[w44,w224,w2,w46,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 83 [15488793113603143999,340240780066701083,18027645082130167024,18099750552015277540,18086457408183025602,3508497637705691619,428743443864304959,4265295681841737836,2572152630548886075,812322900998774555,10235915]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w307,w44,w2,w46,w4,w13,w193],[w44,w2,w246,w46,w4,w13,w193],[w44,w2,w4,w13,w324,w193],[w242,w44,w2,w46,w4,w13,w193],[w242,w44,w2,w4,w13,w193],[w44,w2,w189,w46,w4,w13,w193],[w44,w2,w189,w46,w4,w13],[w44,w2,w189,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 111 [17511036241855693323,12914981520653136647,12947661946813940664,155888425710907619,17560585458720760752,1948690518483352531,1989568750431711259,3329760127513457531,16361003566422241407,1955436600196593215,800405934805298370,13457000877788176076,7347538658960655283,5184283]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w44,w2,w189,w4,w13],[w243,w44,w2,w46,w4,w13],[w244,w44,w2,w4,w13,w193],[w44,w2,w46,w4,w249,w13,w193],[w250,w44,w2,w46,w4,w13,w193],[w100,w44,w2,w4,w47,w13,w193],[w45,w44,w2,w4,w47,w13,w193],[w60,w44,w2,w47,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 113 [16086225509089751615,14191814343643774656,17848626017780641839,2302462216646130611,17544893910272394738,16081525176652467469,12804713644704658384,17343559955163230384,13602069888865653699,17526252441370341376,9166091286334980882,1962227380384654837,12628650605125632079,11074070605538062487,17329144850129042185,60685]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w101,w44,w2,w4,w47,w13,w193],[w101,w44,w2,w4,w47,w193],[w102,w44,w2,w4,w47,w193],[w195,w44,w2,w4,w47,w13,w193],[w36,w44,w2,w47,w13,w193],[w210,w44,w2,w4,w13,w193],[w44,w171,w2,w4,w47,w13,w193],[w115,w44,w2,w4,w47,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 116 [17633364112036458640,2165656059622800247,13135730821135062959,4272658162362591988,15255900510970854269,4279466208715321575,17943389297111710639,12722676203121603680,18088251163868500915,18571915505411568,16120068358706168571,1130932075121020624,652088997652914399,7921284121462570415,3759]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w44,w224,w2,w4,w47,w13,w193],[w307,w44,w2,w4,w47,w13,w193],[w64,w44,w2,w4,w13,w193],[w44,w2,w4,w260,w13,w193],[w44,w2,w4,w47,w249,w13,w193],[w100,w44,w2,w4,w13,w27,w193],[w45,w44,w2,w4,w13,w27,w193],[w101,w44,w2,w4,w27,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 85 [921281202780565648,17559537299627154747,4303183254966992855,17906309236296417024,2800218402351214743,16671924071591200,3524066154466303888,4254763313828694843,13776879921282038331,62348777272113]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w102,w44,w2,w4,w27,w193],[w195,w44,w2,w4,w13,w27,w193],[w44,w2,w51,w13,w27,w193],[w36,w44,w2,w13,w27,w193],[w58,w44,w2,w4,w13,w193],[w44,w224,w2,w4,w13,w27,w193],[w307,w44,w2,w4,w13,w27,w193],[w44,w2,w4,w13,w268,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 93 [12948059151151641403,16085504248800067267,1097681000838970096,14101261916621066054,13771459413209494456,645118567237288882,4268077618411179776,12614011582235288064,10032665625849560415,1134640992939197071,16075865772922179062,4260968314097680897,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w325,w44,w2,w4,w13,w193],[w213,w100,w44,w2,w4,w13,w193],[w45,w213,w44,w2,w4,w13,w193],[w213,w101,w44,w2,w4,w13,w193],[w213,w101,w44,w2,w4,w193],[w102,w213,w44,w2,w4,w13,w193],[w102,w213,w44,w2,w4,w193],[w213,w195,w44,w2,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 92 [3580612048875470660,1100495897658342203,17511030200845940987,12510213284296613861,134895095818532019,3720006255330574137,4316120678676496863,12948849402335616827,2552399572050849075,18401482903292862914,230035791901]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w213,w44,w2,w51,w13,w193],[w36,w213,w44,w2,w13,w193],[w213,w44,w171,w2,w4,w13,w193],[w213,w44,w2,w4,w13,w120,w193],[w147,w213,w44,w2,w4,w13,w193],[w115,w213,w44,w2,w4,w13,w193],[w100,w326,w44,w2,w4,w13,w193],[w45,w0,w100,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 63 [266750322075847755,13025975191174504222,795988353504971535,17523700433799884979,219331400841244795,17486335798211768771,369208256690859184]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w0,w100,w44,w2,w240,w13,w193],[w327,w0,w100,w44,w2,w13,w193],[w327,w0,w44,w2,w13,w193],[w0,w328,w44,w2,w4,w13,w193],[w272,w0,w44,w2,w4,w13,w193],[w0,w100,w60,w2,w4,w13,w193],[w0,w100,w101,w2,w4,w13,w193],[w0,w100,w101,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 67 [6056764258587439148,3837312306346823875,163927649108181215,15006542756937146569,11326867457782333945,5977134377389038860,13890718684164059916,2165141933337395472,6877775]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w0,w100,w44,w2,w51,w13,w193],[w36,w0,w100,w44,w2,w13,w193],[w329,w0,w44,w2,w4,w13,w193],[w0,w44,w2,w321,w4,w13,w193],[w102,w45,w0,w2,w4,w13,w193],[w102,w45,w0,w2,w4,w193],[w45,w0,w195,w2,w4,w13,w193],[w45,w0,w44,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 49 [3525152085153804428,17350808117645158031,1012437942783754097,17734953648364875756,17550259520896437378,5405602906013994872,7927599]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w45,w36,w0,w44,w2,w13,w193],[w0,w44,w2,w211,w4,w13,w193],[w330,w0,w44,w2,w4,w13,w193],[w331,w0,w44,w2,w4,w13,w193],[w102,w0,w60,w2,w4,w13,w193],[w102,w0,w60,w2,w4,w193],[w0,w60,w195,w2,w4,w13,w193],[w0,w44,w2,w273,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 56 [13542494444624756400,4278669991895638793,7187400773919456571,7763981277819778003,11022317110431202577,400]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w332,w0,w44,w2,w4,w13,w193],[w215,w0,w44,w2,w13,w193],[w277,w0,w44,w2,w4,w13,w193],[w102,w0,w101,w2,w4,w193],[w0,w101,w195,w2,w4,w13,w193],[w0,w101,w44,w2,w51,w13,w193],[w36,w0,w101,w44,w2,w13,w193],[w0,w101,w44,w2,w4,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 86 [4150525681711812643,16587071834439256886,1287931366813253537,869558922472264493,17009230413005114815,17348907761531874363,14696947681273155557,6848872180373322383,2013263019842073039,3611317968880660732,935679237433790137,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w147,w0,w101,w44,w2,w4,w193],[w250,w0,w101,w44,w2,w4,w193],[w101,w275,w44,w2,w4,w193],[w0,w101,w44,w2,w273,w4,w193],[w332,w0,w101,w44,w2,w4,w193],[w0,w101,w44,w2,w194,w193],[w215,w0,w101,w44,w2,w193],[w277,w0,w101,w44,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 94 [2157439710418489283,12901947531082923217,3513665651800290484,14524104620375929612,7769005109580468416,13536816949152779276,7367058378565866676,13656055297897193228,7359409270659817951,13790236515520360643,18185753052078534860,855266758851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w0,w101,w195,w2,w4,w193],[w0,w101,w44,w2,w51,w193],[w36,w0,w101,w44,w2,w193],[w0,w101,w44,w224,w2,w4,w193],[w307,w0,w101,w44,w2,w4,w193],[w0,w44,w2,w278,w4,w13,w193],[w0,w44,w217,w2,w4,w13,w193],[w0,w44,w2,w4,w13,w216,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 96 [17351647037927263756,14556161405616917653,14482326332100179168,5425707536998915471,12690580545311066959,12848701695946766991,2157759527863040989,3905095000245003986,17755712238185542063,10308962751669352136,2440724550514404317,990688777856999198,2238816171307687705]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w102,w0,w44,w2,w51,w13,w193],[w102,w36,w0,w44,w2,w13,w193],[w102,w0,w44,w171,w2,w4,w193],[w102,w115,w0,w44,w2,w4,w193],[w102,w0,w44,w2,w4,w249,w193],[w102,w0,w44,w2,w278,w4,w193],[w102,w0,w44,w217,w2,w4,w193],[w102,w0,w44,w2,w4,w216,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 46 [12947903766331257776,3257034011262888179,2159705556512919745,17001300851460068115,869990619761816031,3260344308942126348,12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w102,w0,w44,w2,w51,w193],[w102,w36,w0,w44,w2,w193],[w102,w0,w44,w224,w2,w4,w193],[w102,w307,w0,w44,w2,w4,w193],[w0,w44,w2,w239,w4,w13,w193],[w190,w0,w44,w2,w4,w13,w193],[w0,w195,w44,w2,w51,w13,w193],[w36,w0,w195,w44,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 70 [18428707684070931259,4270272235578274573,15532874896528957243,15798173734668758451,15242703636981310310,17522771473425501682,10384213414747517587,446383588028272551,17740205955267006283,53942857912]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w0,w195,w44,w224,w2,w4,w13],[w44,w2,w333,w4,w13,w193],[w334,w0,w44,w2,w4,w13,w193],[w0,w44,w171,w2,w51,w13,w193],[w0,w44,w2,w51,w13,w120,w193],[w147,w0,w44,w2,w51,w13,w193],[w115,w0,w44,w2,w51,w13,w193],[w0,w44,w224,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 42 [2954966517748273948,17359392095566279602,2157290161905327010,5476833774931008435,3231466551308959]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w307,w0,w44,w2,w51,w13,w193],[w0,w44,w2,w51,w249,w13,w193],[w250,w0,w44,w2,w51,w13,w193],[w287,w44,w2,w4,w13,w193],[w0,w44,w2,w221,w4,w13,w193],[w0,w44,w2,w221,w4,w13],[w36,w287,w44,w2,w13,w193],[w36,w0,w44,w2,w13,w288,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 76 [10377493864585827056,459529039102849538,3904824525810370825,13365388998585056123,17346056445240082576,17600594283376253257,3465877345309]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w36,w0,w44,w2,w335,w13,w193],[w36,w0,w44,w2,w13,w289],[w36,w0,w44,w2,w221,w13,w193],[w36,w0,w44,w2,w221,w13],[w36,w0,w44,w171,w2,w13,w193],[w36,w0,w44,w2,w13,w120,w193],[w147,w36,w0,w44,w2,w13,w193],[w36,w115,w0,w44,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 62 [11045624240142153219,16191297412068512969,3661197858954065504,14933078071175526809,2158916702335464244,12695717234695144372,23024]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w36,w0,w44,w224,w2,w13,w193],[w36,w307,w0,w44,w2,w13,w193],[w36,w0,w44,w2,w249,w13,w193],[w250,w36,w0,w44,w2,w13,w193],[w44,w2,w280,w4,w13,w193],[w192,w0,w44,w2,w4,w13,w193],[w192,w0,w2,w4,w13,w193],[w170,w0,w44,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 66 [8013856688787358540,281741209708479236,910868354484974112,6848862646379170316,17852141012525971632,3461467568588578588,7024614279990]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w336,w0,w44,w2,w4,w13,w193],[w0,w44,w171,w2,w4,w120,w193],[w0,w201,w44,w2,w4,w13,w193],[w0,w201,w2,w4,w13,w193],[w0,w44,w2,w4,w249,w120,w193],[w0,w44,w2,w4,w13,w320,w193],[w282,w44,w2,w4,w13,w193],[w0,w322,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 55 [1802088766768586546,8169322690603387916,6133331837838630459,8633238836821822476,4932064267193438687,3503575347427475490,49474]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w0,w44,w2,w4,w13,w271,w193],[w147,w115,w0,w44,w2,w4,w193],[w283,w44,w2,w4,w13,w193],[w0,w337,w44,w2,w4,w13,w193],[w0,w44,w2,w237,w4,w13,w193],[w0,w44,w2,w237,w4,w13],[w250,w115,w0,w44,w2,w4,w193],[w44,w224,w2,w284,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 46 [39190188814614322,870359222350744354,12853134766823672626,12297288443328592056,2355881367485624799,10237855]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w44,w2,w284,w4,w13,w193],[w323,w0,w44,w2,w4,w13,w193],[w0,w44,w224,w2,w298,w13,w193],[w299,w0,w44,w224,w2,w13,w193],[w299,w0,w44,w2,w13,w193],[w307,w0,w44,w224,w2,w4,w13],[w250,w0,w44,w224,w2,w4,w13],[w0,w338,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 52 [49736438314558276,14135888405647831984,11083089511313340912,1011956088254861321,13351571999846]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w44,w2,w4,w339,w13,w193],[w0,w44,w2,w4,w180,w13,w193],[w181,w0,w44,w2,w4,w13,w193],[w340,w0,w44,w2,w4,w13,w193],[w250,w0,w44,w2,w31,w4,w193],[w44,w2,w4,w341,w13,w193],[w0,w44,w2,w4,w342,w13,w193],[w304,w0,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 54 [4252005750559454788,10494827432869858082,15638296998007603760,266757807996739071,875220660583728]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w44,w2,w4,w13,w285,w193],[w343,w0,w44,w2,w4,w13,w193],[w0,w44,w2,w4,w13,w255,w193],[w203,w0,w44,w2,w4,w13,w193],[w0,w344,w44,w2,w4,w13,w193],[w0,w44,w2,w257,w4,w13,w193],[w0,w44,w204,w2,w4,w13,w193],[w334,w49,w0,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 45 [12835268503727457331,3959287903776154545,13917326764400218147,2157619986543314416,1872069]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w49,w0,w2,w51,w13,w120,w193],[w307,w49,w0,w2,w51,w13,w193],[w250,w49,w0,w2,w51,w13,w193],[w49,w0,w2,w221,w4,w13,w193],[w49,w0,w2,w221,w4,w13],[w36,w49,w0,w2,w13,w288,w193],[w36,w49,w0,w2,w13,w289],[w36,w49,w0,w2,w221,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 20 [808318483069325131,834867142094532787,78]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w36,w49,w0,w2,w221,w13],[w36,w49,w0,w2,w13,w120,w193],[w36,w307,w49,w0,w2,w13,w193],[w250,w36,w49,w0,w2,w13,w193],[w0,w302,w2,w4,w13,w193],[w49,w0,w2,w4,w13,w320,w193],[w49,w0,w2,w4,w13,w271,w193],[w299,w49,w0,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 18 [16509631881154705331,7136799018549169937,9]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w250,w49,w0,w224,w2,w4,w13],[w49,w0,w2,w4,w342,w13,w193],[w49,w0,w2,w257,w4,w13,w193],[w1,w2,w46,w4,w13,w118,w193],[w1,w2,w46,w51,w13,w27,w193],[w36,w1,w2,w46,w13,w27,w193],[w1,w2,w46,w4,w13,w268,w193],[w213,w1,w2,w46,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 9 [21485904871490443]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w36,w213,w1,w2,w46,w13,w193],[w0,w1,w188,w2,w189,w4,w13],[w0,w1,w171,w46,w51,w13,w193],[w115,w0,w1,w46,w51,w13,w193],[w0,w1,w2,w189,w46,w51,w13],[w0,w1,w2,w189,w51,w13,w193],[w0,w1,w2,w189,w51,w13],[w243,w0,w1,w2,w46,w51,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 31 [939175388393829131,15042854858887331407,5655311605290437376,17851089739486072589,52604638749]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w244,w0,w1,w2,w51,w13,w193],[w0,w1,w2,w221,w46,w4,w13],[w36,w0,w1,w2,w189,w4,w13],[w36,w287,w1,w2,w46,w13,w193],[w36,w0,w1,w2,w46,w13,w289],[w36,w0,w1,w2,w221,w46,w13],[w36,w0,w1,w2,w13,w324,w193],[w242,w36,w0,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 27 [4012899731833433979,11389569327377510267,7976731463708770547,3555769551]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w36,w0,w1,w2,w189,w46,w13],[w36,w0,w1,w2,w189,w13,w193],[w36,w0,w1,w2,w189,w13],[w243,w36,w0,w1,w2,w46,w13],[w244,w36,w0,w1,w2,w13,w193],[w170,w0,w1,w2,w46,w13,w193],[w0,w1,w171,w2,w189,w4,w13],[w0,w1,w2,w189,w4,w13,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 42 [1103101185536835807,5052472812048710411,16428303714802004143,68399453086625807,8888930272362487603,4578460296908885339,24642959295]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w147,w0,w1,w2,w189,w4,w13],[w0,w1,w2,w237,w46,w4,w13],[w242,w115,w0,w1,w2,w4,w193],[w115,w0,w1,w2,w189,w4,w13],[w299,w0,w1,w2,w46,w13,w193],[w0,w1,w2,w345,w189,w4,w13],[w243,w0,w1,w2,w345,w4,w13],[w303,w0,w1,w2,w46,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 19 [13236746854416310139,14935616101942244848,778506116487814971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w0,w1,w2,w246,w189,w4,w13],[w0,w1,w2,w4,w13,w247,w193],[w0,w1,w2,w4,w13,w247],[w242,w0,w1,w2,w189,w4,w13],[w243,w242,w0,w1,w2,w4,w13],[w0,w1,w2,w4,w13,w248,w193],[w205,w0,w1,w2,w46,w13,w193],[w0,w1,w2,w189,w46,w197,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 23 [6907668318890864767,9209009887201155893,6552942650770532337,14745103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w205,w0,w1,w2,w189,w46,w13],[w0,w1,w2,w189,w197,w13,w193],[w205,w0,w1,w2,w189,w13,w193],[w0,w1,w2,w189,w346,w4,w13],[w0,w1,w2,w189,w4,w249,w13],[w250,w0,w1,w2,w189,w4,w13],[w0,w1,w2,w347,w189,w4,w13],[w0,w1,w2,w189,w197,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 36 [12397829853983469747,14950655473428400907,14950596506739138431,8934031098921069054,13447468076175855454,231]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w205,w0,w1,w2,w189,w4,w13],[w205,w0,w1,w2,w189,w13],[w0,w1,w2,w251,w189,w4,w13],[w0,w1,w2,w189,w4,w13,w252],[w253,w0,w1,w2,w189,w4,w13],[w254,w0,w1,w2,w189,w4,w13],[w0,w1,w2,w189,w31,w4,w13],[w0,w1,w46,w4,w342,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 36 [12822728332281362355,821612082992566495,17851378007993864415,8875765831126973436,17851250635465018715,158531932209017869]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w304,w0,w1,w46,w4,w13,w193],[w0,w1,w46,w4,w13,w255,w193],[w203,w0,w1,w46,w4,w13,w193],[w256,w0,w1,w2,w4,w13,w193],[w0,w1,w257,w46,w4,w13,w193],[w0,w1,w204,w46,w4,w13,w193],[w0,w119,w1,w2,w306,w13,w193],[w115,w0,w1,w2,w306,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 15 [17941483842495835379,15880219117520183127,466416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w0,w1,w2,w306,w249,w13,w193],[w0,w348,w1,w2,w13,w118,w193],[w0,w348,w1,w2,w13,w120,w193],[w250,w0,w348,w1,w2,w13,w193],[w36,w0,w1,w2,w13,w118,w193],[w0,w1,w2,w4,w249,w118,w193],[w0,w1,w2,w4,w13,w349,w193],[w115,w3,w0,w1,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 7 [3605751141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w3,w0,w1,w2,w221,w4,w13],[w36,w3,w0,w1,w2,w221,w13],[w3,w0,w1,w2,w237,w4,w13],[w3,w0,w1,w4,w342,w13,w193],[w0,w1,w2,w4,w13,w350,w193],[w3,w0,w1,w4,w13,w255,w193],[w3,w0,w1,w257,w4,w13,w193],[w64,w36,w0,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 8 [17490057937437571451,165]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w36,w0,w1,w2,w260,w13,w193],[w0,w1,w2,w261,w4,w13,w193],[w262,w0,w1,w2,w4,w13,w193],[w64,w0,w1,w171,w2,w4,w193],[w0,w1,w263,w2,w4,w13,w193],[w0,w1,w2,w237,w4,w47,w13],[w264,w0,w1,w2,w4,w13,w193],[w0,w1,w224,w2,w4,w260,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 21 [17951552305796644717,18365924491738709978,34635024497834474]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w0,w1,w2,w265,w4,w13,w193],[w0,w1,w2,w4,w13,w266,w193],[w64,w0,w1,w2,w4,w249,w193],[w267,w0,w1,w2,w4,w13,w193],[w18,w1,w2,w4,w13,w268,w193],[w58,w0,w1,w2,w51,w13,w193],[w0,w1,w2,w51,w13,w268,w193],[w0,w1,w2,w221,w4,w13,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 11 [17869860937022573695,851432944]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w36,w0,w1,w2,w13,w351,w193],[w36,w0,w1,w2,w352,w13,w193],[w36,w0,w1,w2,w13,w27,w289],[w36,w0,w1,w2,w221,w13,w27],[w36,w58,w0,w1,w2,w13,w193],[w36,w0,w1,w2,w13,w268,w193],[w325,w36,w0,w1,w2,w13,w193],[w0,w1,w2,w269,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 14 [10306755146510904115,4119764344305]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w299,w0,w1,w2,w13,w27,w193],[w0,w1,w224,w2,w4,w13,w268],[w0,w1,w2,w4,w13,w212,w193],[w0,w1,w2,w270,w4,w13,w193],[w213,w1,w2,w353,w4,w13,w193],[w0,w1,w2,w353,w51,w13,w193],[w36,w0,w1,w2,w353,w13,w193],[w0,w1,w2,w354,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 12 [8174560127688845555,1948176959468735]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w0,w355,w1,w2,w51,w13,w193],[w36,w0,w355,w1,w2,w13,w193],[w0,w355,w1,w224,w2,w4,w13],[w29,w213,w1,w2,w51,w13,w193],[w36,w29,w213,w1,w2,w13,w193],[w213,w0,w1,w2,w221,w4,w13],[w36,w356,w0,w1,w2,w13,w193],[w36,w213,w0,w1,w2,w221,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 11 [3461914284108330186]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w170,w213,w0,w1,w2,w13,w193],[w213,w0,w1,w2,w4,w13,w271],[w213,w0,w1,w2,w237,w4,w13],[w0,w1,w2,w4,w13,w357,w193],[w250,w0,w1,w2,w358,w4,w13],[w0,w148,w1,w2,w51,w13,w193],[w36,w0,w148,w1,w2,w13,w193],[w0,w1,w150,w2,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 12 [12709399056362356515,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w250,w0,w1,w150,w2,w13,w193],[w36,w0,w1,w2,w13,w151,w193],[w0,w1,w2,w4,w13,w359,w193],[w0,w1,w2,w360,w4,w13,w193],[w0,w1,w2,w361,w4,w13,w193],[w0,w1,w2,w4,w13,w362,w193],[w0,w85,w1,w2,w51,w13,w193],[w36,w0,w85,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 7 [101562646]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w0,w1,w2,w86,w51,w13,w193],[w36,w0,w1,w2,w86,w13,w193],[w0,w1,w2,w363,w4,w13,w193],[w0,w1,w364,w2,w51,w13,w193],[w36,w0,w1,w364,w2,w13,w193],[w0,w1,w364,w224,w2,w4,w13],[w0,w365,w1,w2,w51,w13,w193],[w36,w0,w365,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 7 [1624970971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w0,w1,w2,w366,w51,w13,w193],[w36,w0,w1,w2,w366,w13,w193],[w36,w0,w1,w366,w13,w193],[w1,w367,w2,w4,w13,w193],[w36,w0,w368,w1,w13,w193],[w36,w0,w1,w2,w13,w369,w193],[w370,w0,w1,w2,w4,w13,w193],[w371,w0,w1,w2,w4,w13,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 35 [3842470230003965958,16635001097482735443,20750422958761297]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w0,w1,w2,w279,w4,w13,w193],[w36,w0,w1,w2,w13,w120,w193],[w372,w0,w1,w2,w4,w13,w193],[w36,w236,w0,w2,w13,w193],[w236,w0,w171,w2,w4,w13,w193],[w115,w236,w0,w2,w4,w13,w193],[w236,w0,w224,w2,w4,w13,w193],[w307,w236,w0,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 29 [12683461148311429327,6919131077470611049,6607570148704]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w236,w0,w2,w4,w249,w13,w193],[w0,w1,w2,w221,w51,w13,w193],[w0,w1,w2,w221,w51,w13],[w36,w0,w1,w224,w51,w13,w193],[w36,w307,w0,w1,w51,w13,w193],[w235,w36,w0,w1,w2,w13,w193],[w36,w0,w1,w2,w373,w13,w193],[w1,w2,w280,w4,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 26 [12732609490272247648,3110748420775798704,6582376535633452043,43]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w0,w2,w167,w4,w51,w13,w193],[w281,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w237,w4,w51,w13],[w235,w115,w0,w1,w2,w4,w193],[w0,w1,w2,w4,w13,w374,w193],[w235,w0,w1,w2,w4,w249,w193],[w309,w0,w1,w2,w4,w13,w193],[w227,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 48 [8205419916321460726,12702154209741480626,2163248574390984530,9736205922647269180,12042062315549482812,18301876560702279344,4322676347807429087]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w307,w0,w375,w2,w51,w13,w193],[w236,w0,w171,w2,w51,w13,w193],[w115,w236,w0,w2,w51,w13,w193],[w236,w0,w224,w2,w51,w13,w193],[w307,w236,w0,w2,w51,w13,w193],[w235,w236,w0,w2,w13,w193],[w236,w0,w2,w51,w249,w13,w193],[w0,w1,w2,w280,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 33 [17349869064964239839,8205309365955122973,17632912512917118462,11169009861877196045,8050730359408521695,20362684663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w1,w2,w280,w51,w13,w193],[w0,w2,w167,w51,w13,w193],[w281,w0,w1,w2,w51,w13,w193],[w281,w0,w1,w2,w13,w193],[w376,w0,w1,w2,w51,w13,w193],[w173,w0,w2,w51,w13,w193],[w0,w1,w2,w51,w249,w120,w193],[w0,w1,w2,w51,w13,w320,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 35 [6751658658187533471,15500814931694826854,5428349993654689269,14297167114556006363,963]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w0,w282,w1,w2,w51,w13,w193],[w0,w283,w1,w2,w51,w13,w193],[w0,w1,w2,w237,w51,w13,w193],[w0,w1,w2,w237,w51,w13],[w115,w0,w1,w224,w51,w13,w193],[w115,w307,w0,w1,w51,w13,w193],[w235,w115,w0,w1,w2,w51,w193],[w250,w115,w0,w1,w2,w51,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 17 [2158283887100948639,17637927786430278631,5545934410708110470,2159]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w0,w1,w2,w284,w51,w13,w193],[w308,w0,w1,w2,w51,w13,w193],[w250,w0,w1,w224,w2,w51,w13],[w307,w0,w1,w2,w373,w51,w13],[w0,w1,w2,w51,w13,w374,w193],[w235,w0,w1,w2,w51,w249,w193],[w0,w1,w2,w51,w13,w285,w193],[w0,w1,w2,w51,w13,w255,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 16 [794918274399187055,17331810457503087739,45182838]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w309,w0,w1,w2,w51,w13,w193],[w0,w377,w1,w2,w51,w13,w193],[w0,w1,w2,w257,w51,w13,w193],[w0,w1,w2,w4,w249,w92,w193],[w0,w1,w2,w4,w13,w378,w193],[w163,w0,w1,w2,w237,w4,w13],[w0,w1,w2,w4,w13,w379,w193],[w0,w286,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 8 [11474112505948847007,547]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w0,w1,w224,w2,w221,w4,w13],[w250,w0,w1,w2,w221,w4,w13],[w0,w1,w2,w221,w380,w4,w13],[w356,w0,w1,w2,w221,w4,w13],[w0,w1,w2,w221,w381,w4,w13],[w0,w1,w2,w221,w4,w13,w120],[w147,w0,w1,w2,w221,w4,w13],[w0,w1,w2,w221,w4,w13,w382]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 18 [14486808111303334267,485430114326772587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_62 : List (List Nat) := [[w383,w0,w1,w2,w221,w4,w13],[w384,w36,w0,w1,w224,w2,w13],[w36,w0,w1,w2,w13,w385,w193],[w0,w287,w1,w2,w13,w288,w193],[w0,w287,w1,w2,w13,w289],[w290,w36,w0,w1,w2,w13,w193],[w36,w0,w286,w1,w2,w13,w193],[w0,w1,w386,w2,w13,w288,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 31 [6969760395253750139,12875985627950834847,16135105873912590512,66148634971800641]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_63 : List (List Nat) := [[w36,w0,w1,w2,w288,w120,w193],[w383,w36,w0,w1,w2,w13,w193],[w36,w0,w1,w2,w387,w13,w193],[w36,w1,w2,w387,w13,w193],[w36,w0,w2,w388,w13,w193],[w36,w0,w1,w2,w335,w120,w193],[w36,w389,w0,w1,w2,w13,w193],[w36,w0,w1,w2,w13,w120,w289]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 19 [3683429082670523184,118485772582326]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_64 : List (List Nat) := [[w36,w0,w1,w2,w380,w13,w193],[w36,w292,w0,w1,w2,w221,w13],[w36,w0,w1,w224,w2,w221,w13],[w36,w307,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w13,w382,w193],[w250,w36,w0,w1,w2,w221,w13],[w36,w114,w0,w1,w2,w221,w13],[w42,w36,w0,w1,w2,w221,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 25 [13267036907945982219,6666750159908274655,18003695239411392256,1072833099135005]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_65 : List (List Nat) := [[w36,w293,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w221,w380,w13],[w390,w36,w0,w1,w2,w221,w13],[w36,w356,w0,w1,w2,w221,w13],[w28,w36,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w221,w381,w13],[w391,w36,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w221,w13,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_65 : LevelN true stop_T 6 stop_d_6_65 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 24 [2157384611635298783,7136810938202902472,13575468517007151036,441420]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_66 : List (List Nat) := [[w147,w36,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w221,w13,w382],[w383,w36,w0,w1,w2,w221,w13],[w36,w0,w1,w2,w280,w13,w193],[w36,w1,w2,w280,w13,w193],[w36,w0,w2,w167,w13,w193],[w36,w376,w0,w1,w2,w13,w193],[w36,w0,w172,w2,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_66 : LevelN true stop_T 6 stop_d_6_66 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 26 [14092290076708016607,12877246999518093163,6122339362343183154,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_67 : List (List Nat) := [[w36,w173,w0,w2,w13,w120,w193],[w36,w173,w0,w2,w13,w193],[w36,w0,w1,w2,w249,w120,w193],[w250,w36,w0,w1,w2,w120,w193],[w36,w0,w1,w2,w13,w320,w193],[w392,w36,w0,w1,w2,w13,w193],[w36,w281,w0,w1,w2,w13,w193],[w36,w0,w282,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_67 : LevelN true stop_T 6 stop_d_6_67 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 19 [5827388907748964075,7976316805434794681,48]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_68 : List (List Nat) := [[w36,w0,w283,w1,w2,w13,w193],[w36,w0,w1,w2,w237,w13,w193],[w36,w0,w1,w2,w237,w13],[w250,w36,w115,w0,w1,w2,w193],[w36,w0,w1,w2,w393,w13,w193],[w36,w0,w1,w2,w284,w13,w193],[w36,w0,w1,w2,w13,w394,w193],[w250,w36,w0,w1,w224,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_68 : LevelN true stop_T 6 stop_d_6_68 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 20 [12907133955982213811,1096915592860792000,2083221168]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_69 : List (List Nat) := [[w36,w0,w1,w2,w13,w285,w193],[w36,w0,w1,w2,w13,w255,w193],[w36,w0,w1,w13,w255,w193],[w203,w36,w0,w1,w13,w193],[w36,w315,w0,w1,w2,w13,w193],[w36,w0,w377,w1,w2,w13,w193],[w36,w0,w1,w2,w257,w13,w193],[w2,w280,w310,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_69 : LevelN true stop_T 6 stop_d_6_69 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 35 [3121873287558377475,11469308517671447381,3654965142708412173,14417596371476363]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_70 : List (List Nat) := [[w384,w1,w2,w280,w4,w13,w193],[w384,w0,w2,w167,w4,w13,w193],[w173,w0,w171,w2,w4,w120,w193],[w94,w0,w1,w2,w4,w120,w193],[w94,w0,w1,w2,w4,w193],[w0,w1,w2,w395,w4,w13,w193],[w294,w2,w4,w13,w120,w193],[w0,w172,w2,w4,w13,w320,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_70 : LevelN true stop_T 6 stop_d_6_70 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 31 [16354700960370482847,3725519569157854549,16410852120960782139,17562190525295212212,249]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_71 : List (List Nat) := [[w173,w0,w2,w4,w249,w120,w193],[w173,w0,w2,w4,w13,w320,w193],[w0,w312,w2,w4,w13,w193],[w173,w0,w224,w2,w4,w13,w193],[w307,w173,w0,w2,w4,w13,w193],[w299,w0,w1,w2,w13,w120,w193],[w250,w0,w1,w224,w2,w4,w120],[w0,w1,w224,w2,w237,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_71 : LevelN true stop_T 6 stop_d_6_71 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 11 [18070225779488317201,11108]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_72 : List (List Nat) := [[w384,w0,w1,w2,w237,w4,w13],[w297,w0,w1,w2,w237,w4,w13],[w396,w0,w1,w2,w237,w4,w13],[w115,w0,w1,w2,w298,w13,w193],[w250,w115,w0,w1,w224,w2,w4],[w397,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w284,w298,w13,w193],[w299,w0,w1,w2,w284,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_72 : LevelN true stop_T 6 stop_d_6_72 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 11 [8007670957910334969,10579439230856]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_73 : List (List Nat) := [[w398,w0,w224,w2,w4,w13,w193],[w299,w0,w1,w2,w298,w13,w193],[w398,w0,w224,w2,w298,w13,w193],[w399,w0,w1,w2,w298,w13,w193],[w250,w0,w1,w224,w2,w298,w13],[w384,w299,w0,w1,w224,w2,w13],[w299,w0,w1,w224,w2,w221,w13],[w299,w292,w0,w1,w224,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_73 : LevelN true stop_T 6 stop_d_6_73 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 14 [13359073215618841440,172595939450359]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_74 : List (List Nat) := [[w299,w0,w1,w2,w13,w394,w193],[w250,w299,w0,w1,w224,w2,w13],[w400,w0,w224,w2,w4,w13,w193],[w250,w0,w1,w224,w2,w4,w394],[w250,w399,w0,w1,w224,w2,w4],[w340,w0,w1,w224,w2,w4,w13],[w250,w0,w1,w224,w2,w31,w4],[w0,w1,w224,w2,w381,w4,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_74 : LevelN true stop_T 6 stop_d_6_74 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 8 [136118630296421]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_75 : List (List Nat) := [[w0,w1,w224,w2,w4,w13,w385],[w0,w1,w224,w2,w257,w4,w13],[w0,w1,w2,w4,w401,w13,w193],[w0,w1,w2,w402,w4,w13,w193],[w0,w1,w2,w402,w4,w13],[w301,w0,w1,w2,w4,w13,w193],[w403,w0,w1,w2,w4,w13,w193],[w1,w2,w404,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_75 : LevelN true stop_T 6 stop_d_6_75 := levelStep_fast (nl := 274) (nx := stop_x_5) (decHints stop_P 17 [12876046116549943244,13093462994671497911,12]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18))))) ++ ((((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ (stop_d_6_26 ++ stop_d_6_27)))) ++ (((stop_d_6_28 ++ stop_d_6_29) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32))) ++ ((stop_d_6_33 ++ stop_d_6_34) ++ (stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37)))))) ++ (((((stop_d_6_38 ++ stop_d_6_39) ++ (stop_d_6_40 ++ stop_d_6_41)) ++ ((stop_d_6_42 ++ stop_d_6_43) ++ (stop_d_6_44 ++ (stop_d_6_45 ++ stop_d_6_46)))) ++ (((stop_d_6_47 ++ stop_d_6_48) ++ (stop_d_6_49 ++ (stop_d_6_50 ++ stop_d_6_51))) ++ ((stop_d_6_52 ++ stop_d_6_53) ++ (stop_d_6_54 ++ (stop_d_6_55 ++ stop_d_6_56))))) ++ ((((stop_d_6_57 ++ stop_d_6_58) ++ (stop_d_6_59 ++ stop_d_6_60)) ++ ((stop_d_6_61 ++ stop_d_6_62) ++ (stop_d_6_63 ++ (stop_d_6_64 ++ stop_d_6_65)))) ++ (((stop_d_6_66 ++ stop_d_6_67) ++ (stop_d_6_68 ++ (stop_d_6_69 ++ stop_d_6_70))) ++ ((stop_d_6_71 ++ stop_d_6_72) ++ (stop_d_6_73 ++ (stop_d_6_74 ++ stop_d_6_75)))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 (LevelN_append stop_l_6_26 stop_l_6_27)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_28 stop_l_6_29) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32))) (LevelN_append (LevelN_append stop_l_6_33 stop_l_6_34) (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_38 stop_l_6_39) (LevelN_append stop_l_6_40 stop_l_6_41)) (LevelN_append (LevelN_append stop_l_6_42 stop_l_6_43) (LevelN_append stop_l_6_44 (LevelN_append stop_l_6_45 stop_l_6_46)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_47 stop_l_6_48) (LevelN_append stop_l_6_49 (LevelN_append stop_l_6_50 stop_l_6_51))) (LevelN_append (LevelN_append stop_l_6_52 stop_l_6_53) (LevelN_append stop_l_6_54 (LevelN_append stop_l_6_55 stop_l_6_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_57 stop_l_6_58) (LevelN_append stop_l_6_59 stop_l_6_60)) (LevelN_append (LevelN_append stop_l_6_61 stop_l_6_62) (LevelN_append stop_l_6_63 (LevelN_append stop_l_6_64 stop_l_6_65)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_66 stop_l_6_67) (LevelN_append stop_l_6_68 (LevelN_append stop_l_6_69 stop_l_6_70))) (LevelN_append (LevelN_append stop_l_6_71 stop_l_6_72) (LevelN_append stop_l_6_73 (LevelN_append stop_l_6_74 stop_l_6_75)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 608 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w44,w2,w46,w4,w13,w193],[w1,w44,w2,w4,w13,w27,w193],[w213,w1,w44,w2,w4,w13,w193],[w0,w1,w100,w2,w4,w13,w193],[w45,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 240 [12975142170535595810,17802500641746334773,17415902509355437840,6072457932821303056,1085922830156095759,12682613408811512353,6582859657429873909,13416226981114768162,13309327960834352051,3110653590712201654,17383793718848764523,6580588224880532417,12990778538545165379,17451200228327687601,17451219873227222944,18018653742440787872,4609146214229479377,7058881700403519730,17619474016576356849,2252382865419728260,1449899728750711076,6518866698529954065,17447530052351019912,10217110272386077872,3428639337002136312,2169345040014349556,2005380119984911]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w101,w2,w4,w193],[w102,w0,w1,w2,w4,w13,w193],[w102,w0,w1,w2,w4,w193],[w0,w1,w195,w2,w4,w13,w193],[w0,w1,w44,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 268 [18179678195839259361,18186859889828021007,16223077532699783951,13970620615285086673,13135710709745764016,13271909531308970182,8007309623829938020,17015198910653969995,8150301514992938868,3265382477112557448,13915787228304295183,13219953040982679246,17039607606808034662,920687944667311374,17350347114294373743,15640809034930643380,17498223143906398450,17010636881501564240,17816068422736111073,1429397453715377604,1953466102296356367,1589595782254960932,6757720858465211919,10660072070856740873,17631746795409362255,13836798582523429072,10149860245916667320,16284371781124132059,15842400097845502171,15802088768266452891,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w36,w0,w1,w44,w2,w13,w193],[w0,w1,w44,w2,w4,w13,w120,w193],[w147,w0,w1,w44,w2,w4,w13,w193],[w0,w1,w44,w224,w2,w4,w13,w193],[w307,w0,w1,w44,w2,w4,w13,w193],[w250,w0,w1,w44,w2,w4,w13,w193],[w44,w2,w46,w4,w13,w193],[w44,w2,w4,w47,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 262 [6946239928005650790,2304491670699995056,7977822176810090428,2262320726573758187,8355654391846581863,4702421417540883446,1243656601890420401,8552370108120371572,16497056250887035869,6567946817425614577,18383673660383445268,2282218301373657746,4590280463984064186,17379162277364843324,1959170558871794643,4545806636849242659,16263728839645929983,6193302653326535409,6554055943847932847,3917914800886855343,16076473002852626480,16123132397910621632,17311841563240881927,1005349257909050637,3316855873036320061,4268101779481036639,3085211405828749407,491702450578907170,11164951838565314350,3894587]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w44,w2,w4,w13,w27,w193],[w213,w44,w2,w4,w13,w193],[w0,w100,w44,w2,w4,w13,w193],[w45,w0,w44,w2,w4,w13,w193],[w0,w60,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 285 [3459679105081856223,4841898323776075770,17308207726139292475,13311016776062939306,1988334491881133555,12683174743117553435,12804782821276135427,4278203159176280243,13141276872681775556,13110852675081199664,3732063170113708555,18365924727058002688,6846348968351351786,17356846564865733388,13842942666555062261,9579790547562667009,9582586552766439234,5759274858620653043,10453159277850756344,17356761848233329087,1350829323409061803,4319390820952249585,4767428679908364049,10378845582291913487,1106743947981465466,1005310952955179803,10734699135094050812,17622366487028497583,2635776769947726309,3674499143762976,2159933546893946883,17420426543428604336,17694394515316576107,2417540987]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w101,w44,w2,w4,w13,w193],[w0,w101,w44,w2,w4,w193],[w102,w0,w44,w2,w4,w13,w193],[w102,w0,w44,w2,w4,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 259 [1365045069684558402,18032345902694134543,12623857147081391223,2984897744445869,16076756247924301722,10309390053689324305,12218190998793588502,11609711232310668246,11320311203991647228,17537915249129111489,14065022862967909645,1287761291227397951,13680805193117987020,1913762304041754102,18146724816821818303,2440724627333128733,13649238743855061716,2159223289404465723,1246653004478543714,17650148458233971143,16203735073788507407,16203758990267757265,1235387150220103454,2440801296892016881,10200039757150829932,5697861458198590167,17446365299625364498,3593604827602736086,5832968830415137808,17498262407826240355,1481435919565378384,15074074882581036017,13802843683646521187,64372079]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w195,w44,w2,w4,w13,w193],[w0,w44,w188,w2,w4,w13,w193],[w0,w44,w2,w51,w13,w193],[w36,w0,w44,w2,w4,w13,w193],[w36,w0,w44,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 266 [17393170458154901954,2025377322764278533,16129062747268825884,12177898533353682225,10309174946660686455,16785143486383994102,2319230182394806735,459755920959733808,2025663589215350928,17296285513804362207,10359956863125610706,16102888614751763890,18280447199424655905,17338594342667570188,17637434723291799321,2638911796617273401,437291305039683337,10439847075780595856,2162678229183578591,10378879605958248287,12684679759879080294,10376409445365787903,16111010890636039119,18424485543060241217,18088848619611336725,2160742637508735227,2440820115619313184,6969013620621217635,13244921527678727583,10155811448201343152]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w44,w171,w2,w4,w13,w193],[w0,w44,w2,w4,w13,w120,w193],[w147,w0,w44,w2,w4,w13,w193],[w115,w0,w44,w2,w4,w13,w193],[w0,w44,w224,w2,w4,w13,w193],[w307,w0,w44,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 279 [3036923544688205707,17922823164556735475,5899616907444230871,11096881124605491735,718833335189284767,2260097461343090079,4261917330224593778,8886129262372321074,3959120468956172767,346862566660264415,2025745849282000748,17372391935806748455,8418589998584801980,141513064407899255,6849401920909918815,11920881183809829263,2157534432566506402,11592760129011415622,18379061875027829215,17868236755402984245,8046360165638872570,18288892537007110821,13150259424190902953,2025665578548303857,2158387363595623775,4450345820475187,18048084667585552863,8002364910836063334,2507649701009404358,2157528507702262979,8045534018367396871,15050778351173218758,2440700430106620346,16268813724463135733,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w44,w2,w31,w4,w13,w193],[w0,w44,w2,w346,w4,w13,w193],[w0,w44,w2,w4,w249,w13,w193],[w250,w0,w44,w2,w4,w13,w193],[w49,w0,w188,w2,w4,w13,w193],[w49,w0,w2,w51,w13,w193],[w36,w49,w0,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 278 [2315256887026778976,17971075660504084480,21832536151762717,346782058428505232,2159759709825342970,7030611612419621479,686550416801896033,126629263093334473,2430166004525584155,13959525087229108131,2440847262192083393,2160445651602581245,6980474490378320583,3612935964573417934,9039251193141261115,14989351139969757663,1007151667975668164,1287778925543103452,7052524829986299770,436317718948213199,8357276832084669492,142794962974899,4470038928018148355,10109328044667407435,960328260268310240,11460831179654799117,3472277512345348940,2158080857220549431,1058362063212109640,3099536216949534]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w36,w49,w0,w2,w13,w193],[w49,w0,w2,w4,w13,w120,w193],[w147,w49,w0,w2,w4,w13,w193],[w49,w0,w224,w2,w4,w13,w193],[w307,w49,w0,w2,w4,w13,w193],[w49,w0,w2,w346,w4,w13,w193],[w250,w49,w0,w2,w4,w13,w193],[w3,w1,w2,w46,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 261 [2158101699429932779,16072088063558415208,17004444283888859265,12752804022361721710,12114109031345355535,2285609730484548085,5136177014116495539,8012522590842608967,220266782347763191,8120198620738186243,8325901319408124404,12733778370093084672,8697953638506044912,15113469971282122933,373993072179225389,6392710895832610048,13238248688714470683,2536176259111132657,13081680982317402891,818390555195199185,17510560724404275995,10031539519602632989,2536168301072003552,795782550067420663,9358420591014517643,10049414994738506620,5716547742361918219,13092440984068601173,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w1,w2,w46,w4,w13,w27,w193],[w213,w1,w2,w46,w4,w13,w193],[w0,w1,w188,w2,w46,w4,w13,w193],[w0,w1,w2,w46,w51,w13,w193],[w36,w0,w1,w2,w46,w4,w13,w193],[w36,w0,w1,w2,w46,w13,w193],[w0,w1,w171,w2,w46,w4,w13,w193],[w0,w1,w2,w46,w4,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 190 [10511157511465163611,3106106653304809973,11919774064504888107,17417028971066973019,13266347011788027152,18010504106421134769,17797117148807607887,2161640101187534703,373250318138395561,13024303471222714373,13339082632672949437,11185848563334418911,16134460114942770331,16103829973906018193,11664071384201802145,16094803068721336370,6493627408276501665,13812926204765184479,18157363565366934287,12731869690342585935,2157990176842456562,16072144333123477402,13780973206988962977,18348191577086581541,12835818312967371037,2160082021535936757,134923]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w147,w0,w1,w2,w46,w4,w13,w193],[w115,w0,w1,w2,w46,w4,w13,w193],[w0,w1,w224,w2,w46,w4,w13,w193],[w307,w0,w1,w2,w46,w4,w13,w193],[w0,w1,w2,w345,w46,w4,w13,w193],[w0,w1,w2,w246,w46,w4,w13,w193],[w0,w1,w2,w4,w13,w324,w193],[w242,w0,w1,w2,w46,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 103 [2157891655367166802,2157702127392901915,4259836564260216619,836634091297485279,805221415075573771,17942403433708526466,12851874722054368029,6596398997662922165,3987363197150240250,11664212083336311927,17831651684208130231,5942648742369798941,16126015831910595322,3505]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w242,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w189,w46,w4,w13,w193],[w0,w1,w2,w189,w46,w4,w13],[w0,w1,w2,w189,w4,w13,w193],[w0,w1,w2,w189,w4,w13],[w243,w0,w1,w2,w46,w4,w13],[w244,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w46,w31,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 284 [13412401667029518018,14893931219904081931,13219456779630376182,17841919348651466233,9345444981858128423,17704594732115238384,13386307475975937098,13385232153570556357,13376218491870754737,16076757689687835057,6600902620028057265,13091878293483598303,13236562753643815345,12863883287588847937,12258233663239534625,18004295144832703388,12301929956417481757,1980260152652446327,7790648675981713275,11275723672144092283,8907130075050965774,6615115482392329116,8920887374457428941,1052817350464461691,2159399682029853467,16121230748356148217,2157701268009516961,8902523513181691723,18141026704355344863,16135304540678245405,2169463933645602753,1005907577002461963,12807305717555076012,2157418499619796412,18306986379007090442,13095818864337116128,12177892481019494844,13141322541311572599,14703085230623940401,2159962665709544883,44284]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w1,w2,w46,w346,w4,w13,w193],[w0,w1,w2,w46,w4,w249,w13,w193],[w250,w0,w1,w2,w46,w4,w13,w193],[w3,w0,w1,w2,w306,w13,w193],[w0,w1,w2,w306,w13,w193],[w3,w0,w348,w1,w2,w4,w13,w193],[w3,w0,w348,w1,w2,w13,w193],[w0,w348,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 190 [2097993332000890355,2157887248367623673,11876519277036166957,16095053584391324127,2007494904638043857,21204403956924895,15383484842878415099,1007449540657983696,199480841352503309,5408061381153671998,10168553581346742316,15695571771395723477,5764883844201820368,13054627802304742758,12752792335029153968,12752892945632374975,1130679551282319295,13815073360232558843,6222489294657399711,13627317843217765974,795777910224671413,840159]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w3,w0,w1,w2,w4,w13,w118,w193],[w0,w1,w2,w4,w13,w118,w193],[w405,w0,w1,w2,w4,w13,w193],[w3,w0,w119,w1,w2,w4,w13,w193],[w406,w0,w1,w2,w4,w13,w193],[w0,w407,w1,w2,w4,w13,w193],[w3,w0,w1,w2,w51,w13,w193],[w36,w3,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 187 [6582703191748097359,8391739316630802295,2836654098623173652,15122936643877321255,1244901667637419902,13527529053115431092,17822270205145417591,12975224248588795165,12068146807931506864,816694676107243957,1016629402347352587,41132422916620564,12733307594657658793,12683471073060081841,13025752885256125199,16275816617810919436,41062219970040016,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w36,w3,w0,w1,w2,w13,w193],[w3,w0,w1,w2,w4,w13,w120,w193],[w115,w3,w0,w1,w2,w4,w13,w193],[w3,w0,w1,w2,w31,w4,w13,w193],[w3,w0,w1,w2,w346,w4,w13,w193],[w3,w0,w1,w2,w4,w249,w13,w193],[w250,w3,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w2,w47,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 108 [7980296274400031456,13054631100839628470,863289318771044528,13212251495524702987,2157990382996954609,10418265856115587342,16114646727731241439,7934774014813820385,16112568719474404469,8118582899754368209,772034969424650463,12683649541788956150,712095445343470271,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w0,w1,w408,w2,w4,w13,w193],[w210,w0,w1,w2,w4,w13,w193],[w0,w1,w171,w2,w4,w47,w13,w193],[w115,w0,w1,w2,w4,w47,w13,w193],[w0,w1,w224,w2,w4,w47,w13,w193],[w307,w0,w1,w2,w4,w47,w13,w193],[w64,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w260,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 183 [2440973074166841856,916629478539199778,1130407978638255360,16107366679155180283,17364611346035641057,13092627499977807629,16117224042507447044,13682463137359138017,6534837375773580785,580715826867461888,13486821693716487339,13074497135260549819,212196434551484971,2157307008045788972,8354703976937152398,4611721348300600000,18286054133886550337,10933681738419997,175612013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w0,w1,w2,w4,w47,w249,w13,w193],[w18,w1,w2,w4,w13,w27,w193],[w18,w213,w1,w2,w4,w13,w193],[w18,w0,w1,w2,w4,w13,w120,w193],[w147,w18,w0,w1,w2,w4,w13,w193],[w18,w0,w1,w224,w2,w4,w13,w193],[w307,w18,w0,w1,w2,w4,w13,w193],[w250,w18,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 105 [2157402827183032751,3099233278716721999,193860392819100194,13110505327829059767,2504266104269473801,11176539123869551631,12722863290041036834,689209123010915339,648685167295576073,133082557451193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w1,w188,w2,w4,w13,w27,w193],[w0,w1,w2,w51,w13,w27,w193],[w36,w0,w1,w2,w4,w13,w27,w193],[w36,w0,w1,w2,w13,w27,w193],[w0,w1,w140,w2,w4,w13,w193],[w58,w0,w1,w2,w4,w13,w193],[w0,w1,w224,w2,w4,w13,w27,w193],[w307,w0,w1,w2,w4,w13,w27,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 180 [1436801918452835763,271307075931343535,5835498861036765244,9159745362403915163,13311434964313263180,651054643506257393,2159932447381269499,2304663362018074543,18090887822507214844,16093309179132883632,17230191692072572833,10027467704876600075,5240137777880918923,10058447481533110449,9839136115072217088,1243741931906487755,9839136114609846452,16770190404043670239,17922283563654258161,13220511332035615639,11959510539595427320]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w0,w1,w2,w346,w4,w13,w27,w193],[w0,w1,w2,w4,w13,w268,w193],[w325,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w353,w4,w13,w193],[w409,w0,w1,w2,w4,w13,w193],[w0,w355,w1,w2,w4,w13,w193],[w29,w213,w1,w2,w4,w13,w193],[w29,w0,w1,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 226 [13438551011236755347,17428678887757181361,4702006166050877877,13759024073650057649,1954612784493768184,1984833009540925705,13075078776911643063,6571236400329109515,1989213464722258783,16656319027154385335,12256286988995407345,10379014215036175071,7793347764295986290,10880705060486070892,2192350905518289579,4689423806063880789,1991303694936013511,13475578914105000671,11599600800600103841,2504278538315956959,16078426202590119963,13669744544213498882,14114373342095955133,270216596888536259,17248790175488]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w36,w29,w0,w1,w2,w13,w193],[w29,w0,w1,w224,w2,w4,w13,w193],[w307,w29,w0,w1,w2,w4,w13,w193],[w213,w0,w1,w188,w2,w4,w13,w193],[w213,w0,w1,w2,w51,w13,w193],[w36,w213,w0,w1,w2,w4,w13,w193],[w36,w213,w0,w1,w2,w13,w193],[w213,w0,w1,w171,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 153 [1020910819290616505,3130052275262123003,18131542611573518341,12466772991855997179,8803140664156981159,5547068819277658535,11664056217524614320,3829655842717905,17429205367318864624,833442037410873389,44476205471049145,207043232328055609,12687448338606391231,11664054001198874544,3376728801194173,13136995696873185275,13473363469615890367,2519115674118305200,1125872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w213,w0,w1,w2,w4,w13,w120,w193],[w147,w213,w0,w1,w2,w4,w13,w193],[w115,w213,w0,w1,w2,w4,w13,w193],[w213,w0,w1,w2,w31,w4,w13,w193],[w15,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w19,w51,w13,w193],[w36,w0,w1,w2,w19,w13,w193],[w0,w1,w2,w19,w4,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 150 [2519116275829377883,1004344179187300187,839341746699499575,9165157263993887499,4832856021726333855,8622423589785964820,1248995860315867226,5427078381838881109,10149947579800701836,1005364184974351244,6752544411743733079,16613952432105016396,13741299311747403441,1468373960454761326,1315957]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w307,w0,w1,w2,w19,w4,w13,w193],[w25,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w358,w4,w13,w193],[w250,w0,w1,w2,w19,w4,w13,w193],[w0,w148,w1,w2,w4,w13,w193],[w0,w1,w2,w149,w13,w193],[w0,w1,w150,w2,w13,w193],[w0,w1,w2,w4,w13,w151,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 238 [4689416484814947393,9831669904451454060,1546231208295535327,4702900682546852573,8831568895145181457,16097850745165910439,16091668319600244592,17586375491405841682,10674169121661541184,17391644198682732800,3311855325351449456,711853385485312369,14650725517992786734,16946510707815597536,12877270133593782969,1566334251952718069,13378961664314100190,3123267092090563482,1359853764102282421,8168787653142476569,1359976110142996753,12758903403384883034,517729345398]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w0,w1,w410,w2,w4,w13,w193],[w39,w0,w1,w2,w51,w13,w193],[w36,w39,w0,w1,w2,w13,w193],[w39,w0,w1,w2,w4,w13,w120,w193],[w250,w39,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w2,w43,w13,w193],[w0,w1,w411,w2,w4,w13,w193],[w412,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 219 [17082506629201211089,10378906548312134125,3310240059890968442,14894728594645375841,14181188497825447602,14466896486913129652,7335022760008666552,8155438824796088518,3128333642006685190,16999793844139286710,12398778177138063798,4930167339055005975,362889442192197120,1156030651766587056,76843842262802464,13296217621520532544,4689408306334466060,14589305715965356817,2162256693766781067,50467773931]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w0,w1,w224,w2,w4,w43,w13,w193],[w307,w0,w1,w2,w4,w43,w13,w193],[w156,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w413,w13,w193],[w5,w0,w1,w2,w4,w13,w120,w193],[w147,w5,w0,w1,w2,w4,w13,w193],[w5,w0,w1,w224,w2,w4,w13,w193],[w307,w5,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 108 [12579631915930976,13077629643899255618,2167040147824817227,105465205803258336,6611303030913499650,1907168908478760221,5457113790333799185,16106193103483912523,293098236669937264]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w250,w5,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w51,w13,w84,w193],[w36,w0,w1,w2,w13,w84,w193],[w0,w1,w224,w2,w4,w13,w84,w193],[w307,w0,w1,w2,w4,w13,w84,w193],[w0,w85,w1,w2,w4,w13,w193],[w0,w1,w2,w86,w4,w13,w193],[w0,w164,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 191 [10149973303206038459,5466117109345684912,14825204998314085260,14178392332232753859,16942094751587790260,5901663222451269728,1588472280230600550,1423440688704742084,3535689261044314942,2470506512877587268,1637253175645341876,6567885438881567455,2167381321235944882,2512747105623301469,2512804938833238690,4620434994357401731,8406976956743095313,47944280958325868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w0,w1,w364,w2,w4,w13,w193],[w52,w0,w1,w2,w51,w13,w193],[w36,w52,w0,w1,w2,w13,w193],[w52,w0,w1,w224,w2,w4,w13,w193],[w307,w52,w0,w1,w2,w4,w13,w193],[w0,w365,w1,w2,w4,w13,w193],[w0,w1,w2,w366,w4,w13,w193],[w0,w368,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 238 [1230630979886031345,1479512744447507141,7074580119792266737,17127431211794344620,12880310008995261936,15799240972066206900,5466045979077348492,15789173245025684620,3311946751969980518,5921659614024586786,5699001773544357558,12781991199407834391,4733761762549134588,42011195582199937,17382046369078474665,9380425328025604502,1250634769492580081,2512887843195552900,10379069357268590442,2512821341305218938,6379371230513145132,12068146807931506964,7302047026119788676,3411878623]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w0,w1,w2,w4,w13,w369,w193],[w371,w0,w1,w2,w51,w13,w193],[w36,w371,w0,w1,w2,w13,w193],[w371,w0,w1,w2,w4,w13,w120,w193],[w147,w371,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w333,w4,w13,w193],[w36,w0,w1,w2,w13,w193],[w334,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 255 [1852863401815805297,3312881415342002455,842379779145954786,13196355068708219665,6753467461071031309,5421449513890742491,10149860721816296267,7595714724403891163,16575078612402101022,16093168115980054001,7977611541964877090,17397699060843853547,9668174069630047382,10398812608877572831,2314872286127086336,1382036052367248048,1854397758856072,12370150885323152057,1130679551529122656,16964707613198495995,16093062888598236854,12877410574722093618,293088412773499056,2159927335036948616,690557884332892083]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w0,w1,w188,w2,w51,w13,w193],[w0,w1,w188,w2,w4,w13,w120,w193],[w250,w0,w1,w188,w2,w4,w13,w193],[w236,w0,w2,w4,w13,w193],[w36,w0,w1,w2,w51,w13,w193],[w36,w0,w1,w51,w13,w193],[w0,w1,w171,w2,w4,w51,w13,w193],[w115,w0,w1,w2,w4,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 166 [368747289418970080,5497861353292525791,3665687302013454795,1157824732846541747,16087752803784590334,3665757670817248562,1004831045896491479,11177260906636828773,13381255237058474464,18065283653318652874,13135731324719440685,4840789469847153508,1007736350714862379,17306158187410415413,3314843884238988077,11149130991707404649,5406287724740717483,17489131451122934966,16068916998606370061,23981308828234050,11146413212491243435,18378965976357780400,74964261364525]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w0,w1,w224,w2,w4,w51,w13,w193],[w307,w0,w1,w2,w4,w51,w13,w193],[w0,w1,w2,w31,w51,w13,w193],[w0,w1,w2,w346,w51,w13,w193],[w235,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w373,w13,w193],[w0,w1,w2,w4,w51,w249,w13,w193],[w0,w375,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 204 [16094927186266611677,12322037127531969586,15217091613343711369,61726425131911388,14105274290777381301,5421781669143753924,696747070993419227,2918336727769923755,13523108699757953536,6065777531854483936,4818708883264685280,2314858335317262452,8975448515752837120,1345802381065368,11887734726858350668,17564226579385103071,16117177189313193741,18304954213341333058,5406783061453720322,12721626113349798796,4818660102592115982,170684604767753]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w236,w0,w2,w51,w13,w193],[w0,w1,w171,w2,w51,w13,w193],[w0,w1,w2,w51,w13,w120,w193],[w147,w0,w1,w2,w51,w13,w193],[w115,w0,w1,w2,w51,w13,w193],[w0,w1,w224,w2,w51,w13,w193],[w307,w0,w1,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 260 [12721548260242469856,341627873624175805,13383082768300433390,17424950613052239353,17501239037944452141,17316516055805064237,16091449520490349869,5414784660952275857,6150301768105179333,5499956470863844063,18209554385916513100,11192902960315592473,11230653502107372443,6036401450957296351,16092780594753900092,11190403308994541394,5466203688006921712,13025753293311817045,4347479651826084348,13672282712791395824,6176420738468787140,5971557930117119036,14492007183782587899,3149192552075289055,3313896019557860651,445280009953688805,8897793544990773615,5531596776287230795,4348706322585089356,14795133312948983749,7124550005315388615,15842338584588700419,11185951916797217867,3313417022179982491,14687133343519268756,7124497232264319711,1988]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w0,w1,w2,w414,w51,w13,w193],[w235,w0,w1,w2,w51,w13,w193],[w0,w1,w2,w373,w51,w13,w193],[w0,w1,w2,w51,w249,w13,w193],[w250,w0,w1,w2,w51,w13,w193],[w0,w1,w2,w51,w13,w193],[w0,w1,w2,w4,w13,w92,w193],[w0,w1,w2,w4,w415,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 257 [11191460143943693792,13835124286278513605,11185819697812915395,8133312625962693088,17637443798445087419,18321451437099341357,17158076414092077,13669750745260764656,3313159246027165108,12952436392620179699,17994062269335718329,17565094585484459046,3110821086477677613,4356438739565030901,7362808974299492412,4344931838049668172,13672282714385296880,11169097885577043796,11225772512018975820,3310254438645193883,8956600262451756086,987622802050768972,5425795056317188926,5511346399982104795,559788615998143564,6444896263249862688,52648671367101367,542919248016977392,9622445285103902752,184142428375125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w163,w115,w0,w1,w2,w4,w13,w193],[w163,w0,w1,w2,w4,w249,w13,w193],[w0,w287,w1,w2,w4,w13,w193],[w0,w1,w2,w221,w4,w13,w193],[w0,w1,w2,w221,w4,w13],[w36,w0,w1,w2,w4,w13,w120,w193],[w147,w36,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w224,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 202 [8999931422009668319,776358537791201211,12961459784273229321,214782664411189570,412220596771322370,2158704022612783355,16103566577473270344,9261191301607542274,14249797000959831536,8622908582927244741,13236283109822667162,2159048479575553474,11664177178303252068,12930643200013367218,16103631707936599543,7766101778461341937,3312041708180903612,16103631699550854935,17758501659330722610,12364551171378738989,13342924544712826667,2376699595485313943,16071387308430357215,11202473161566229058,3665806990420867196,2804807116]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w36,w307,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w2,w13,w48,w193],[w384,w36,w0,w1,w2,w13,w193],[w250,w36,w0,w1,w2,w4,w13,w193],[w36,w0,w287,w1,w2,w13,w193],[w36,w0,w1,w386,w2,w13,w193],[w36,w0,w1,w2,w13,w288,w193],[w36,w0,w1,w2,w335,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 228 [15217092496997222537,12249936181982191360,6197211738962309291,770116292916620032,8277340162399864366,772517604124273419,691210988537982448,3430378619568861072,13579161215288603391,11072957127637121722,18107318235906766587,18157107333718289403,16081201079109410603,7595866326639361906,6983709047029488414,16937676372970150848,3311847133501219510,11077371500743863239,4394029663252560299,16945648957345137119,3121085464126123702,14605880435990539161,5544189222313966259,5201079997491512095,9430303899182412464,416316838330416821,17343558675103908575,30765]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w36,w0,w1,w2,w13,w289],[w36,w0,w1,w2,w221,w13,w193],[w36,w0,w1,w2,w221,w13],[w36,w0,w1,w171,w2,w13,w193],[w36,w0,w1,w2,w13,w120,w193],[w147,w36,w0,w1,w2,w13,w193],[w36,w115,w0,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 313 [10849376809677355705,13901127346469649078,17345736819770089653,13542850796223945245,7833379198235357872,821279964419765948,6641625861234800070,6632407366725536523,12362575290895936348,9358396591384910859,3314371007728508680,16964690441454509224,3310158217331108806,3310915946349878456,13097234706058108888,7595790927569366514,10793644770121984939,16121873807132244395,3312012559291120001,10583205334483066633,2157985714367180274,14320439399145463759,13271534965901147243,16081080132760408799,10583225115597469842,5961557728776760826,17710737519863081771,3311674828885383469,815913861041744873,3312883189335575307,18190284707042877208,9358258991943092269,18356552092788842250,17411724775976012333,5827392022074698285,3311169231144685049,7651035983724601162,11736103907933957621,3665742486978867288,3313723106568899410,3140639701213671321,11109799868157930249,2534949066197872683,16080959384408763221,13056487960607586978,13893668383570]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w36,w0,w1,w224,w2,w13,w193],[w36,w307,w0,w1,w2,w13,w193],[w36,w0,w1,w2,w249,w13,w193],[w250,w36,w0,w1,w2,w13,w193],[w0,w1,w2,w280,w4,w13,w193],[w1,w2,w280,w4,w13,w193],[w0,w2,w167,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 297 [8990079823393956575,11736105188304543580,13180750436874908942,6180393753390305456,10793170273994869515,901528463751720432,858893313676271563,17677392298038209291,14028911899643600866,224974316368374679,17685273907885617887,16081038922169920301,795777288040002738,3312726327339736107,16099011804239421275,8876020832009916401,11181077826312250079,18339466222912876412,11736180715321155468,804749239271501308,7733678182816461707,13309747385544170379,5023972885921500066,3310827598099202353,13412468460354723589,12889138903811209352,6037685901856566104,17693329812882836314,10583225277626647597,6596589678259170221,10073298548314221451,16081170282730142299,6392218341079755186,10055313710498886369,3311867654620100794,13468346696594546452,7113046507624553046,7758781502425844586]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w147,w0,w1,w2,w4,w13,w193],[w170,w0,w1,w2,w13,w193],[w336,w0,w1,w2,w4,w13,w193],[w0,w1,w171,w2,w4,w120,w193],[w384,w0,w1,w171,w2,w4,w13,w193],[w376,w0,w1,w2,w4,w13,w193],[w0,w172,w2,w4,w13,w120,w193],[w173,w0,w2,w4,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 245 [557226175398069954,7839509623126865664,7605342517881099628,11140420449031862633,13165543020042041771,13441991055950618104,7666645065128262840,13099663269678114149,1243657375193942956,18062399514963445876,5899621319444229020,16092865032271904346,13449257798347914418,16071573418795544059,1374797967504226994,12856776999190557249,6565819135168837765,3311790566218748639,3312874099358033915,13207821302216750346,8750336583279228788,1886438361422847351,11198032709743784671,16101145882745036663,32112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w173,w0,w2,w4,w13,w193],[w147,w0,w1,w2,w4,w120,w193],[w0,w1,w224,w2,w4,w13,w120,w193],[w307,w0,w1,w2,w4,w13,w120,w193],[w0,w1,w2,w346,w4,w13,w120,w193],[w0,w1,w2,w4,w249,w120,w193],[w250,w0,w1,w2,w4,w120,w193],[w0,w1,w2,w4,w13,w320,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 136 [8482250613940477713,7329427173683082843,12872096330101743515,18262342007269013366,13158224423051843341,7815811845719825257,16131178448755144519,16117386273940419778,18363560163817588674,2142439512928443437,5971522614654843599,6980345958021869047,9832896720986225854,13016211730378176391,8680577372677922678,9761185792407645688,119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w0,w1,w2,w4,w13,w320,w193],[w392,w0,w1,w2,w4,w13,w193],[w0,w282,w1,w2,w4,w13,w193],[w147,w0,w1,w2,w416,w13,w193],[w0,w1,w2,w416,w13,w193],[w147,w0,w1,w2,w417,w13,w193],[w0,w1,w2,w4,w13,w120,w193],[w418,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 241 [8600509363485823455,13283980595448189972,11212565635221486214,8147420913658132600,1114495428838737732,7839883399941175154,7815271710921284407,43384994757106540,10749518058493495081,8410283946025722591,8632118281026378613,5405724760236972469,3191773076831095596,8601790489186479179,4356042833871885628,13220045914218324967,8248190397947825020,3665819145126311026,8557044951054711378,1243687458778969963,8627695600877155700,23443504311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w0,w1,w2,w4,w13,w271,w193],[w147,w115,w0,w1,w2,w4,w193],[w147,w0,w1,w2,w346,w4,w13,w193],[w0,w283,w1,w2,w4,w13,w193],[w0,w1,w2,w237,w4,w13,w193],[w0,w1,w2,w237,w4,w13],[w115,w0,w1,w224,w2,w4,w13,w193],[w115,w307,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 217 [6569822735150703071,3313718319677366219,651145653168032515,12311484543972309112,6149373631613678933,14946104286041463733,1489050505137830076,13412468460186464833,17988185762204858504,12433131413751682589,7746738096654442379,18109782760993765407,11370967597792078381,17490506209827531008,16099114587440978989,12817116358378042977,16108158206263294130,13414969769874471618,2264046134334826680,9364874920250701496,12433363225208408619,14208279867961367772,13167041167079924447,7755967953936067494,3312433784769194603,15361203983331024780,18071780404426031839,58669]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w384,w115,w0,w1,w2,w4,w13,w193],[w250,w115,w0,w1,w2,w4,w193],[w0,w1,w224,w2,w284,w4,w13,w193],[w0,w1,w2,w284,w4,w13,w193],[w0,w1,w224,w2,w4,w298,w13,w193],[w0,w1,w224,w2,w298,w13,w193],[w0,w1,w2,w298,w13,w193],[w299,w0,w1,w224,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 165 [13385506826544668603,13776496929878138044,445283215283554438,13677340655011799775,15195140942035917905,5887079554688977344,4735448935721973019,11736123540548780353,13387644410054881470,2102615678136297921,17850152893757447941,13238248708977395196,6108222305078692692,5561371162462835423,13237570571112794053,14172915852389513159,3191693462596666546,11195863874551893067,16175887853002960373,1670263749074012101,30731306059771385]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w299,w0,w1,w224,w2,w13,w193],[w299,w0,w1,w2,w13,w193],[w0,w1,w224,w2,w4,w13,w394,w193],[w0,w1,w2,w4,w13,w394,w193],[w399,w0,w1,w224,w2,w4,w13,w193],[w307,w0,w1,w224,w2,w4,w13],[w0,w1,w224,w2,w31,w4,w13,w193],[w0,w1,w224,w2,w4,w13,w48,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 183 [3311770237497692895,12741491535672106877,12733459922878127952,816775697418870608,836184834282210571,11149047600885885289,17729453111597119915,2157418362074224157,3101590557872687963,821173993232211467,13884796848927072086,13631830741623026357,10147418820278673307,1662976652775421916,845136895580233627,8613170533128171707,17699908303306108408,13238476826377706797,13339196476299791543,18243517847194634585,8487576820400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w384,w0,w1,w224,w2,w4,w13],[w250,w0,w1,w224,w2,w4,w13],[w0,w419,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w13,w420,w193],[w307,w0,w1,w2,w31,w4,w13,w193],[w307,w0,w1,w2,w4,w13,w48,w193],[w0,w1,w2,w4,w339,w13,w193],[w0,w1,w2,w4,w180,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 202 [8905792059447643771,2174667456875913951,13361386211471003259,14042060341264199159,14826662373559748280,10511390663890155450,16116926073281575041,16084093674676157650,3314019165931434162,13597278434063605757,12177894505828139233,12735261317680708215,8987409425319274352,13478073828570335947,11212722311054276464,6506866908594873,13452274165781487707,1004350763554265528,16112622225569528774,1484857135558210161,12221284685523819284,12365489003113941946,11207276039928989627,39787]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w181,w0,w1,w2,w4,w13,w193],[w340,w0,w1,w2,w4,w13,w193],[w250,w0,w1,w2,w31,w4,w193],[w0,w1,w421,w2,w4,w13,w193],[w422,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w13,w423,w193],[w0,w1,w2,w4,w341,w13,w193],[w0,w1,w2,w4,w342,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 257 [25818268476528050,14666073027113827152,13092714625144943071,9852567268511257641,13002419450564623291,12293046792563112374,13165554291131325339,12465169917670060793,16146552562886150263,6538025647310171057,1450161791479892872,11581863784635629633,16081096989382196155,2162505039999792354,4701793332788688683,10067797153043262209,6917660675027763387,1446811106533601759,2893683904250469040,8583280493833201360,2657650502555308511,12356911187137770013,14413700821827558073,2393256613399556]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w304,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w381,w4,w13,w193],[w0,w1,w424,w2,w4,w13,w193],[w0,w1,w2,w4,w13,w385,w193],[w0,w1,w2,w4,w13,w285,w193],[w0,w1,w2,w4,w13,w255,w193],[w203,w0,w1,w2,w4,w13,w193],[w0,w377,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 295 [1558643921278386,9736202436526712965,2114815604457020917,13019941852606955023,16112642912327647556,18088083930499891426,6668347486754547578,4701758148950667416,12659715894180885681,6168612078422104695,3310167802282901707,17429739240907306423,16068997095985575693,2159110689404977008,11651570562776636311,8515727733004810779,651204821418881759,13506822065090144296,12851908713185615350,9668650818152609461,17431810376222290655,2375306271357787168,6461048170198280072,8684466708548243456,6039854163421023112,14653118503467297598,1445122712092240843,12864577418068080449,482694014910444065]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w0,w1,w2,w257,w4,w13,w193],[w0,w1,w204,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 608) (nx := stop_x_6) (decHints stop_P 86 [17713184245834215903,8580505571754671645,16347916543314322143,14594100412606696130,6877524022318773946,2158672453929227698,402915233935476077,9847780877859001600,13972995921355]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15))) ++ ((stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18)) ++ (stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21))))) ++ ((((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ (stop_d_7_25 ++ stop_d_7_26))) ++ ((stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)) ++ (stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32)))) ++ (((stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35)) ++ (stop_d_7_36 ++ (stop_d_7_37 ++ stop_d_7_38))) ++ ((stop_d_7_39 ++ (stop_d_7_40 ++ stop_d_7_41)) ++ (stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15))) (LevelN_append (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18)) (LevelN_append stop_l_7_19 (LevelN_append stop_l_7_20 stop_l_7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_22 stop_l_7_23) (LevelN_append stop_l_7_24 (LevelN_append stop_l_7_25 stop_l_7_26))) (LevelN_append (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35)) (LevelN_append stop_l_7_36 (LevelN_append stop_l_7_37 stop_l_7_38))) (LevelN_append (LevelN_append stop_l_7_39 (LevelN_append stop_l_7_40 stop_l_7_41)) (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 332 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w1,w44,w2,w4,w13,w193],[w0,w44,w2,w4,w13,w193],[w49,w0,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 202 [14042928365583999460,2612403748127845922,1460314461805220932,1460314461805220932,1923337426354426097,4548102495445848081,1261431293289251568,17667457862962257670,460195926435130321,2241697960440127565,3323425795852092486,17380508269279649582,1459085950527336870,5697548132523898175,17955786805542797067,17420430575313891203,126352510302171043,16015438828953258799,4544959698317868514,1947233710884845245,6849800069260848923,68664164917189377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w46,w4,w13,w193],[w3,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 182 [2458822628333384226,3888262505937641970,1563975418899707663,8139605445906379867,6564871053795331931,6847705825650536994,6554055943821146869,16189222461486603803,17316159609093404081,1006191397648194573,15050780425407487996,17706046868126663090,323978182972104503,2245148984271695899,12344967208677754146,17847484591555766256,18361421332948691850,6247021408534527245,16333144866278193503,13068038942872445430,9795423411209853781,6521030151025703664,36274036963745307,1953377995989901535,3503]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w1,w2,w4,w47,w13,w193],[w18,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 163 [2315426227503153698,1171745333914127198,1966714363654639680,17153631228568546379,14265637527614059232,2162329081959529599,52635937380860127,578132967951493104,144848678764933128,770116270786937092,3290542128505376,17501563067702476971,16168703504846021131,3316368286650491585,16081139368881761195,770644220744678384,12369169507949358]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w1,w2,w4,w13,w27,w193],[w29,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 182 [2476766657831301666,16315171919078932318,13091971494290241201,12793397331805910904,17300841889816228278,2159679119467646779,17635968013167818528,10017985463402044251,121677385764896955,13717836310423056930,8404397705836108673,13443277836200997281,13478060561174486902,8654653730729372343,7779372884537573855,8803130156122925884,6408670008764480679,12806196266463392432,13403187664879524849,29105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w213,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w19,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 180 [12973482603666584194,12732660325901112817,7717792120992084401,4477053840563837707,17717783205622509855,17447650990738301460,6557279496103222050,12389939527999140399,17460228284991217136,10312833851477954408,4905622756905770761,17375187672213969748,1106596205368353053,4487190581793060532,7224923771539559489,16094758819448274732,15849705365436062993,17370782958772886193,1261431933239423261,16099010095709184710,888584048]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w39,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w43,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 165 [16434797297652330785,18064467185726660113,12759069507869295133,1460892371193958678,7116468425536001092,14684902438298671979,16434448772900340827,2440778130464386145,14324644974041993048,14684948848351521890,1234371145291287695,6791784582458769697,17501483060805825248,2440787839129735709,2162929527719842270,16073658992857088223,9331760922218926129,666216655633]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w5,w0,w1,w2,w4,w13,w193],[w0,w1,w2,w4,w13,w84,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 190 [13911972475934261537,12806848744098894098,1459941991181790235,12707801375524455492,4702955577875127042,13454788387841917230,16139760541062130674,13877052661599957888,4039151280974769042,6589967008617586475,1230065333791647159,6791784872659086098,14928414497046609473,7715729886816461504,1005570312562455265,1232773727288004424,8341867367223394747,19247919732540]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w52,w0,w1,w2,w4,w13,w193],[w371,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 184 [1446817740196016417,13479574534580379409,1736156435100408753,13309747358139171487,13311105080557775973,6791795754907580597,7755602503234694241,3198241472801012331,2408201744298460838,16073651102785030641,1157729951870424129,12759089299078621969,6564941054489996870,16747509717422682822,9530763482251924545,12956683241807176772,7117409825030360310,387116]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w1,w188,w2,w4,w13,w193],[w0,w1,w2,w4,w51,w13,w193],[w0,w1,w2,w51,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 254 [18064513421286264672,361518369756722205,11150645153167871790,42270049172742500,1737652603478729,11221486727107099321,12360563186874428347,8023929095822706079,651062390170135380,143559518826736393,3191693463670358018,4616260262418057408,5416787105436987408,16353098248521272108,17994616985512592624,2159414200938485021,13190462768474611829,13474778606317924352,5899446890190991360,8970261290186967051,882578010455273627,10304674850274214575,14753664978153143301,17491992839237803512,10090025522169701661,4969387812493167740,14940394216516024479,387836535174055884,15920361063519248863,178224252]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w163,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w2,w4,w13,w193],[w36,w0,w1,w2,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 257 [18032060491030560,1139142085265326251,14275830828528352000,2162507043174371296,3191693462299421771,2158802366827983584,11197907869335934422,12366710715059313437,12362381278200613152,7758501060602935723,2160244273272908473,18352295981958160135,9155730884404965394,13847165598333729547,16976014706102886149,7977822912267737328,5696542301777475307,17469989805481844484,17709777103058843421,12364195029763839773,772750012207009264,9736204831914684895,2161375679880486907,13749284045901769639,14608676496755596794,2161290076659064309,4606051867261139959,2954283839907037117,16943948854413737979,10370525632290099679,17568519455709265598,2160777542300010525,7502422492416072776,141515868]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w1,w171,w2,w4,w13,w193],[w0,w1,w2,w4,w13,w120,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 222 [3056697269545823115,10058822713226682251,13081614382519690930,10063496477093395192,2159108048500526027,17695190099392274344,4369258133102654865,13072702857996642591,13526195045920153078,12430462373849709483,16126135227695917931,2157986775653375361,6249425453222685448,13597134919564047819,5978365419972992498,6877418290740557887,357793071401245562,8716471849180854055,11195307614828355421,16088501327295856477,10511145684568588689,5545569479607000562,17469990289530270831,16624280970914130806,13735733612514975218,11221686573222967161,16103097722742578672,17828483872553499521,1119066570833911652,3374184322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w147,w0,w1,w2,w4,w13,w193],[w115,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 217 [2794342271101661804,8554223829240976711,9192373568109779899,6122568630436493744,9767378100168008159,13848518236961890251,14225789263932228086,8558929115950270902,141021130401827692,2248173556147618293,6696887602671695728,11472671514224884149,13015930050157439835,2159959229785819990,3061523519508290394,14169040672134389643,11664159668544936467,12300099942980758433,13166458782197902187,17778162534423600630,10037108183321774995,13310999527968782975,7777993356569512872,11727108910974680847,7777987856931163964,13646433910485278507,7731024635130202610,13450596200076648927,12367411430401221298,222230042274667]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w0,w1,w224,w2,w4,w13,w193],[w307,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 190 [12709119785069330203,5916579950011473697,14407495812029462879,13770701379413794587,6115067293017349256,15988374603170667985,5657541328930463679,16069039045990021813,12948375779945763249,16094490638779358714,7744816912128759473,14769082047713189368,10511212972079521269,17920349851973967701,16093628638785674013,16081944915456460160,18288469236565261489,17086025640258444087,14631562745390860420,18288750711546829995,13297755277539133725,2004944960859628273,6853308691227195055,17086245490178716093,17145799711815294399,9398992601028571615,14647427786136865566,13735920967823487455,17503392912617643516,16098132195731831581,6194816]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w0,w1,w2,w31,w4,w13,w193],[w0,w1,w2,w4,w13,w48,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 161 [17327019484468883296,12362945859276185781,3213582955822232288,10378854605064331974,12370145918883081322,11149008451990110687,16116616952915458544,4520482757176641969,13024937525172157113,17994866147669873899,16149908402261220381,5416755041244726451,14173113904720430263,8265919369448703154,13969935175683867319,12736706537325272567,8266122983330678763,551912480240]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w1,w2,w346,w4,w13,w193],[w384,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 155 [323979206466621280,2349786068146643167,13972465142498986681,40977017643347042,18066956395901379273,696821824342436893,16102934870991899087,11221486726595917217,4503758610021198779,1157495622767484544,2157225098186063936,66461014270970076,5412904607825300400,14173607245537626924,9358329521211711106,13483206337667643839,7593638363624]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w0,w1,w2,w4,w249,w13,w193],[w250,w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 332) (nx := stop_x_7) (decHints stop_P 189 [1975854219666615067,12808095622610662783,13412212004686078386,7756590439686779318,11725771903560235599,11886066055825527748,8060594861653040778,2159113983097696950,17778640821753441037,12878810724691504121,17488241216161755835,13165403158556080141,8222435986657638177,11664169798802175220,12450515592561949378,13380318307084980703,13560164693844893323,12617826054350807537,8194047922576929213,18198942685612601832,8799861177306815393,11216770909691872951,13214959247809868255,12819719668898602486,9923823476179475961,48786222]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15))))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 35 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w4,w13,w193]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 35) (nx := stop_x_8) (decHints stop_P 64 [15056116244611563764,4823922491769631474,17605121532202456050,17609905928240493650,3418793003176985697,4898632104774939640,4590567206546765119,10590368797841650678,49842239]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 72321386398416880
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 8) (p1 := 25) (p2 := 29) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128994__k12

theorem PEqualNP.Outside.V_meta_128994__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72321386398416880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72321386398416880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128994__k12.upper, PEqualNP.Outside.V_meta_128994__k12.lower⟩

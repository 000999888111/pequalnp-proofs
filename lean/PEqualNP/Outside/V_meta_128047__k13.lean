import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128047__k13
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
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xff00ff00ff00ff00
def w6 : Nat := 0xf0f00000f0f00000
def w7 : Nat := 0xffaaffaaffaaffaa
def w8 : Nat := 0x3333000033330000
def w9 : Nat := 0x2222222222222222
def w10 : Nat := 0xeeeeeeeeeeeeeeee
def w11 : Nat := 0xf0f0f0f0
def w12 : Nat := 0xcccc0000cccc0000
def w13 : Nat := 0x3030303030303030
def w14 : Nat := 0xfff0ff00fff0ff00
def w15 : Nat := 0xffff0000
def w16 : Nat := 0xcccccccc
def w17 : Nat := 0x5555000055550000
def w18 : Nat := 0xffffffff30303030
def w19 : Nat := 0xf0f00000f0f0000
def w20 : Nat := 0xf0affaa0f0affaa
def w21 : Nat := 0xa0a0a0a0a0a0a0a0
def w22 : Nat := 0xffffffffcccccccc
def w23 : Nat := 0xfffffffff0f0f0f0
def w24 : Nat := 0x3030000030300000
def w25 : Nat := 0xf0f00000
def w26 : Nat := 0xeeee0000eeee0000
def w27 : Nat := 0xa0aaaaa0a0aaaaa
def w28 : Nat := 0xdddd0000dddd0000
def w29 : Nat := 0x5050505050505050
def w30 : Nat := 0xfafaaaaafafaaaaa
def w31 : Nat := 0xffffffff30300000
def w32 : Nat := 0xfcfcfcfcfcfcfcfc
def w33 : Nat := 0xd0d0d0d0d0d0d0d0
def w34 : Nat := 0xffff000000000000
def w35 : Nat := 0xc0c0c0c0c0c0c0c0
def w36 : Nat := 0xfffffffff0f00000
def w37 : Nat := 0x5550550055505500
def w38 : Nat := 0xffff0000f0f00000
def w39 : Nat := 0xfcfcccccfcfccccc
def w40 : Nat := 0xaaaa0000aaaa0000
def w41 : Nat := 0xfcfc0000fcfc0000
def w42 : Nat := 0xff22ff22ff22ff22
def w43 : Nat := 0xecececececececec
def w44 : Nat := 0xaaaaaaaa
def w45 : Nat := 0xffff00000f0f0000
def w46 : Nat := 0xeeeeaaaaeeeeaaaa
def w47 : Nat := 0xa0a0a0a0a0a0a0a
def w48 : Nat := 0x2a2a2a2a2a2a2a2a
def w49 : Nat := 0x8888888888888888
def w50 : Nat := 0xffff0000cccc0000
def w51 : Nat := 0x2222aaaa2222aaaa
def w52 : Nat := 0xcfcf0000cfcf0000
def w53 : Nat := 0xf0a0f0a0f0a0f0a0
def w54 : Nat := 0x5f5f00005f5f0000
def w55 : Nat := 0x2a2aaaaa2a2aaaaa
def w56 : Nat := 0x3322ffaa3322ffaa
def w57 : Nat := 0xc0c0c0c0c0c0c0c
def w58 : Nat := 0xc0c00000c0c00000
def w59 : Nat := 0xffa0ffa0ffa0ffa0
def w60 : Nat := 0xaaaaaaaaa0a0a0a0
def w61 : Nat := 0xaaaaaaaa22222222
def w62 : Nat := 0xeeeeeeee
def w63 : Nat := 0xd0d00000d0d00000
def w64 : Nat := 0xe0e0e0e0e0e0e0e0
def w65 : Nat := 0xffffffff0c0c0c0c
def w66 : Nat := 0xdcdcdcdcdcdcdcdc
def w67 : Nat := 0xa0a00000a0a00000
def w68 : Nat := 0x8a8aaaaa8a8aaaaa
def w69 : Nat := 0x2020202020202020
def w70 : Nat := 0xfafafafafafafafa
def w71 : Nat := 0xccccccccfcfcfcfc
def w72 : Nat := 0x2222000022220000
def w73 : Nat := 0xaaaaaaaaa0a00000
def w74 : Nat := 0xceceeeeececeeeee
def w75 : Nat := 0xeeee0000ecec0000
def w76 : Nat := 0xffffffffaaaaaaaa
def w77 : Nat := 0xffff000033330000
def w78 : Nat := 0xf2f22222f2f22222
def w79 : Nat := 0xffaaff00ffaaff00
def w80 : Nat := 0xffffffff22222222
def w81 : Nat := 0xaaaaaaaa0a0aaaaa
def w82 : Nat := 0xeeeeeeeeecececec
def w83 : Nat := 0xcf8affaacf8affaa
def w84 : Nat := 0xf2f2f2f2f2f2f2f2
def w85 : Nat := 0x4444444444444444
def w86 : Nat := 0x1111000011110000
def w87 : Nat := 0xa2a2a2a2a2a2a2a2
def w88 : Nat := 0xfafafafa
def w89 : Nat := 0xff30ff00ff30ff00
def w90 : Nat := 0xcececececececece
def w91 : Nat := 0x33330000
def w92 : Nat := 0xc0ccccc0c0ccccc
def w93 : Nat := 0x3f3f00003f3f0000
def w94 : Nat := 0xd0d05050d0d05050
def w95 : Nat := 0xddd0dd00ddd0dd00
def w96 : Nat := 0xcfcfcfcf00000000
def w97 : Nat := 0x7070707070707070
def w98 : Nat := 0xcececece
def w99 : Nat := 0xa8a8a8a8a8a8a8a8
def w100 : Nat := 0x5050000050500000
def w101 : Nat := 0xffffffff33330000
def w102 : Nat := 0xffff000030300000
def w103 : Nat := 0xf2f2f2f2
def w104 : Nat := 0xffaaffaa0f0affaa
def w105 : Nat := 0x8a8a8a8a8a8a8a8a
def w106 : Nat := 0x30303030
def w107 : Nat := 0x3333333330303030
def w108 : Nat := 0xa0a0aaaaa0a0aaaa
def w109 : Nat := 0xf0f0f0f030303030
def w110 : Nat := 0xffffffffcccc0000
def w111 : Nat := 0xfcfcfcfc
def w112 : Nat := 0xddddccccddddcccc
def w113 : Nat := 0xafaf0000afaf0000
def w114 : Nat := 0xffffffffa0a0a0a0
def w115 : Nat := 0xeeeeeeeee0e0e0e0
def w116 : Nat := 0xffffffff0c0ccccc
def w117 : Nat := 0xceceeeee
def w118 : Nat := 0xffffffff0f0f0000
def w119 : Nat := 0x3030f0f03030f0f0
def w120 : Nat := 0x3322332233223322
def w121 : Nat := 0xcfcfffff00000000
def w122 : Nat := 0xff0affaaff0affaa
def w123 : Nat := 0xececa0a0ececa0a0
def w124 : Nat := 0xffff00000c0c0000
def w125 : Nat := 0xeeeeeeeeececcccc
def w126 : Nat := 0xc0d00050c0d00050
def w127 : Nat := 0xaaaaaaaa0a0a0a0a
def w128 : Nat := 0xafafaaaaafafaaaa
def w129 : Nat := 0xeeeecccceeeecccc
def w130 : Nat := 0xcc88cc88cc88cc88
def w131 : Nat := 0xaaaaaaaa2222aaaa
def w132 : Nat := 0xa2a22222a2a22222
def w133 : Nat := 0x3232222232322222
def w134 : Nat := 0x7070000070700000
def w135 : Nat := 0xff22ffaaff22ffaa
def w136 : Nat := 0xff30ff30ff30ff30
def w137 : Nat := 0xff20ff20ff20ff20
def w138 : Nat := 0xcfcfcccccfcfcccc
def w139 : Nat := 0xc0c0f0f0c0c0f0f0
def w140 : Nat := 0x303000003030000
def w141 : Nat := 0xffccff00ffccff00
def w142 : Nat := 0xffff000055550000
def w143 : Nat := 0xf0f0f0f0a0a0a0a0
def w144 : Nat := 0x3333333322222222
def w145 : Nat := 0xa0a0f0f0a0a0f0f0
def w146 : Nat := 0xffffffff0a0a0a0a
def w147 : Nat := 0x3232323232323232
def w148 : Nat := 0xb0b0b0b0b0b0b0b0
def w149 : Nat := 0xeeeeeeee00000000
def w150 : Nat := 0x3333000030300000
def w151 : Nat := 0x555500005f5f0000
def w152 : Nat := 0xaaaaffffa0a0f0f0
def w153 : Nat := 0xddddddddd0d0d0d0
def w154 : Nat := 0xccccccccfcfccccc
def w155 : Nat := 0xe0eeeee0e0eeeee
def w156 : Nat := 0xffffffff11110000
def w157 : Nat := 0xffffffff3030f0f0
def w158 : Nat := 0xe0e0a0a0e0e0a0a0
def w159 : Nat := 0x5555555510101010
def w160 : Nat := 0xaaaaaaaa20202020
def w161 : Nat := 0xfffcff00fffcff00
def w162 : Nat := 0xf2f20000f2f20000
def w163 : Nat := 0x5510550055105500
def w164 : Nat := 0x3020f0a03020f0a0
def w165 : Nat := 0xeeeeeeee20202020
def w166 : Nat := 0xffffaaaaffffaaaa
def w167 : Nat := 0x8888aaaa8888aaaa
def w168 : Nat := 0x1010101010101010
def w169 : Nat := 0xeaeaeaeaeaeaeaea
def w170 : Nat := 0xf0f0f0f050505050
def w171 : Nat := 0xcccccccceeeeeeee
def w172 : Nat := 0x5050f0f05050f0f0
def w173 : Nat := 0xf0a0f0a0f0a0f0a
def w174 : Nat := 0xffffffff50505050
def w175 : Nat := 0xf5f50000f5f50000
def w176 : Nat := 0xfafa0000fafa0000
def w177 : Nat := 0xffff00005f5f0000
def w178 : Nat := 0x5555000050500000
def w179 : Nat := 0xffaaffaaf0a0f0a0
def w180 : Nat := 0xe0e0eeeee0e0eeee
def w181 : Nat := 0xff00ff00fff0ff00
def w182 : Nat := 0xf0f0000030300000
def w183 : Nat := 0xbabaaaaababaaaaa
def w184 : Nat := 0xffffffff0a0aaaaa
def w185 : Nat := 0xececccccececcccc
def w186 : Nat := 0xffff0000dddd0000
def w187 : Nat := 0x3131000031310000
def w188 : Nat := 0xffffffff20202020
def w189 : Nat := 0xdfdf0000dfdf0000
def w190 : Nat := 0xfca8fca8fca8fca8
def w191 : Nat := 0xececfcfcececfcfc
def w192 : Nat := 0xd0d0c0c0d0d0c0c0
def w193 : Nat := 0xecec0000ecec0000
def w194 : Nat := 0xeeeeeeee0e0eeeee
def w195 : Nat := 0x3f2affaa3f2affaa
def w196 : Nat := 0xf0a00000f0a0000
def w197 : Nat := 0xcece0000cece0000
def w198 : Nat := 0x5554550055545500
def w199 : Nat := 0x302ffaa0302ffaa

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 913118757535878316
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7,10,11],[0,1,4,6,8,9,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0x0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6655295901103053916
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 6700332584582012156
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,10,11,12,14],[0,1,8,9,13,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0x0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 6114855699355555036
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,6,7,10,12,14],[0,1,5,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 15920467609811737840
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,5,6,7,10,11,12,14,15],[0,1,2,3,8,9,13])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 6120634818371837168
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,10,11,12,14,15,20,21,22,23,26,28,30],[0,1,2,3,8,9,13,16,17,18,19,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2]]
def s7_d_5 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 10 [0x22001100]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 7378697629483820646
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 17795682518166861558
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,4,5,6,7],[0,3])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x1e0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6944656592455360608
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s10_B s8_B s8_L (by decide +kernel)
def s10_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s10_s_0
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,6],[0,1,2,3,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x1e0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 5642533481369980494
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 1 = s11_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 6799976246779207262
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s12_s_0
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,6],[0,5,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x1e0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 5063812098665367110
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s13_s_0
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x1e0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 7668058320836127338
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s14_s_0
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x2e0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 5353172790017673802
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x1e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 5362180126713465450
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (57421771435671756,3,[0,2],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(57421771435671756,3,[0,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,9,11,14],[0,2,4,7,8,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2]]
def s16_d_5 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 14 [0xe03e1221e01e11e0,0x117]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 1 = s16_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 8536140394893047414
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x1e0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 6123337460903212794
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,10,12,13,14,17,19,20,21,22,23,26,28,30],[0,2,8,11,15,16,18,24,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 12 - 1) 20 12 (Nat.pow 2 12) (mkRep 12 20) (Nat.pow 2 240 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_6 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x20fe0]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 777445748555516618
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0x0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 16348879061405328098
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 3 := lowSearch s20_B s20_l_2 (by decide +kernel)

def s21_T : Nat := 15770157678700714714
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,6,7],[0,2,5])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1880844493789993498
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x1e0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 1934888513964743386
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],true),(18374966859414961920,4,[0,1,2],false),(14355442858917939,3,[0,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
  · exact s23_s_3
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,6,5,4,2]]
def s23_d_4 : List (List Nat) := [[w13,w1,w4,w5],[w29,w1,w2,w4,w5],[w21,w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 6 [0x112200]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 13 [0x667e056e041131e0]) s23_cfg (s23_l_4) s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 1295367608563536378
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s24_B s12_B s12_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s24_s_0
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,8,12],[0,2,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x5e0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 1295591908935654906
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s25_s_0
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,8,10,11,12,14,15,17,19,20,21,22,23,24,28],[0,2,9,13,16,18,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 (Nat.pow 2 12 - 1) 20 12 (Nat.pow 2 12) (mkRep 12 20) (Nat.pow 2 240 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [0x20fe0]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 1 = s25_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 15191436295996101330
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s26_B s8_B s8_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s26_s_0
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,4,6,7],[0,2,3,5])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x2e0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 1212049744127463634
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17361641481138401520,3,[0,1,3],true) := mkSlice (w := 4) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (47851476196393130,3,[1,2],true) := mkSlice (w := 1) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(17361641481138401520,3,[0,1,3],true),(47851476196393130,3,[1,2],true),(14355442858917939,3,[0,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,4,6,7,12],[0,2,3,5,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,6,3,11,9,7,8,5,12,4,10,13,15,16],[18,17,14]]
def s27_d_2 : List (List Nat) := [[0xf200f200f200f2,w9,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 1 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[0xce00ce00ce00ce,w1,w2,w4],[0xf200f200f200f2,w9,w2,w4],[0x202020202020202,w2,w33,w5],[w47,w2,w33,w5],[w9,w13,w33,w5],[w9,w13,w4,w136],[w9,w13,w84,w5],[w9,w2,w4,w137],[w9,w90,w4,w5],[w9,w43,w4,w5],[w1,w2,w4,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 1) (nx := s27_x_2) (decHints s27_P 4 [0x404]) s27_cfg (s27_l_2) s27_n_2 rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 11 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[0x202020202020202,w9,w2,w4,w5],[w47,w9,w2,w4,w5],[w69,w9,w2,w4,w5],[w69,w1,w2,w4,w5],[w9,w13,w1,w4,w5],[w9,w13,w4,w5],[w9,w21,w2,w4,w5],[w9,w2,w33,w4,w5],[w9,w2,w4,w84,w5],[w13,w1,w2,w4,w136],[w105,w1,w2,w4,w5],[w99,w1,w2,w4,w5],[w1,w2,w90,w4,w5],[w1,w2,w33,w4,w5],[w1,w2,w43,w4,w5],[w1,w2,w4,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 11) (nx := s27_x_3) (decHints s27_P 43 [0x12202b01ba305095,0x7109a3e080e0761e,0xa304005800b1106,0xe]) s27_cfg (s27_l_3) s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 16 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[0xf000f000f000f0,w1,w2,w4,w5],[w47,w1,w2,w4,w5],[w9,w1,w2,w4,w5],[w9,w2,w4,w5],[w13,w1,w2,w4,w5],[w21,w1,w2,w4,w5],[w1,w2,w4,w32,w5],[w1,w2,w4,w5,0xfff0fff0fff0fff0],[w2,w10,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 16) (nx := s27_x_4) (decHints s27_P 124 [0x2e01e100223e01e1,0x20b4e1023b012022,0x12e04b2231100112,0xe100702e10b162e,0x1137e085e011b459,0x73e05b0a0e0222b,0x4e1036b0223e0208,0xe01227b000e12116,0x27e03e14e01e2020,0xbe17e0100201e]) s27_cfg (s27_l_4) s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 9 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 9) (nx := s27_x_5) (decHints s27_P 20 [0x602e10b18139510,0x41b2e07]) s27_cfg (s27_l_5) s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 1 = s27_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 15180177125126361770
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s26_B s26_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,7,9,12,14,15],[0,2,4,6,8,10,11,13])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,2]]
def s28_d_5 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 6 [0x4e26e1be0]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 1200790573257724074
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s29_B s15_B s15_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,5,7,12],[0,2,4,6,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xae0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 1201003878513562282
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s30_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (187647121205930,4,[1,2,3],true) := mkSlice (w := 1) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (3472328296227680304,3,[0,3],false) := mkSlice (w := 4) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s30_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s30_B s22_B s22_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,7,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(187647121205930,4,[1,2,3],true),(3472328296227680304,3,[0,3],false),(13889313184910721216,3,[0,3,4],false),(56294136361779,4,[0,2,3],false),(3689292520605548544,4,[0,2,3],false),(264913582878960,4,[0,1,3],false),(17361376567555522560,4,[0,1,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
  · exact s30_s_4
  · exact s30_s_5
  · exact s30_s_6
  · exact s30_s_7
  · exact s30_s_8
  · exact s30_s_9
  · exact s30_s_10
  · exact s30_s_11
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(9,[]),(11,[]),(0,[]),(2,[]),(1,[]),(8,[]),(3,[(1,1,3)]),(3,[(2,2,1)]),(3,[(0,0,2)]),(2,[(2,0,1)]),(3,[(2,0,1)]),(3,[]),(3,[(2,2,0)]),(0,[(0,0,1)]),(3,[(1,0,3)]),(7,[]),(10,[]),(3,[(1,0,1)]),(3,[(2,0,3)]),(3,[(2,2,3)]),(3,[(2,2,1),(1,3,4)]),(2,[(0,0,1)]),(6,[]),(3,[(2,2,1),(2,0,4)]),(4,[]),(3,[(1,0,3),(2,4,1)]),(3,[(0,0,2),(1,1,4)]),(3,[(0,0,2),(2,4,1)]),(3,[(2,2,0),(1,1,4)]),(3,[(2,2,1),(2,0,1)]),(3,[(2,0,1),(2,2,4)]),(3,[(1,0,1),(0,2,4)]),(0,[(2,0,1)]),(3,[(1,0,1),(2,4,3)]),(0,[(2,1,0)]),(9,[(2,1,0)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,12,14,15,17,19,21,23,28],[0,2,4,6,8,10,11,13,16,18,20,22,24,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 37 37 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,5,2,3,4,14,10,6,22,16,25,37,23,11,8],[9,18,24,30,29,21,19,20,39,13,7,12,31,27,17,41],[40,15,28,26,33,32,43,42,45,38,44,34,35,36,47,51],[48,46,50,49]]
def s30_d_5 : List (List Nat) := [[w21,w1,w2,w33,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x22]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[0xeeee0000eeee,w1,w2,w4,w5],[w69,w21,w1,w2,w4,w5,w0],[w69,w1,w2,w4,w5,w0],[w9,w13,w1,w4,w5,w0],[w9,w21,w1,w2,w4,w5,w0],[w13,w105,w1,w2,w4,w5,w0],[w13,w1,0xbabababababababa,w2,w4,w5,w0],[0x3333222233332222,w1,w4,w5,w0],[w105,w1,w2,w4,w5,w0],[w21,w1,w2,w43,w4,w5,w0],[w1,w2,w33,w4,w5,w0],[w1,w2,w66,w4,w5,w0],[w1,w2,w64,w4,w5,w0],[w1,w2,w43,w4,w5,w0],[w1,w2,w4,w5,0xffff3030ffff3030]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 1) (nx := s30_x_5) (decHints s30_P 206 [0xb994e0d6e1ae0ee1,0x20e7c2ea7b262031,0x221e73e7c0020e12,0x1ea002118b221e71,0xb8b111e8b000e28b,0xb2b220121b990e78,0x19922b2b7b0e2992,0x5e03e8cde02e8c6e,0x1e7b0e92e9c2211,0x991263e7b9922011,0x1c0ea1e1d1e71b77,0x1c2d2d1c1c01101e,0x1e7009b9b775e01c,0x9b0e09b9b1e01e9b,0x1eac0e0aa4e65e0,0xea9c9c66261eac1e,0x101e2c01e622c2c1,0xe11eab5e2b1e2c01,0xeab2e12eab2e3aba,0x2]) s30_cfg (s30_l_5) s30_n_5 rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 15 = s30_d_6.length := rfl
def s30_d_7 : List (List Nat) := [[0xaaaa0000aaaa,w1,w2,w4,w5,w0],[0xf0f00000f0f0,w1,w2,w4,w5,w0],[w9,w1,w2,w4,w5,w0],[w13,w1,w2,w4,w5,w0],[w29,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0],[w1,w2,w10,w4,w5,w0],[w1,w2,w4,w5,w0,w166],[w1,w2,w4,w5,w0,0xffffccccffffcccc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := levelStep_fast (nl := 15) (nx := s30_x_6) (decHints s30_P 316 [0xfe02ebb5e36e12e8,0xe33ebb3e1bb6e104,0x10e3c0e00e12ebb4,0x2e34e12ecb1e36e,0x3e1cbae11e0b1ecb,0x2001e4118e3c3ecb,0x1004e3ba3da1e7db,0x3b0774c11e01e81e,0x43b2e45c2e41e03e,0x2e3b001103e3b02e,0x11e5dccc020bcdb2,0x8114d12b1885e4b1,0xb1e545c1e40b0b2b,0x3e4b2e50e81181e4,0x8811e53e4b10e311,0x50010e05d3e02e4b,0x1e55e0300fe05eeb,0xeb7e03eeb1e03eeb,0x6dbec7d6d660e3eb,0x6001e3005e5b0e06,0xe01e5b01e50e04c0,0x3e5b03303e5b1e51,0x6bbe01e42e5b2e3c,0xd4e06b6e4042e06b,0xb0e04e6b0e030e08,0xb5e03e6b001b2e00,0x4e16c6e104fe06b6,0xe6cae33e6cfc4e14,0xefb1e30e10110e0a,0x13efb33e81e14e81,0xe1aefbce33efb7e]) s30_cfg (s30_l_6) s30_n_6 rfl (by decide +kernel)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 9 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 9) (nx := s30_x_7) (decHints s30_P 32 [0x1e0c4c55cc4dbbc4,0xe0c5c5540b1bfc0b,0xec50b3e0c0b4dc43,0x3e0c5]) s30_cfg (s30_l_7) s30_n_7 rfl (by decide +kernel)
def s30_x_8 := toC16 s30_d_8
theorem s30_n_8 : 1 = s30_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 3182967604875373612
def s31_R : List Nat := [0,1,2]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s31_B s8_B s8_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s31_s_0
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x1e0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17162354156744011308
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s32_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,3,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(2,[(2,0,1)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,9,10,11,13,14,15],[0,1,4,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := s32_t.mts.map (Nat.pow 2)
def s32_QM : List Nat := s32_t.xts.map (Nat.pow 2)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,5,1,4,3,6,2]]
def s32_d_3 : List (List Nat) := [[w48,w2,w4,w5],[w1,w2,w4,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 2 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w9,w2,w4,w5],[w13,w1,w2,w4,w5],[w1,w35,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 2) (nx := s32_x_3) (decHints s32_P 8 [0x30214400]) s32_cfg (s32_l_3) s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 3 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 3) (nx := s32_x_4) (decHints s32_P 11 [0x7e216656e031e0]) s32_cfg (s32_l_4) s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 1 = s32_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 3170582516918660096
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s33_B s10_B s10_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s33_s_0
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[10,11,13],[0,1,2,3,4,5,6,7,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := s33_t.mts.map (Nat.pow 2)
def s33_QM : List Nat := s33_t.xts.map (Nat.pow 2)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 (Nat.pow 2 13 - 1) 3 13 (Nat.pow 2 13) (mkRep 13 3) (Nat.pow 2 39 - 1) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0x7e0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
def s33_x_4 := toC16 s33_d_4
theorem s33_n_4 : 1 = s33_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 15263494989562434514
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (47851476196393130,3,[1,2],true) := mkSlice (w := 1) s34_B s8_B s8_L (by decide +kernel)
def s34_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],true),(47851476196393130,3,[1,2],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,4,6,7,8,9,12,14,15],[0,2,3,5,10,11,13])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := s34_t.mts.map (Nat.pow 2)
def s34_QM : List Nat := s34_t.xts.map (Nat.pow 2)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2]]
def s34_d_5 : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 9 [0x12e27e07e13e0]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 1 = s34_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 1229715597455053778
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s35_B s27_B s27_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s35_s_0
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,4,6,7,8,9,12,14,15,20,24,28],[0,2,3,5,10,11,13,16,17,18,19,21,22,23,25,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := s35_t.mts.map (Nat.pow 2)
def s35_QM : List Nat := s35_t.xts.map (Nat.pow 2)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_7 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [0x1efe0]) s35_cfg (LevelN_nil true s35_T 6) rfl rfl (by decide +kernel)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 1 = s35_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def s36_T : Nat := 15263543196275376042
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,16,20),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s36_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (18374966859414961920,5,[0,1,2,4],true) := mkSlice (w := 8) s36_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (47851476196393130,4,[1,2,4],true) := mkSlice (w := 1) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s36_B s12_B s12_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(18374966859414961920,5,[0,1,2,4],true),(18446462603027742720,6,[0,1,2,3],false),(47851476196393130,4,[1,2,4],true),(3472328296227680304,4,[0,3,4],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s36_s_0
  · exact s36_s_1
  · exact s36_s_2
  · exact s36_s_3
  · exact s36_s_4
  · exact s36_s_5
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(3,[(1,0,3)]),(3,[]),(5,[(1,0,1)]),(0,[]),(1,[]),(3,[(0,0,2)]),(3,[(2,0,1)]),(2,[]),(3,[(1,0,3),(0,0,2)]),(3,[(1,0,3),(2,0,1)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,20,22,23,24,25,28,30,31],[0,2,4,6,16,18,19,21,26,27,29])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := s36_t.mts.map (Nat.pow 2)
def s36_QM : List Nat := s36_t.xts.map (Nat.pow 2)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 12 12 (Nat.pow 2 11 - 1) 21 11 (Nat.pow 2 11) (mkRep 11 21) (Nat.pow 2 231 - 1) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,5,1,4,12,13,2,6,3,11,10,9,8,7,14]]
def s36_d_5 : List (List Nat) := [[w9,w2,w4,w7,w0],[w21,w2,w4,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 25 [0x31e900e399013300,0x1ea00aa01003]) s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 2 = s36_d_5.length := rfl
def s36_d_6 : List (List Nat) := [[w9,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0],[w1,w2,w4,w7,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := levelStep_fast (nl := 2) (nx := s36_x_5) (decHints s36_P 65 [0xb0e00e0b112e20e1,0xe210e040e00e11e1,0xe0b10e03e21e1b00,0x50e00e21e2b0e00,0x65e050041e01e2b0,0xe61e03e62e02e32e,0x7]) s36_cfg (s36_l_5) s36_n_5 rfl (by decide +kernel)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 3 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 3) (nx := s36_x_6) (decHints s36_P 25 [0x87003b0e02050402,0xe81e73e80e72e21e,0x7]) s36_cfg (s36_l_6) s36_n_6 rfl (by decide +kernel)
def s36_x_7 := toC16 s36_d_7
theorem s36_n_7 : 1 = s36_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def stop_T : Nat := 1229763807435489194
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,16,20),(3,0,8),(4,3,19),(5,17,49)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,9,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,2,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14355442858917939,6,[0,2,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (57421771435671756,4,[0,2,4,5],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361641477096079360,5,[0,1,3,4],false) := mkSlice (w := 36) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71776119077928960,7,[0,1,2,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374686483949813760,6,[0,1,2,5],true) := mkSlice (w := 24) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (71777214277877760,5,[0,1,2,4],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4629771061636907072,3,[3,4,5],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1145324612,3,[2,3,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (5787213825698693120,3,[1,3,4],false) := mkSlice (w := 36) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (47850746051952640,4,[1,2,5],true) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12249790989299875840,4,[1,2,5],true) := mkSlice (w := 25) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (11141290,4,[1,2,4],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2852170240,4,[1,2,4],true) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2863267840,3,[1,2],true) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (13511005043687472,3,[0,4],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (217017207094444032,3,[0,3,5],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (217020518463700992,3,[0,3,4],false) := mkSlice (w := 32) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (808464432,4,[0,3,4],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14355223815585792,4,[0,2,5],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17293822573129236480,3,[0,1,5],true) := mkSlice (w := 28) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4278190080,4,[0,1,2],true) := mkSlice (w := 24) stop_B s31_B s31_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4,5],false),(3689348814741910323,7,[0,2,3,4,5],false),(17361641481138401520,7,[0,1,3,4,5],false),(71777214294589695,9,[0,1,2,4,5],false),(18446462603027742720,8,[0,1,2,3,5],false),(4294967295,8,[0,1,2,3,4],false),(6148820867675914240,4,[1,2,3,5],false),(14355442858917939,6,[0,2,4,5],false),(57421771435671756,4,[0,2,4,5],false),(67555025218437360,6,[0,1,4,5],false),(17361641477096079360,5,[0,1,3,4],false),(71776119077928960,7,[0,1,2,5],false),(18374686483949813760,6,[0,1,2,5],true),(16711935,6,[0,1,2,4],false),(71777214277877760,5,[0,1,2,4],false),(4294901760,6,[0,1,2,3],false),(4629771061636907072,3,[3,4,5],false),(1145324612,3,[2,3,4],false),(5787213825698693120,3,[1,3,4],false),(47850746051952640,4,[1,2,5],true),(12249790989299875840,4,[1,2,5],true),(11141290,4,[1,2,4],true),(2852170240,4,[1,2,4],true),(2863267840,3,[1,2],true),(13511005043687472,3,[0,4],false),(217017207094444032,3,[0,3,5],false),(217020518463700992,3,[0,3,4],false),(808464432,4,[0,3,4],false),(3472328295419215872,4,[0,3,4],false),(14355223815585792,4,[0,2,5],false),(858980352,4,[0,2,3],false),(17293822573129236480,3,[0,1,5],true),(4278190080,4,[0,1,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
  · exact stop_s_30
  · exact stop_s_31
  · exact stop_s_32
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(27,[]),(16,[]),(30,[]),(23,[]),(28,[]),(25,[]),(29,[]),(31,[]),(21,[]),(9,[]),(12,[]),(17,[]),(6,[]),(15,[]),(0,[]),(27,[(1,0,1)]),(26,[]),(12,[(2,0,1)]),(18,[]),(32,[]),(7,[]),(1,[(1,0,2)]),(12,[(2,2,1)]),(20,[]),(11,[(2,2,1),(1,3,4)]),(1,[]),(11,[(0,0,2)]),(11,[(2,0,2)]),(30,[(1,0,2)]),(14,[]),(11,[(2,2,3)]),(4,[(2,0,1)]),(4,[(2,2,1)]),(28,[(1,0,1)]),(11,[(1,2,3)]),(4,[(1,1,2)]),(4,[]),(12,[(0,1,2)]),(12,[(2,2,1),(1,3,4)]),(22,[]),(2,[(2,3,1)]),(20,[(2,1,2)]),(9,[(2,2,1)]),(19,[(1,1,2)]),(19,[(2,0,2)]),(5,[]),(19,[(1,0,2)]),(11,[(2,0,1)]),(8,[]),(5,[(1,0,3)]),(4,[(0,0,2)]),(3,[(2,0,1)]),(11,[(2,2,1)]),(15,[(0,0,2)]),(5,[(0,0,2)]),(2,[(2,3,0)]),(5,[(2,0,1)]),(3,[(2,2,1),(1,4,5)]),(11,[(2,0,1),(2,2,4)]),(12,[(0,1,2),(2,0,4)]),(11,[(1,1,3)]),(4,[(1,0,1)]),(3,[(2,0,1),(2,2,5)]),(4,[(2,0,2),(1,1,5)]),(15,[(2,0,2)]),(3,[(0,0,2)]),(7,[(2,1,0)]),(24,[]),(11,[(2,2,1),(2,0,4)]),(3,[(0,0,2),(1,1,5)]),(14,[(0,2,3)]),(7,[(0,0,1)]),(3,[(1,1,4)]),(3,[(0,2,3),(1,1,5)]),(5,[(1,0,3),(2,0,1)]),(3,[(0,2,3),(2,0,1)]),(11,[(0,0,2),(1,1,4)]),(3,[(2,2,1)]),(11,[(2,2,3),(2,0,4)]),(9,[(2,0,1)]),(27,[(1,1,2)]),(3,[(1,0,1)]),(3,[(0,2,3)]),(30,[(1,1,2)]),(11,[(2,0,1),(1,2,4)]),(3,[]),(3,[(2,0,4)]),(3,[(1,0,4)]),(4,[(0,0,2),(1,4,5)]),(3,[(2,0,1),(2,3,5)]),(3,[(1,0,1),(0,2,5)]),(11,[(1,2,3),(0,0,4)]),(3,[(2,3,1)]),(3,[(2,3,4),(2,0,1)]),(3,[(2,2,1),(2,2,4)]),(3,[(2,2,4),(1,1,5)]),(3,[(2,2,4)]),(3,[(2,2,0)]),(3,[(0,2,3),(2,5,1)]),(5,[(0,2,4),(1,0,5)]),(3,[(1,0,1),(2,5,4)]),(20,[(1,0,2)]),(20,[(2,1,2),(1,0,2)]),(3,[(0,3,4),(2,0,1)]),(3,[(2,3,1),(2,0,1)]),(3,[(0,0,2),(2,5,1)]),(5,[(1,0,3),(0,0,2)]),(3,[(2,0,1),(2,3,5),(2,3,1)]),(3,[(2,2,1),(2,3,5)]),(20,[(1,1,2)]),(3,[(2,3,2),(2,0,1)]),(3,[(2,2,1),(2,4,5)]),(20,[(2,0,2)]),(3,[(2,3,4)]),(3,[(0,0,3)]),(3,[(2,2,0),(1,1,5)]),(2,[(1,2,3),(2,5,0)]),(3,[(0,1,3)]),(3,[(2,3,1),(1,1,4)]),(3,[(0,0,3),(2,5,1)]),(11,[(1,1,2),(2,2,3)]),(10,[(1,2,3)]),(11,[(2,2,1),(2,3,4)]),(20,[(2,0,2),(1,1,2)]),(3,[(2,3,2)]),(3,[(1,1,4),(0,2,5)]),(5,[(0,0,2),(2,4,5)]),(13,[(0,2,3)]),(4,[(2,0,2),(1,4,5)]),(11,[(2,0,2),(1,1,4)]),(7,[(1,1,3),(0,2,4)]),(19,[(2,0,2),(1,1,2)]),(3,[(2,0,1),(2,2,4)]),(3,[(2,0,1),(1,4,5)]),(3,[(2,0,1),(1,2,5)]),(4,[(0,0,1)]),(19,[(2,1,2)]),(11,[(2,2,1),(1,2,3)]),(21,[(0,1,2)]),(19,[(2,1,2),(1,0,2)]),(12,[(1,0,1),(1,1,3)]),(7,[(2,0,1)]),(3,[(0,2,3),(2,2,1)]),(3,[(0,0,1)]),(4,[(2,0,1),(1,2,5)]),(3,[(1,1,2),(0,3,5),(0,3,4)]),(3,[(0,2,3),(2,2,1),(2,3,6)]),(3,[(0,2,3),(2,0,5),(2,0,1)]),(3,[(2,2,1),(2,3,5),(2,3,1)]),(12,[(1,0,1),(2,1,3)]),(3,[(0,3,4)]),(3,[(2,3,0)]),(3,[(2,2,1),(2,3,4)]),(3,[(1,1,2),(2,3,4)]),(3,[(2,2,1),(0,3,4)]),(3,[(1,1,2),(0,3,4)]),(3,[(2,0,4),(0,2,3)]),(3,[(2,3,1),(2,2,1)]),(3,[(2,3,0),(2,2,1)]),(3,[(1,1,2),(2,3,0)]),(3,[(0,0,4)]),(3,[(1,0,4),(0,2,5)]),(3,[(1,0,4),(2,5,1)]),(3,[(0,2,3),(2,2,4),(1,1,6)]),(3,[(2,2,4),(2,0,5),(0,2,3)]),(3,[(2,2,4),(0,0,4)]),(3,[(2,2,4),(0,0,1)]),(3,[(1,2,4),(0,0,1)]),(11,[(0,2,3)]),(11,[(2,2,1),(2,2,3)]),(11,[(2,2,3),(1,1,4)]),(11,[(1,2,3),(2,4,1)]),(11,[(1,1,2),(1,2,3)]),(11,[(1,1,2),(2,2,1)]),(5,[(0,2,4),(0,0,2),(2,4,6)]),(3,[(0,2,3),(2,0,1),(1,4,6)]),(3,[(0,2,3),(1,1,5),(2,2,1)]),(3,[(2,1,4),(0,0,4)]),(3,[(2,3,1),(1,1,4),(0,3,6)]),(3,[(0,0,3),(1,1,2),(0,3,6)]),(3,[(0,0,2),(0,0,1)]),(3,[(0,0,2),(2,0,1)]),(3,[(0,0,1),(2,0,2)]),(7,[(1,0,3)]),(7,[(1,0,1)]),(3,[(2,2,4),(1,1,5),(0,0,1)]),(3,[(0,2,3),(1,1,5),(2,2,1),(2,3,7)]),(7,[(1,1,3),(0,0,4)]),(9,[(2,0,2)]),(7,[(1,0,1),(2,4,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,20,22,23,24,25,28,30,31,33,35,37,39,40,41,42,43,44,45,46,47,52,56,60],[0,2,4,6,16,18,19,21,26,27,29,32,34,36,38,48,49,50,51,53,54,55,57,58,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 191 191 (Nat.pow 2 28 - 1) 36 28 (Nat.pow 2 28) (mkRep 28 36) (Nat.pow 2 1008 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,2,3,6,5,4,8,7,10,13,12,11,9,16,15],[14,17,24,19,20,23,18,22,26,21,25,30,39,28,32,33],[27,34,29,36,41,37,38,40,46,31,42,49,44,50,51,56],[35,47,45,71,52,60,57,55,43,191,193,59,192,58,54,75],[64,194,195,200,203,196,199,202,201,65,63,327,53,207,208,204],[205,206,198,197,209,212,220,355,66,260,216,217,221,222,69,317],[48,339,210,235,219,225,282,237,234,238,309,244,243,262,252,214],[267,287,302,332,336,316,320,324,343,61,70,62,342,259,213,281],[278,326,218,227,232,239,356,242,273,280,284,303,294,318,319,315],[329,334,274,344,100,382,388,446,76,103,349,266,322,323,223,224],[372,236,233,328,312,241,247,245,246,268,270,269,271,257,258,256],[251,215,272,275,277,346,333,361,357,359,283,305,306,331,335,370],[371,295,299,297,301,81,364,365,367,338,514,616,425,80,557,429],[428,500,779,481,82,351,211,341,350,226,229,230,240,263,248,255],[254,249,250,253,279,285,307,310,289,354,291,366,293,353,325,373],[368,369,362,363,337,402,554,555,552,562,530,389,519,521,431,520],[398,405,400,416,397,794,72,430,498,473,605]]
def stop_d_3 : List (List Nat) := [[w16,w75,w6,w7],[w75,w6,w7,w31],[w75,w6,w7,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w16,w1,w75,w6,w5],[w16,w75,w4,w7,w0],[w16,w125,w6,w7,w0],[w16,w82,w6,w7,w0],[0x11110000dfdf0000,w2,w4,w7,w0],[w37,w1,w2,w6,w124],[w1,w75,w6,w5,w31],[w1,w75,w6,w5,w18],[w1,w194,w6,w5,w50],[w2,w83,w26,w6,w3],[w2,w75,w6,w7,w3],[w2,w26,w6,w7,w31],[w2,w26,w6,w7,w18],[w2,0xeeeeeeee20200000,w6,w7,w0],[w2,w165,w6,w7,w0],[w75,w4,w7,w0,w18],[w125,w6,w7,w0,w31],[w82,w6,w7,w0,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 13 [0x5ffd10f70eed0bed,0xfd10f0bfdede]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 18 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w16,w27,w26,w6,w5,w3],[w16,w151,w2,w4,w7,w0],[w16,w73,w2,w6,w7,w0],[w16,w60,w2,w6,w7,w0],[w16,w1,0xeeee0000e0e00000,w4,w5,w0],[w16,w1,w75,w4,w5,w0],[w16,w1,w26,w6,w5,w36],[w16,w1,w26,w6,w5,w23],[w16,w1,w26,w4,w5,w38],[w16,w1,0xeeeeeeeee0e00000,w6,w5,w0],[w16,w1,w115,w6,w5,w0],[w16,w1,w125,w6,w5,w0],[w16,w1,w82,w6,w5,w0],[w16,w152,w2,w4,w7,w0],[w16,w115,w4,w7,w0],[w16,w82,w4,w7,w0],[w98,w8,w1,w6,w5,w0],[w98,w17,w2,w4,w7,w0],[w98,w1,w2,w6,w7,w0],[w117,0xeeee0000eeee,w1,w2,w6,w5],[w117,w8,w1,w6,w5,w0],[w117,w1,w2,w6,w122,w0],[w117,w1,w2,w6,w7,w0],[0xcfceffee,w20,w1,w2,w6,w0],[0xcfceffee,w20,w1,w2,w4,w0],[0xdddd0000,w8,w28,w4,w7,w3],[w25,w73,w1,w2,w14,w0],[w25,w60,w1,w2,w14,w0],[w25,w1,w2,w95,w0,w3],[w25,w1,w2,w6,w7,w50],[w25,w1,w2,w30,w5,w50],[w25,w1,w2,w14,w50],[w25,w1,w26,w6,w5,w22],[w25,w1,w10,w6,w5,w50],[w11,w8,w28,w4,w7,w3],[w11,w73,w1,w2,w14,w0],[w11,w1,w26,w6,w5,w22],[0xf2f22222,w9,w2,w6,w7,w0],[w103,w9,w2,w6,w7,w0],[w103,w2,w28,w4,w7,w0],[w199,w9,w2,w4,w0,w3],[w199,w2,w10,w4,w0,w3],[w27,w37,w58,w2,w0,w3],[w27,w37,w35,w2,w0,w3],[w27,w1,w2,w14,w45,w3],[w27,w2,w95,w6,w0,w3],[w27,w2,w95,w4,w0,w3],[w27,w26,w6,w5,w3,w22],[w27,w10,w6,w5,w50,w3],[0xf02ff220f02ff22,w1,w2,w63,w0,w3],[w196,w20,w9,w2,w6,w3],[w196,w20,w2,w10,w6,w3],[w20,w19,w9,w2,w6,w3],[w20,w19,w2,w10,w6,w3],[w20,w9,w2,w63,w0,w3],[w20,w9,w2,w33,w0,w3],[w20,w9,w2,w78,w0,w3],[w20,w9,w2,w84,w0,w3],[w20,w48,w2,w6,w0,w3],[w20,w48,w2,w4,w0,w3],[w20,w55,w2,w6,w0,w3],[w20,w55,w2,w4,w0,w3],[w20,0x3f3b00003f3b0000,w1,w2,w6,w3],[w20,w93,w1,w2,w6,w3],[w20,w54,w1,w2,w6,w3],[w20,w54,w1,w2,w4,w3],[w20,w134,w1,w2,w0,w3],[w20,w97,w1,w2,w0,w3],[w20,w61,w2,w6,w0,w3],[w20,w61,w2,w4,w0,w3],[w20,w1,w2,0xcfce0000cfce0000,w6,w3],[w20,w1,w2,w52,w6,w3],[w20,w1,w2,w63,w0,w3],[w20,w1,w2,w33,w0,w3],[w20,w1,w2,w6,0xffff00000f0a0000,w3],[w20,w1,w2,w6,w45,w3],[w20,w1,w2,w6,w50,w3],[w20,w1,w2,w6,w0,w31],[w20,w1,w2,w6,w0,w18],[w20,w1,w2,w4,w0,w31],[w20,w1,w2,w4,w0,w18],[w20,w2,w26,w6,w4,w3],[w20,w2,w26,w6,w3],[0xf0affaacf8affaa,w1,w2,w6,w0,w3],[w19,w1,w2,w95,w6,w3],[0x11110000dfdf0000,w1,w2,w4,w5,w0],[w9,w2,w83,w6,w0,w3],[w9,w2,w6,w104,w0,w3],[w9,w2,w6,w7,w0,w31],[w9,w2,w6,w7,w0,w18],[w9,w154,w6,w7,w0,w3],[w9,w71,w6,w7,w0,w3],[w55,w37,w2,w6,w0,w3],[w55,w37,w2,w4,w0,w3],[w55,w2,0xd5d05500d5d05500,w6,w0,w3],[w55,w2,0xd5d05500d5d05500,w4,w0,w3],[w164,w56,w46,w4,w0,w3],[w164,w56,w10,w4,w0,w3],[w24,w2,w26,w6,w7,w3],[w13,w56,w1,w126,w0,w3],[w13,w2,w26,w6,w7,w3],[w119,w56,w1,w126,w0,w3],[w56,w1,w123,w4,w0,w3],[w56,w1,w43,w4,w0,w3],[w56,w126,w46,w4,w0,w3],[w56,w126,w10,w4,w0,w3],[w8,w198,w1,w4,w41,w3],[w8,w1,w6,w5,w0,0xffffffff31310000],[w8,w63,w28,w4,w7,w3],[0x3f2a00003f2a0000,w195,w1,w2,w6,w3],[w93,w37,w1,w2,w6,w3],[w163,w68,w2,w6,w0,w3],[w163,w1,w2,w52,w6,w3],[w163,w1,w2,w6,w0,w31],[w37,w68,w2,w6,w0,w3],[w37,w68,w2,w4,w0,w3],[w37,w1,w2,w52,w6,w3],[w37,w1,w2,w6,w0,w65],[w37,w1,w2,w6,w0,w116],[w37,w1,w2,w6,w0,w31],[w37,w1,w2,w6,w0,w18],[w37,w1,w2,w4,w0,w116],[w37,w1,w2,w4,w0,w31],[w37,w1,w2,w4,w0,w18],[0x55505500ddd0dd00,w1,w2,w6,w0,w3],[w198,w1,w2,w4,w41,w34],[w17,w2,w4,w7,w0,0xffffffff31313030],[0x55550000dfdf0000,w2,w4,w7,w0,w18],[0x5555555510100000,w2,w6,w7,w0,w31],[w159,w2,w6,w7,w0,w18],[w68,w2,w26,w6,w5,w3],[w81,w1,w2,w14,w45,w3],[w81,w2,w26,w6,w5,w3],[0xaaaaaaaa20200000,w2,w6,w7,w0,w31],[w160,w2,w6,w7,w0,w18],[w73,w1,w2,w6,w5,w45],[w1,w12,w4,w7,w102],[w1,w2,w197,w6,w122,w3],[w1,w2,0xcf8a0000cf8a0000,w83,w6,w3],[w1,w2,w83,w52,w6,w3],[w1,w2,w83,w121,w6,w0],[w1,w2,w83,w6,w0,w31],[w1,w2,w95,w0,w3,w36],[w1,w2,w75,w6,w5,w3],[w1,w2,w26,w6,w5,w31],[w1,w2,w26,w6,w5,w18],[w1,w2,0xeeeeeeee20200000,w6,w5,w0],[w1,w2,w165,w6,w5,w0],[w1,w2,w6,w5,0xffff000031310000,w0],[w1,w2,w6,0xffaa00000f0a0000,w104,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 138 [0xb660ffd0b0b690df,0x70df6480dfed10f0,0xdf6480df6cc62bc,0xed60fedfdcc62bc7,0xb220b0b7e60e0b22,0x6766260f0b10f0b3,0xfe5f449b0e46e5f6,0x6c80df10e9b466e5,0x5f16c80dfb0fe5f1,0xf623b3bcc162b16e,0x4e060e0d80dfd80d,0x80f066c66c70f1e6,0xf7780e0690f86c0f,0xb6b67b0b2a0f77a0,0x1c0b3b3b731f21f7,0xfedd0f0a3b3b0b0b,0x6151f41f90fc0]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w1,w2,w6,w104,w45,w3],[w1,w2,w6,0xffaaffaacf8affaa,w0,w3],[w1,w2,w6,w7,w124],[w1,w2,w6,w14,w124],[w1,w2,w78,w5,w0,w31],[w1,w2,w78,w5,w0,w18],[w1,w74,w6,w5,w50,w3],[w1,w75,w4,w5,w0,w18],[w1,w26,w4,w5,w77,w23],[w1,w194,w6,w5,w0,w22],[w1,w115,w4,w5,w77,w0],[w1,w125,w6,w5,w0,w31],[w1,w82,w6,w5,w0,w18],[w2,w83,w10,w6,w0,w3],[w2,0xdddd0000d0d00000,w4,w7,w0,w3],[w2,w28,w4,w162,w7,w3],[w2,w28,w4,w7,w38,w3],[w2,w28,w4,w7,w0,0xffffffff0d0d0000],[w2,w28,w4,w7,w0,w18],[w2,0xddddddddd0d00000,w6,w7,w0,w3],[w2,w153,w6,w7,w0,w3],[w2,w75,w4,w7,w0,w3],[w2,w26,w6,w39,w7,w3],[w2,w26,w6,w32,w7,w3],[w2,w26,w4,w41,w7,w3],[w2,w26,w4,w7,w0,w18],[w2,w165,w4,w7,w0],[w2,w125,w6,w7,w0,w3],[w2,w82,w6,w7,w0,w3],[w2,w10,w6,w7,w0,w31],[w2,w10,w6,w7,w0,w18],[w71,w28,w4,w7,w0,w3],[w82,w4,w7,w0,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 18) (nx := stop_x_4) (decHints stop_P 69 [0xe7447a0f774771e8,0xe5f160b71f61f141,0x71f31f81f21f6b0f,0x88d0f10f20b2280f,0xb21e3b20b90f0b20,0xfd251f70f0b0b223,0xf41fc0fd0f60fd0f,0xe231f0e261f51f90,0x3b0b0]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 183 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0x30300000,w1,w2,w6,w7,w0,w3],[w106,w17,w2,w4,w7,w0,w3],[w106,w1,w2,w6,w7,w0,w3],[w44,w25,w1,w2,w14,w0],[w44,w1,w2,w6,w5,w45],[w16,w27,w10,w6,w5,w0,w3],[w16,w20,w1,w2,w6,w0,w3],[w16,w20,w1,w2,w4,w0,w3],[w16,w150,w1,w4,w5,w38,w0],[w16,w17,w2,w4,w7,w0,w23],[w16,w151,w1,w2,w4,w5,w0],[w16,w73,w1,w2,w6,w5,w0],[w16,w60,w1,w2,w6,w5,w0],[w16,w60,w2,w4,w7,w0],[w16,w1,w152,w2,w4,w5,w0],[w16,w1,w2,w6,w7,w0,w36],[w16,w1,w2,w6,w7,w0,w23],[w16,w1,w2,w4,w179,w7,w0],[w16,w1,w2,w4,w7,w38,w0],[w16,w1,w2,w30,w5,w0,w36],[w16,w1,w2,w14,w0,w36],[w16,w1,w2,w14,w0,w23],[w16,w1,w74,w6,w5,w0,w3],[w16,w1,w26,w6,w4,w5,w3],[w16,w1,w26,w6,w5,w3],[w16,w1,w26,w4,w5,w0,w23],[w16,w1,w115,w4,w5,w0],[w16,w1,w82,w4,w5,w0],[w16,w1,w10,w6,w5,w0,w36],[w16,w1,w10,w6,w5,w0,w23],[w16,w1,w10,w4,w5,w38,w0],[w16,w10,w4,w7,w0,w23],[w98,w8,w1,w4,w5,w0],[w98,w17,w1,w2,w4,w5,w0],[w98,w1,w2,w6,w5,w0],[w98,w1,w2,w4,w5,w0,w166],[w98,w1,w2,w4,w7,w0],[w117,w27,w1,w2,w6,w5,w0],[w117,w1,w2,w74,w6,w5,w0],[w117,w1,w2,w6,w5,w0],[0xcfcecfce,w1,w2,w4,w7,w0],[0xcfcf0000,w1,w2,w4,w7,w0],[0xcfcfcccc,w19,w1,w2,w7,w0],[0xcfcfcccc,w1,w2,w4,w7,w0],[0xdddd0000,w8,w1,w28,w4,w5,w3],[0xdddd0000,w2,w28,w4,w7,w0,w3],[w62,w9,w2,w4,w7,w0],[w25,w27,w1,w2,w14,w0,w3],[w25,w20,w1,w2,w6,w0,w3],[w25,w20,w1,w2,w4,w0,w3],[w25,w9,w1,w2,w14,w0,w3],[w25,w9,w2,w6,w7,w0,w3],[w25,w9,w2,w30,w5,w0,w3],[w25,w24,w1,w2,w7,w0,w3],[w25,w133,w1,w2,w5,w0,w3],[w25,w81,w1,w2,w14,w0,w3],[w25,w73,w1,w2,w6,w5,w0],[w25,w60,w1,w2,w6,w5,w0],[w25,w1,w2,w26,w6,w5,w3],[w25,w1,w2,w6,w5,w50],[w25,w1,w2,w6,w104,w0,w3],[w25,w1,w2,w6,w7,w45,w3],[w25,w1,w2,w6,w7,w0,w22],[w25,w1,w2,w78,w5,w0,w3],[w25,w1,w2,w30,w5,w45,w3],[w25,w1,w2,w30,w5,w0,w22],[w25,w1,w2,w39,w7,w0,w3],[w25,w1,w2,w14,w45,w3],[w25,w1,w2,w14,w0,w22],[w25,w1,w2,w14,w0,w36],[w25,w1,w2,w14,w0,w23],[w25,w1,w10,w6,w5,w0,w22],[w11,w27,w1,w2,w14,w0,w3],[w11,w20,w1,w2,w6,w0,w3],[w11,w20,w1,w2,w4,w0,w3],[w11,w72,w8,w4,w7,w0,w3],[w11,w9,w8,w4,w7,w0,w3],[w11,w9,w2,w6,w7,w0,w3],[w11,w13,w17,w2,w7,w0,w3],[w11,w8,w1,w28,w4,w5,w3],[w11,w8,w1,w26,w4,w5,w3],[w11,w8,w1,w41,w5,w3],[w11,w17,w2,w4,w7,w0,w22],[w11,w17,w2,w32,w7,w0,w3],[w11,w73,w1,w2,w6,w5,w0],[w11,w1,0xc0d0c0d0c0d0c0d0,w2,w7,w0,w3],[w11,w1,w2,w26,w6,w5,w3],[w11,w1,w2,w6,w7,w0,w22],[w11,w1,w2,w78,w5,w0,w3],[w11,w1,w2,w41,w7,w0,w3],[w11,w1,w2,w14,w0,w22],[w11,w1,w2,w14,w0,w36],[w11,w1,w26,w4,w5,w0,w22],[w11,w1,w10,w6,w5,w0,w22],[w11,w2,w28,w4,w7,w0,w3],[w11,w2,w112,w4,w7,w0,w3],[w11,w10,w4,w7,w0,w22],[0xf2f22222,w9,w1,w2,w6,w5,w0],[0xf2f22222,w1,w2,w6,w5,w0],[w103,w9,w1,w2,w6,w5,w0],[w103,w9,w2,w4,w5,w0,w166],[w103,w9,w2,w4,w7,w0],[w103,w1,w2,w28,w4,w5,w0],[w103,w1,w2,w4,w42,w0],[0xf3f30000,w1,w2,w4,w7,w0],[0xf3f3f0f0,w8,w1,w4,w7,w0],[w88,w9,w2,w4,w7,w0],[0xfcfccccc,w1,w2,w6,w7,w0,w3],[w111,w17,w2,w4,w7,w0,w3],[w111,w1,w2,w6,w7,w0,w3],[w15,w48,w2,w4,w7,w0],[w15,w29,w1,w2,w5,w45],[w15,w29,w1,w2,w5,w38],[w15,w178,w1,w2,w4,w5,w38],[w15,w87,w2,w4,w7,w0],[w15,w61,w2,w4,w7,w0],[w15,w131,w2,w4,0xffaaffaaff22ffaa,w0],[w15,w131,w2,w4,w7,w0],[w15,w131,w10,w4,w5,w0],[w15,w60,w2,w4,w7,w0],[w15,0xaaaaaaaaa0a0aaaa,w2,w4,w7,w0],[w15,w1,w2,w43,w4,w7,w0],[w15,w1,w2,w4,w104,w0],[w15,w1,w2,w4,0xffaaffaa3322ffaa,w0],[w15,w1,w2,w4,w7,w45],[w15,w1,w2,w4,w7,w77],[w15,w1,w2,w4,w7,w50],[w15,w1,w2,w4,w7,w38],[w15,w1,w10,w4,w5,w77],[w15,w1,w10,w4,w5,w50],[0x500050c0d0c0d0,w1,w2,w4,w7,w0,w3],[w199,w1,w2,w4,w0,w3],[w27,w9,w2,w6,w14,w0,w3],[w27,w9,w2,w4,w14,w0,w3],[w27,w37,w2,w6,w0,w3],[w27,w37,w2,w4,w0,w3],[w27,w54,w2,w6,w5,w3],[w27,w1,w58,w2,w14,w0,w3],[w27,w1,w35,w2,w14,w0,w3],[w27,w1,w2,w197,w6,w5,w3],[w27,w1,w2,w52,w6,w5,w3],[w27,w1,w2,w6,w5,w45,w3],[w27,w1,w2,w6,w5,w50,w3],[w27,w1,w2,w6,w5,w0,w31],[w27,w1,w2,w6,w5,w0,w18],[w27,w113,w2,w6,w5,w3],[w27,w2,w26,w6,w4,w5,w3],[w27,w2,w26,w6,w5,w3],[w27,w10,w6,w5,w0,w3,w22],[0xa0aaaaaceceeeee,w1,w2,w6,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 831 [0x1c3b001c1c3b14f0,0x6bfcfc2e6b9b0e6b,0xe6b1e12efc6b9b6b,0xed690df6b6b6612,0xf21c0e16e1f0624f,0xfd1c0f10f10b0b41,0xf0e0b4e3b60f390f,0xf23b10f20c2e0b61,0x1c6fd61c2241f260,0x3b263b0b226660f6,0xe9b0e416480df3b,0x466c70dfc70df6b4,0xb40e9b2e46b40e9b,0x2b11446b0e43ecc6,0xd1e30e7d3371fcc6,0x70df5e7d67d7ded7,0x1f70f61f5f381f81,0xf2b221a9f2e1b0f7,0xd0f2b2270f1e2b51,0xd61f0d0b0b10e211,0x80df190f0da0f0d0,0x62bc70df80f81f64,0xf70f261ccd0f71f,0x60e0b2660b223b2b,0xb0b16e60e251f20e,0xf62f131f221f2210,0xb110e6b21f18d91,0xc1e0b3b0b0b16b21,0xda1f291f23b31f20,0x58d34f62f172f518,0xb3b0b0b20e6bb9f,0x3b3b0b0e3b4e1c1e,0xe21c21c0e3b5efb,0x1c1e0b3b0b0b2e1c,0x5e6f1f60bf1f204e,0x606f6676682f4e02,0x844f66b9b92f9b6,0x616f9b9b1e63b54f,0x2f77364f6b679b6,0x7b1026f074f7731,0x6f118e4fc136f6fc,0xb41e18db1f412f14,0x66c9f011e49b22f9,0x9bb1f6673b676c9f,0x16f412f16e5f169b,0xb9b69b9b40e9b0e4,0x5fe5f1e49b2e40e6,0x3e9b6b6b450df66e,0xe470e46b6b22f6b,0xe473e41e702f677,0x1d9f0e41e774f677,0x46fe5f336f6c80df,0xf28606f0676682f4,0x3b88b2fa2f3b3ba2,0xe0b20e11e36a2f66,0x6e9f77164f271e41,0x6673bcc184f62b16,0x40b60b0b3b9b9b3b,0xb0e45ecc440e9b0e,0xf6772e40e70e40e9,0x184f16110e41e7e9,0xf856f1cc184f62b1,0x6225e61e23e682a2,0x112e54e0df8d711e,0x1f9f9712e70e58d7,0x2eb0df0e23b8b8b2,0xaf12f9f23b220af,0x81e7c1e70e20e721,0x81e7c4e023e606fe,0x775e5661e9b3e55e,0x81e7c61d1d0e8b6b,0x8e8a0b0b5e83e65e,0xe6c3ea2e355e83e6,0x62e6c4e6a60e6c62,0x8b0e60a4e6a60e6c,0x61e8b2e69e8be63e,0x2e8b665e87e60e3b,0xe66e6c0e60e8b66,0xe32e50e66c6c0e7,0x6d66d65e53e0b686,0xf94f1e700200e10e,0x2f0466f047e77e0d,0x70e63e776f0e07c,0x1e7000e63e7d2f0e,0xf86f71d2f0976f08,0x2f51ec9b8aba280d,0xca4f1589b1b51df8,0x7b0442200fb1cfb1,0xde2f0e01e7b1e07b,0xfe2fd80df07b1e0e,0x5a4]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w57,w37,w1,w2,w6,w0,w3],[w92,w37,w1,w2,w6,w0,w3],[w92,w37,w1,w2,w4,w0,w3],[0xd0d00000d0d0000,w2,w28,w4,w7,w0,w3],[w155,w24,w1,w2,w5,w0,w3],[w155,w13,w1,w2,w5,w0,w3],[0xf02ff220f02ff22,w9,w1,w2,w6,w0,w3],[w196,w20,w1,w2,w6,w3],[w20,w19,w1,w2,w6,w3],[w20,w9,w1,w2,w6,w0,w3],[w20,w9,w1,w2,w4,w0,w3],[w20,w9,w2,w6,w4,w0,w3],[w20,w9,w2,w6,w0,w3],[w20,w9,w2,w4,w0,w3],[w20,w24,w1,w2,w6,w0,w3],[w20,w24,w1,w2,w4,w0,w3],[w20,w13,w1,w2,w6,w0,w3],[w20,w13,w1,w2,w4,w0,w3],[w20,w49,w1,w2,w6,w0,w3],[w20,w49,w1,w2,w4,w0,w3],[w20,w67,w1,w2,w6,w0,w3],[w20,w67,w1,w2,w4,w0,w3],[w20,w21,w1,w2,w6,w0,w3],[w20,w21,w1,w2,w4,w0,w3],[w20,w1,w58,w2,w6,w0,w3],[w20,w1,w58,w2,w4,w0,w3],[w20,w1,w35,w2,w6,w0,w3],[w20,w1,w35,w2,w4,w0,w3],[w20,w1,0xc0c40044c0c40044,w2,w6,w0,w3],[w20,w1,0xc0c40044c0c40044,w2,w4,w0,w3],[w20,w1,w2,0xcfceffeecfceffee,w6,w0,w3],[w20,w1,w2,0xcfceffeecfceffee,w4,w0,w3],[w20,w1,w2,w6,w0,w3,0xffffffff0f0affaa],[w20,w1,w2,w6,w0,w3,w22],[w20,w1,w2,w4,w0,w3,0xffffffff0f0affaa],[w20,w1,w2,w4,w0,w3,w22],[w20,w2,w10,w6,w4,w0,w3],[w20,w2,w10,w6,w0,w3],[w20,w2,w10,w4,w0,w3],[w19,w9,w1,w2,w6,w14,w3],[w19,w9,w2,w6,w30,w5,w3],[w19,w9,w2,w6,w7,w3],[w19,0x2a2a22222a2a2222,w2,w7,w0,w3],[w19,w48,w2,w7,w0,w3],[w19,w37,w1,w2,w6,w3],[w19,w61,w2,w7,w0,w3],[w19,w1,w2,w7,w0,w18],[w19,w2,w10,w6,w7,w3],[w86,w8,w12,w4,w7,w3],[0x1f1f00001f1f0000,w1,w2,w6,w5,w3],[w72,w8,w12,w4,w7,w3],[w72,w8,w28,w4,w7,w3],[w9,w24,w2,w6,w7,w0,w3],[w9,w13,w2,w6,w7,w0,w3],[w9,w8,w28,w4,w7,w3],[w9,w1,w2,w95,w6,w0,w3],[w9,w1,w2,w95,w4,w0,w3],[w9,w1,w2,w6,w5,w0,w31],[w9,w1,w2,w6,w5,w0,w18],[w9,w1,w2,w14,w0,w3,w36],[w9,w1,w154,w6,w5,w0,w3],[w9,w1,w71,w6,w5,w0,w3],[w9,w12,w33,w4,w7,w0,w3],[w9,w2,w63,w6,w7,w0,w3],[w9,w2,w63,w4,w7,w0,w3],[w9,w2,w33,w53,w7,w0,w3],[w9,w2,w33,w6,w7,w0,w3],[w9,w2,w33,w4,w7,w34,w0],[w9,w2,w53,w84,w7,w0,w3],[w9,w2,w6,w78,w7,w0,w3],[w9,w2,w6,w84,w7,w0,w3],[w9,w2,w6,w39,w7,w0,w3],[w9,w2,w6,w32,w7,w0,w3],[w9,w2,w6,w7,w0,w3,w80],[w9,w2,w6,w7,w0,w3,w36],[w9,w2,w6,w7,w0,w3,w23],[w9,w2,w4,w162,w7,w0,w3],[w9,w2,w4,w78,w7,w0,w3],[w9,w2,w4,w190,w7,w0,w3],[w9,w2,w4,w41,w7,w0,w3],[w9,w2,w4,w179,w7,w0,w3],[w9,w2,w4,w7,w38,w0,w3],[w9,w2,w4,w7,w0,w18],[w9,w2,w30,w5,w0,w3,w36],[w9,w71,w4,w7,w0,w3],[w9,w33,w46,w4,w5,w0,w3],[0x22222222f2f22222,w1,w2,w6,w5,w0,w3],[w51,w12,w94,w4,w135,w0,w3],[w51,w12,w94,w4,w7,w0,w3],[w51,w94,w46,w4,w5,w0,w3],[w51,w123,w4,w5,w0,w3],[0x2a2a0a0a2a2a0a0a,w8,w4,w7,w0,w3],[w48,w8,w4,w7,w0,w3],[w48,w1,w2,w6,w14,w0,w3],[w48,w1,w2,w4,w14,w0,w3],[w48,w2,w53,w4,w7,w0,w3],[w48,w2,w6,w4,w7,w0,w3],[w48,w2,w6,w30,w5,w0,w3],[w48,w2,w6,w7,w0,w3],[w48,w2,w4,w30,w5,w0,w3],[w48,w2,w4,w7,w34,w0],[w55,w1,w2,w6,w14,w0,w3],[w55,w1,w2,w4,w14,w0,w3],[w55,w2,w6,w4,0xff2affaaff2affaa,w0,w3],[w55,w2,w6,w4,w7,w0,w3],[w55,w2,w6,w30,w5,w0,w3],[w55,w2,w6,0xff2affaaff2affaa,w0,w3],[w55,w2,w6,w7,w0,w3],[w55,w2,w6,w14,w0,w3],[w55,w2,w4,w30,w5,w0,w3],[w55,w2,w4,w14,w0,w3],[0x2f2f00002f2f0000,w1,w2,w6,w5,w3],[w164,w56,w1,w12,w4,w0,w3],[w164,w56,w1,w2,w4,w0,w3],[w24,w163,w1,w2,w6,w0,w3],[w24,w37,w1,w2,w6,w0,w3],[w24,w37,w1,w2,w4,w0,w3],[w24,w1,w2,w83,w6,w0,w3],[w24,w1,w2,w52,w6,w7,w3],[w24,w1,w2,w121,w6,w7,w0],[w24,w1,w2,w26,w6,w5,w3],[w24,w1,w2,w6,w7,w0,w31],[w24,w1,w2,w78,w5,w0,w3],[w24,w1,w2,w7,w0,w3,w36],[w24,w1,w4,w41,w5,w34],[w24,w2,w10,w6,w7,w0,w3],[0x30300000ffff0000,w13,w1,w2,w4,w7,w0],[w13,w56,w1,w4,w0,w3],[w13,w37,w1,w2,w6,w0,w3],[w13,w37,w1,w2,w4,w0,w3],[w13,w17,w2,w96,w4,w7,w0],[w13,w17,w2,w4,w7,w0,w18],[w13,w17,w2,w7,w0,w3,w23],[w13,w1,w2,w96,w6,w7,w0],[w13,w1,w2,w26,w6,w5,w3],[w13,w1,w2,w6,w7,w0,w18],[w13,w1,w2,w78,w5,w0,w3],[w13,w1,w2,w7,w38,w0,w3],[w13,w2,w28,w4,w7,w0,w3],[w13,w2,w26,w4,w7,w0,w3],[w13,w2,w10,w6,w7,w0,w3],[w119,w56,w1,w4,w0,w3],[0x3131303031313030,w17,w2,w4,w7,w0,w3],[w133,w1,w2,w5,w0,w3,w36],[w56,w21,w1,w12,w4,w0,w3],[w56,w21,w1,w2,w4,w0,w3],[w56,w1,w126,w12,w4,w0,w3],[w56,w1,w126,w2,w4,w0,w3],[w56,w46,w4,w0,w3],[w56,w10,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 688 [0xf0776f2f776431df,0xe0726661dfb4f696,0xa6fc4f6e01af70,0xe80013f03f3e077,0x801df70e8002af7,0xbba6f008813f0e,0xebb13f1ebbc6fb6f,0xbbd6f3af00bb0880,0xf6fbc6e6f23fbc5e,0x32f617f607f23f06,0x7f7bb732f27f7bb7,0xf2e047f0e04af003,0xf57f0ab047f2e04a,0x5af06af033f0ab5a,0x33f08af057f07af0,0x7f643f6ab501dfab,0xf06653f66901df66,0xe0bb0c4f0003f77,0xe603f1e6d4f1e6,0xbbbb87f7ae6bb0,0xe8213fbbbb200bb2,0x82e621e71e08e828,0xb3b20e1c0e21c25e,0x3f6e6223e01c1c23,0x20e086e0bbbb2200,0x800220e822e0440e,0xf0a4e0b882e21e08,0x26e4f3b069af3b97,0xf07073e0b82e202e,0x4a7f9affb1c4951d,0x69b6bb7f7e4ffb1c,0xc6f280b2f4044f40,0xdf680b6fd6f20080,0x61dfa6f9f63af4e0,0x203bb4f06c7fa68,0x202028b68008b68,0x7fc1f22820b7e0df,0xcb0df2e28b0203bd,0xb2e4f23b0b2e7f2,0x6f2ab0df0e20063b,0x50718b0b2b2f26c5,0x7e8005e40ea1001,0xad00f0ad00f07e80,0xfad3e800ad27afad,0x5e800ad31ead226a,0xf0f7fad00f0a0b,0x33fad233fadf4fad,0x2257fad5e8518ad2,0x2257fad3e8001ead,0xf4484adadaaf2ead,0xdfad518ad31e450d,0x1e450df3eade11,0xc0763f66c7442244,0x5f73f088021df66,0xfbaf08f0886031df,0x6931df18f0886ca,0xfab7728f83fa41df,0x3b28f61c3b6ca41d,0xf338f07b10141df0,0x951df66c83f1c3da,0x4410e70b0b5e4665,0xb6daf8648f3beaf0,0xe3b6abab881e00e3,0xeab221df3bebeb60,0x731dfbaf0ab0e3b1,0xb661c661c6a31df6,0x7f63b3bfaf393f13,0xe26e7f6c3b63b5a,0x658f3b0faf2860bf,0x3b6abab881e0faf8,0xab421df3bebeb60e,0x172642f0ab0e3b1e,0x90e80df1bfe80df8,0x1df0868f800815f9,0x221df08821df8042,0xfe668f3b3b63f1e0,0xdf3b3b021df1e016,0x16fe6821]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w8,0xa2a2a0a0a2a2a0a0,w4,w7,w0,w3],[w8,w87,w4,w7,w0,w3],[w8,0xaaaaaaaa22220000,w4,w7,w0,w3],[w8,w61,w4,w7,w0,w3],[w8,w60,w4,w7,w0,w3],[w8,w1,w83,w4,w0,w3],[w8,w1,w52,w4,w89,w3],[w8,w1,w52,w4,w7,w3],[w8,w1,w63,w28,w4,w5,w3],[w8,w1,0xdcdc0000dcdc0000,w4,w5,w3],[w8,w1,w28,w4,0xff22ff00ff22ff00,w3],[w8,w1,w28,w4,w42,w3],[w8,w1,w28,w4,w7,w3],[w8,w1,w189,w4,w5,w3],[w8,w1,w193,w4,w5,w3],[w8,w1,w4,w41,w7,w3],[w8,w1,w4,w41,w161,w3],[w8,w1,w4,w5,w177,w3],[w8,w1,w4,w5,w186,w3],[w8,w1,w4,w5,w0,0xffffffff20200000],[w8,w1,w4,w5,w0,w188],[w8,w1,w4,w5,w0,0xffffffff31310000],[w8,w1,w4,w89,w0,w31],[w8,w1,w4,w7,w50,w3],[w8,w1,w4,w7,w0,w65],[w8,w1,w4,w7,w0,w31],[w8,w1,w4,w7,w0,w18],[w8,w2,w28,w4,w7,w3],[w8,w2,w26,w4,w7,w3],[w8,w28,w4,w7,w3],[w8,w26,w4,w7,w3],[0x3333333330300000,w1,w2,w6,w7,w0,w3],[w107,w17,w2,w4,w7,w0,w3],[w107,w1,w2,w6,w7,w0,w3],[0x3a3a0a0a3a3a0a0a,w1,w2,w6,w5,w0,w3],[0x3a3a2a2a3a3a2a2a,w1,w2,w6,w5,w0,w3],[0x3a3aaaaa3a3aaaaa,w1,w2,w6,w5,w0,w3],[0x3c3c0c0c3c3c0c0c,w1,w6,w5,w0,w3],[0x3c3ccccc3c3ccccc,w1,w6,w5,w0,w3],[0x3c3ccccc3c3ccccc,w1,w4,w5,w0,w3],[0x3c3cfcfc3c3cfcfc,w1,w6,w5,w0,w3],[w195,w1,w2,w6,w4,w0,w3],[w195,w1,w2,w6,w0,w3],[w93,w1,w2,w6,w30,w5,w3],[w93,w1,w2,w6,w7,w3],[w93,w1,w2,w6,w14,w3],[w93,w1,w6,w39,w5,w3],[w29,w1,w12,w5,w38,w3],[0x50505050d0d0d0d0,w1,w2,w5,w0,w18],[w37,w1,w58,w2,w6,w0,w3],[w37,w1,w58,w2,w4,w0,w3],[w37,w1,w35,w2,w6,w0,w3],[w37,w1,w35,w2,w4,w0,w3],[w37,w1,w2,w6,w39,w0,w3],[w37,w1,w2,w6,w32,w0,w3],[w37,w1,w2,w4,w39,w0,w3],[w198,w1,w2,w4,w41,w0,w3],[w178,w1,w12,w4,w5,w38,w3],[w17,0x7070303070703030,w2,w4,w7,w0,w3],[w17,w97,w2,w4,w7,w0,w3],[w17,w1,w2,w4,w5,w0,0xffffffff31313030],[w17,w1,w2,w4,w7,w0,w65],[w17,w1,w2,w4,w7,w0,w18],[w17,w2,w71,w4,w7,w0,w3],[w17,w2,w90,w4,w7,w0,w3],[w17,w2,w192,w4,w7,w0,w3],[w17,w2,w33,w4,w7,w0,w3],[w17,w2,w43,w4,w7,w0,w3],[w17,w2,w191,w4,w7,w0,w3],[w17,w2,w109,w4,w7,w0,w3],[w17,w2,w4,w7,w0,w3,w18],[w17,w2,w4,w7,w0,w65],[w17,w2,w4,w7,w0,w18],[w151,w2,w4,w7,w0,w3],[0x55550000dddd0000,w2,w4,w7,w0,w3],[0x55550000ddddcccc,w2,w4,w7,w0,w3],[0x55550000dfdf0000,w1,w2,w4,w5,w0,w18],[0x5555555510100000,w1,w2,w6,w5,w0,w31],[w159,w1,w2,w6,w5,w0,w18],[w159,w2,w4,w7,w0,w18],[0x5a5aaaaa5a5aaaaa,w2,w6,w5,w0,w3],[0x5a5aaaaa5a5aaaaa,w2,w4,w5,w0,w3],[0x5d5d00005d5d0000,w2,w4,w7,w0,w3],[0x5d5d0c0c5d5d0c0c,w2,w4,w7,w0,w3],[w54,w1,w2,w6,w4,w7,w3],[w54,w1,w2,w6,0xffa0ff00ffa0ff00,w3],[w54,w1,w2,w6,w59,w3],[w54,w1,w2,w6,w7,w3],[w54,w1,w2,w6,w14,w3],[w54,w2,w6,w30,w5,w3],[w134,w1,w2,w6,w7,w0,w3],[w134,w1,w2,w4,w7,w0,w3],[w97,w1,w2,w53,w7,w0,w3],[w97,w1,w2,w6,w7,w0,w3],[0x7770770077707700,w1,w2,w6,w0,w3],[0x7770770077707700,w1,w2,w4,w0,w3],[w105,w1,w2,w6,w14,w0,w3],[w68,w1,w2,w52,w6,w5,w3],[w68,w1,w2,w121,w6,w5,w0],[w68,w1,w2,w6,w5,w0,w31],[w68,w1,w2,w6,w89,w0,w3],[w68,w1,w2,w6,w14,w0,w3],[w68,w1,w2,w4,w14,w0,w3],[w68,w2,w10,w6,w5,w0,w3],[w132,w1,w2,w6,w14,w0,w3],[w132,w1,w2,w4,w14,w0,w3],[w132,w2,w6,w7,w0,w3],[w87,w1,w2,w6,w14,w0,w3],[w87,w2,w6,w7,w0,w3],[w87,w2,w4,w7,w34,w0],[0xaaaa0000a0a00000,w1,w12,w4,w5,w38,w3],[w40,w1,w2,w4,w41,w161,w3],[w40,w2,w4,w41,w7,w3],[w40,w2,w4,w7,w0,w65],[w40,w2,w4,w7,w0,w18],[w127,w1,w2,w6,w14,w0,w3],[w81,w1,w2,w6,w5,w45,w3],[w81,w1,w2,w6,w181,w0,w3],[w81,w1,w2,w6,w14,w0,w3],[w81,w1,w2,w4,w14,w0,w3],[w81,w2,w10,w6,w5,w0,w3],[0xaaaaaaaa20200000,w1,w2,w6,w5,w0,w31],[w160,w1,w2,w6,w5,w0,w18],[w160,w2,w4,w7,w0,w18],[w61,w1,w2,w6,w14,w0,w3],[w61,w2,w53,w4,w7,w0,w3],[w61,w2,w6,w4,w7,w0,w3],[w61,w2,w6,w30,w5,w0,w3],[w61,w2,w6,w7,w0,w3],[w73,w1,w2,w6,w14,w0,w3],[w73,w1,w2,w4,w14,w0,w3],[w73,w1,w2,w14,w0,w3,w36],[w73,w2,w6,w7,w0,w3],[w60,w1,w2,w6,w14,w0,w3],[w60,w12,w4,w7,w0,w3],[w60,w2,w6,w7,w0,w3],[w1,0xaaaaaaaafafaaaaa,w2,w6,w5,w45,w3],[w1,w113,w2,w5,w38,w3],[w1,w183,w2,w52,w6,w5,w3],[w1,w183,w2,w6,w5,w0,w31],[w1,0xc4c44444c4c44444,w2,w6,w122,w0,w3],[w1,0xcacaaaaacacaaaaa,w2,w6,w5,w0,w3],[w1,0xcacaaaaacacaaaaa,w2,w4,w5,w0,w3],[w1,0xcacaeaeacacaeaea,w2,w6,w5,w0,w3],[w1,0xcacafafacacafafa,w2,w6,w5,w0,w3],[w1,w130,w43,w4,w7,w0,w3],[w1,w12,w94,w4,w135,w0,w3],[w1,w12,w94,w4,w7,w0,w3],[w1,w12,w33,w4,w42,w0,w3],[w1,w12,w33,w4,w7,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 764 [0xe81e207e8007e800,0x62e260e26e81e206,0x3e26e32f0e26623e,0x1e3b2884e2421e4,0x42440e21e07b78f2,0x3ebb1e203ebb1e2,0x2001e602e20204e2,0x74e2442244001e42,0x2e788f71e4770b1e,0xa2535e21e43e2744,0x1df22111e422114e,0x42442240e210b2a2,0xb0e2ce862664e20e,0xefb0e21e1c0b22ef,0xebb220e01e1c0b22,0xb0b261ebb1e201,0x2009e61e23e0221e,0xa2278f2e7c002e28,0x261ebbaf1fa61ebb,0xfe62e21e01e62a2f,0x71c0a1c201c0a11,0x3e48747443307107,0x115113e487474433,0x3e4874711332e874,0xe8c21df001e83b00,0x1e2518bc883b3b4,0xe45af0ebc722e820,0x4111e280e498fbc1,0x6110e30f6b771e14,0xf4421224452e16,0xf98f76ff7f080,0x1e7098f0d2f9f4f0,0xd1da3f570df088f0,0xc3e231f62e242f61,0x1e73e82277220b01,0x5e1c0b0b220c0c22,0xe610f0e6221e622,0x42104fe6223e62e7,0xb22b3f35f0b25f11,0xb3f0b3b0e8b0b3b0,0xe40e073b0b3b0b3b,0xe7005e722776e073,0x4400442047f70e09,0xa1e00ea44004420,0x1e00e404af0e6007,0x32f027f232f05e7,0x46b6b1e41e037f20,0x8ab8040ecc1e4004,0x73f80fb1cb70df9b,0x41df7b18f8008f80,0x6e73e8007077071,0xb5e8005e73e8007,0x2e21b77a75d76b17,0x270e2770b2e71e27,0x1c0b21c21c0e26e8,0x16f551ec9b16043e,0x6f7b660466046604,0x3ffb1c433061df52,0x223bffb1c4312bfc,0xb0b225f20c2e24bf,0x743b0b0e23bf0e23,0xe81e6562e1f6645f,0x2f60771e62224f63,0xf02f61d7e9f60770,0x608e76fd3e61ea5b,0x3b3b1e6a60e3b74f,0x1ea6bf0e70e63b66,0x2516656e7660f3e6,0x70a0fb1c8ab41d1e,0xea02515151070510,0x0]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w12,w123,w4,w7,w0,w3],[w1,w12,w43,w4,w7,w0,w3],[w1,w12,w4,w5,w102],[w1,w12,w4,w7,w38,w3],[w1,w12,w4,w7,w0,w18],[w1,w12,w4,w7,w0,w157],[w1,w2,w154,w6,w7,w0,w3],[w1,w2,w71,w6,w7,w0,w3],[w1,w2,w197,w74,w6,w5,w3],[w1,w2,w90,w6,w7,w0,w3],[w1,w2,w90,w6,w14,w0,w3],[w1,w2,0xceceeeee00000000,w74,w6,w5,w0],[w1,w2,w74,w6,w122,w0,w3],[w1,w2,w74,w6,w7,w0,w3],[w1,w2,w74,w6,w14,w0,w3],[w1,w2,w74,w4,w14,w0,w3],[w1,w2,w83,w6,w4,w0,w3],[w1,w2,w83,w6,w0,w3],[w1,w2,w83,w4,w0,w3],[w1,w2,w52,w6,w30,w5,w3],[w1,w2,w52,w6,w89,w3],[w1,w2,w52,w6,w7,w3],[w1,w2,w52,w6,w14,w3],[w1,w2,w63,w6,w42,w0,w3],[w1,w2,w63,w6,w7,w0,w3],[w1,w2,w63,w4,w42,w0,w3],[w1,w2,w63,w4,w7,w0,w3],[w1,w2,w33,w53,w7,w0,w3],[w1,w2,w33,w6,w42,w0,w3],[w1,w2,w33,w6,w7,w0,w3],[w1,w2,w33,w4,w42,w34,w0],[w1,w2,w33,w4,w7,w34,w0],[w1,w2,w33,w5,w38,w0,w3],[w1,w2,w33,w5,w0,w18],[w1,w2,w66,w5,w38,w0,w3],[w1,w2,w95,w6,w4,w0,w3],[w1,w2,w95,w6,w0,w3],[w1,w2,w95,w4,w0,w3],[w1,w2,0xdddd0000d0d00000,w4,w5,w0,w3],[w1,w2,w28,w4,w162,w5,w3],[w1,w2,w28,w4,w5,w38,w3],[w1,w2,w28,w4,w5,w0,0xffffffff0d0d0000],[w1,w2,w28,w4,w5,w0,w18],[w1,w2,0xddddddddd0d00000,w6,w5,w0,w3],[w1,w2,w153,w6,w5,w0,w3],[w1,w2,w189,w6,w5,w3],[w1,w2,w180,w6,w5,w3],[w1,w2,w193,w4,w7,w0,w3],[w1,w2,w123,w4,w7,w0,w3],[w1,w2,w185,w6,w7,w0,w3],[w1,w2,w43,w6,w7,w0,w3],[w1,w2,0xeeee0000e0e00000,w4,w5,w0,w3],[w1,w2,w75,w4,w5,w0,w3],[w1,w2,w26,w6,w39,w5,w3],[w1,w2,w26,w6,w32,w5,w3],[w1,w2,w26,w6,w5,w3,w36],[w1,w2,w26,w6,w5,w3,w23],[w1,w2,w26,w4,w41,w5,w3],[w1,w2,w26,w4,w5,w38,w3],[w1,w2,w26,w4,w5,w0,w18],[w1,w2,w194,w6,w5,w0,w3],[w1,w2,w165,w4,w5,w0],[w1,w2,0xeeeeeeeececeeeee,w6,w5,w0,w3],[w1,w2,0xeeeeeeeee0e00000,w6,w5,w0,w3],[w1,w2,w115,w6,w5,w0,w3],[w1,w2,w125,w6,w5,w0,w3],[w1,w2,w82,w6,w5,w0,w3],[w1,w2,w10,w6,w5,w0,w31],[w1,w2,w10,w6,w5,w0,w18],[w1,w2,0xefefefef20202020,w4,w5,w0],[w1,w2,w53,w4,w7,w0,0xffffffff30203020],[w1,w2,w53,w4,w7,w0,w18],[w1,w2,w182,w6,w7,w0,w3],[w1,w2,w6,w109,w7,w0,w3],[w1,w2,w6,w4,w104,w0,w3],[w1,w2,w6,w4,w7,w0,w31],[w1,w2,w6,w4,w7,w0,w18],[w1,w2,w6,0xfafaaaaa32322222,w5,w0,w3],[w1,w2,w6,w30,w5,w45,w3],[w1,w2,w6,w30,w5,w50,w3],[w1,w2,w6,w30,w5,w0,w31],[w1,w2,w6,w30,w5,w0,w18],[w1,w2,w6,w5,w124],[w1,w2,w6,w5,w45,w36],[w1,w2,w6,w5,w177,w3],[w1,w2,w6,w5,w186,w3],[w1,w2,w6,w5,w0,0xffffffff20200000],[w1,w2,w6,w5,w0,w188],[w1,w2,w6,w181,w45,w3],[w1,w2,w6,w122,w0,w3,w184],[w1,w2,w6,w42,w0,w3,w80],[w1,w2,w6,w89,w0,w31],[w1,w2,w6,w104,w0,w3],[w1,w2,w6,w7,w45,w3],[w1,w2,w6,w7,w50,w3],[w1,w2,w6,w7,w0,w3,w31],[w1,w2,w6,w7,w0,w3,w18],[w1,w2,w6,w7,w0,w65],[w1,w2,w6,w7,w0,w116],[w1,w2,w6,w7,w0,w31],[w1,w2,w6,w7,w0,w18],[w1,w2,w6,w14,w45,w3],[w1,w2,w6,w14,w50,w3],[w1,w2,w6,w14,w0,w65],[w1,w2,w6,w14,w0,w116],[w1,w2,w6,w14,w0,w31],[w1,w2,w6,w14,w0,w18],[w1,w2,w4,w30,w5,w0,w31],[w1,w2,w4,w30,w5,w0,w18],[w1,w2,w4,w41,w7,w34],[w1,w2,w4,w41,w161,w34],[w1,w2,w4,w5,0xffff000020200000,w0],[w1,w2,w4,w5,w102,w38,w0],[w1,w2,w4,w5,0xffff000031310000,w0],[w1,w2,w4,w5,w0,0xffff202020202020],[w1,w2,w4,w137,w0,w18],[w1,w2,w4,w42,w0,w18],[w1,w2,w4,w89,w0,w31],[w1,w2,w4,w89,w0,w18],[w1,w2,w4,w59,w0,w18],[w1,w2,w4,w79,w0,w65],[w1,w2,w4,w79,w0,w18],[w1,w2,w4,w104,w0,w3],[w1,w2,w4,0xffaaffaaff20ff20,w0,w18],[w1,w2,w4,w7,w124,w0],[w1,w2,w4,w7,w102,w0],[w1,w2,w4,w7,w77,w0,w23],[w1,w2,w4,w7,w0,0xffff0c0c0c0c0c0c],[w1,w2,w4,w7,w0,0xffff303030303030],[w1,w2,w4,w7,w0,0xffffffff30203020],[w1,w2,w4,w7,w0,w31],[w1,w2,w4,w7,w0,w157],[w1,w2,w4,w14,w0,w116],[w1,w2,w4,w14,w0,w31],[w1,w2,w4,w14,w0,w18],[w1,w71,w33,w5,w0,w3],[w1,w71,w28,w4,w5,w0,w3],[w1,w74,w6,w5,w0,w3,w22],[w1,w52,w6,w39,w5,w3],[w1,w43,w4,w5,w0,w18],[w1,w26,w6,w4,w5,w3,w22],[w1,w26,w6,w5,w3,w22],[w1,w26,w4,w5,w77,w3],[w1,w82,w4,w5,w0,w18],[w1,w10,w6,w5,w50,w3],[w1,w10,w4,w5,w77,w0,w23],[w152,w2,w4,w7,w0,w3],[w2,w63,w28,w4,w7,w0,w3],[w2,w33,w28,w4,w7,w0,w3],[w2,0xd5d50000d5d50000,w4,w7,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 942 [0x15f02e80df01bf0a,0xfbfb1c01f1c0b7e1,0x3b61efb04fe11e0b,0x72e65e3b0e70e63b,0xc22e3b1efb3b3b1e,0x1efb1e3b01f0b0e1,0xb3b01f3b1e1c2e3b,0x63b0a5177b2f44f3,0xa3156b9ba8f7791f,0x603b0aa1f9b086f0,0xe76b9b0a8f7734f,0xb0097feaf2006b9b,0xe2abab22ab55f3ea,0x4ab05fab5185eab2,0xab773b3b883b3b6e,0xbafab23fab3b3b3e,0x80a1af207a85e4ab,0xa0d2008020722af2,0x41225210b801df2a,0xf00c2f7b6b6b412e,0x7b7b66f7b0ebb087,0xb7b92fb7f7b87f00,0xc1f17b0ecc4ebb07,0x1df150e1d7f11b4f,0xdf0b1421e7f12166,0x1e402ea44c7f861,0xdb0df0200a4401e2,0x7170f600a0a90e0a,0x5f007a0f207bf0e0,0xdf181f61db8f8bf6,0xc8f0cc171f62be60,0x1051b0f167b00e13,0xb93f10b0c1c210bf,0xd8f0d2fc0011d9f0,0x1df0b0b221e10e0d,0x80f61d50011e8f41,0xc33d0f62be60df11,0xf6bf0065fc0f5bfc,0xbf338f48f0065f90,0x1e21e8f393f58f59,0xb01c3b75f02e4221,0xf1c2f6f1c8b001c3,0x612f6d5166007217,0xe13fb1c53fb1c516,0xde10e8d3f8847742,0x4f8d75e187785f77,0x3e466111e718d8d6,0xe41ea533e6b333ea,0x48e6b9b663e41ea3,0x46b6b5e4031df1c4,0x51df8b8b9e654f64,0x6f63b3b1e63b1e64,0x3b3b0e672e677660,0x1f67753f63b3b3e6,0xb4e77e80a0a80e6b,0x3f3b4e77e877d3f3,0xc3f1efb9af48f77d,0x1c22e6f1cfbfb35f,0xf3bf1efbe4f58f1e,0xe1c2207f1cfbfbb3,0xe9b3e6b9b6682f41,0x60df660df441e6b2,0xe6b86b6b43e9b666,0x31df77440e9b22f3,0x6b85f6b445e74474,0x445e7447f2f7746b,0xe4caf1c6b6b85f6b,0x1df1c446b6b441c2,0x3446b6b441c2e473,0xe0b130c1c3510c1c,0xb0e70b1e72e3b70,0xa477443e74e4a3f7,0xb0e10e0b1131553e,0x23e4225ea0e162f0,0x20e421e41e23e1c2,0xe83e4220e421e41e,0x26e63e8b63e1c227,0xb77d3f777e83e1c2,0xb1c0e0b0c0e0b8b8,0xb63b0b1e1c01f1c0,0xe1c0e0bbe80b3b0,0x20e1c0e23e1c0b0b,0xb20e1c0e23e1c0b,0xe3b1efb3b3b3e1c,0x5e744796f7742e1c,0xe1c2e4931df1c0e4,0xe4a31df1c446b6b0,0x3e422446b6b0e1c2,0xdf7b51df114056f1,0x62b3e422443e1bb0,0x6de2f6d3384f3cc1,0x660df1a116e6d66d,0x3e0b6861e336f36d,0xbf0d20e3f5f7d366,0xbf0e0dc51df0d0d4,0x6da4f6d0e10b0e12,0xf10e6d1e10e6d66d,0xf61146f16d0e660d,0xe641f6e622a9ff5,0x1e8001e28078f2e7,0x1eadaa22]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w2,0xd5d5c0c0d5d5c0c0,w4,w7,w0,w3],[w2,w28,w4,w84,w7,w0,w3],[w2,w28,w4,w32,w7,w0,w3],[w2,w28,w4,w7,w0,w3,w80],[w2,w28,w4,w7,w0,w3,w23],[w2,w153,w4,w7,w0,w3],[w2,0xdddddddddcdcdcdc,w4,w7,w0,w3],[w2,w64,w149,w4,w7,w0],[w2,w26,w6,w4,w7,w3],[w2,w26,w6,w7,w3],[w2,w26,w4,w32,w7,w0,w3],[w2,w115,w4,w7,w0,w3],[w2,w82,w4,w7,w0,w3],[w2,w10,w6,w39,w7,w0,w3],[w2,w10,w6,w32,w7,w0,w3],[w2,w10,w4,w190,w7,w0,w3],[w2,w10,w4,w41,w7,w0,w3],[w2,w10,w4,w7,w0,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 183) (nx := stop_x_5) (decHints stop_P 142 [0x620af6b4f027e800,0x200ad7fac1f20e0b,0x3b2c7f2c1f8823b2,0x2fe62260e2be68b,0x4fe6faf8b8f82200,0xf88bf83e05e677f0,0x285e6d4f10fe68da,0xf623e61e20c8fb8f,0x1e26621e6224e651,0xf9961f0b1e23b23b,0x86c0b0e26bf0e27b,0xc8f28820b8f88bf,0x23b23b1e20b94f02,0xd8f0b220bf23b0b2,0x3b0b258f0b0b]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 618 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xa0aaaaa,w1,w2,w6,w5,w0,w3],[0xf0f0000,w15,w29,w1,w2,w5,w0],[0xf0f0000,w15,w1,w2,w4,w7,w0],[0x22220000,w8,w1,w4,w5,w0,w3],[0x22222222,w8,w1,w4,w5,w0,w3],[0x22222222,w1,w2,w6,w5,w0,w3],[0x30300000,w8,w1,w4,w5,w0,w3],[0x30300000,w1,w2,w6,w5,w0,w3],[w106,w8,w1,w4,w5,w0,w3],[w106,w17,w1,w2,w4,w5,w0,w3],[w106,w1,w2,w6,w5,w0,w3],[w106,w1,w2,w4,w7,w0,w3],[0x33223322,w1,w2,w4,w7,w0,w3],[w91,w11,w8,w1,w4,w5,w0],[w91,w15,w1,w2,w4,w7,w0],[w91,w15,w1,w10,w4,w5,w0],[w91,w86,w1,w4,w5,w0,w3],[w91,w8,w1,w4,w7,w0,w3],[w91,w1,w2,w4,w7,w0,w3],[w91,w1,w10,w4,w5,w0,w3],[0x5f5f0000,w54,w1,w2,w4,w5,w0,w3],[0xa0a00000,w1,w2,w6,w5,w0,w3],[0xa0a0a0a0,w8,w1,w4,w5,w0,w3],[0xa0a0a0a0,w1,w2,w6,w5,w0,w3],[w44,w16,w8,w1,w4,w5,w0],[w44,w16,w1,w2,w6,w5,w0],[w44,w16,w1,w2,w4,w7,w0],[w44,w25,w1,w2,w6,w5,w0],[w44,w11,w8,w1,w4,w5,w0],[w44,w11,w1,w2,w6,w5,w0],[w44,w11,w1,w2,w4,w7,w0],[w44,w8,w1,w4,w5,w0,w101],[w44,w1,w2,w6,w14,w0,w3],[w44,w1,w2,w4,w5,w45,w0],[w44,w1,w2,w4,w5,w77,w0],[0xcccc0000,w15,w1,w2,w4,w7,w0],[0xcccc0000,w15,w1,w10,w4,w5,w0],[w16,0xffaaffaa,w1,w2,w4,w7,w0],[w16,w15,w1,w2,w4,w7,w0],[w16,w15,w1,w10,w4,w5,w0],[w16,w27,w1,w2,w6,w5,w0,w3],[w16,w19,w1,w2,w7,w0,w3],[w16,w19,w1,w10,w5,w0,w3],[w16,w8,w1,w4,w5,w0,w23],[w16,w8,w1,w4,w7,w0,w3],[w16,w29,w1,w2,w5,w0,w23],[w16,w17,w1,w2,w4,w5,w0,w23],[w16,w17,w2,w4,w7,w0,w3],[w16,w40,w2,w4,w7,w0,w3],[w16,w60,w1,w2,w4,w5,w0],[w16,w1,w2,w53,w4,w7,w0,w3],[w16,w1,w2,w6,w4,w7,w0,w3],[w16,w1,w2,w6,w30,w5,w0,w3],[w16,w1,w2,w6,w5,w0,w36],[w16,w1,w2,w6,w5,w0,w23],[w16,w1,w2,w6,w7,w0,w3],[w16,w1,w2,w6,w14,w0,w3],[w16,w1,w2,w4,w5,w142,w0],[w16,w1,w2,w4,w5,w38,w0],[w16,w1,w2,w4,w59,w0,w3],[w16,w1,w2,w4,w79,w0,w3],[w16,w1,w2,w4,w7,w0,w23],[w16,w1,w2,w4,w14,w0,w3],[w16,w1,w43,w4,w5,w0,w3],[w16,w1,w26,w4,w5,w0,w3],[w16,w1,w129,w4,w5,w0,w3],[w16,w1,w10,w6,w4,w5,w0,w3],[w16,w1,w10,w6,w5,w0,w3],[w16,w1,w10,w4,w5,w0,w23],[w16,w10,w4,w7,w0,w3],[w98,w1,w2,w4,w5,w0],[0xcfcf0000,w1,w2,w4,w5,w0],[0xcfcfcccc,w19,w1,w2,w5,w0],[0xcfcfcccc,w1,w2,w4,w5,w0],[0xdddd0000,w1,w2,w28,w4,w5,w0,w3],[0xeaeaeaea,w1,w2,w4,w5,w0],[0xeeee0000,w1,w2,w4,w5,w0],[0xeeeeaaaa,w1,w12,w4,w5,w0],[0xeeeeaaaa,w1,w2,w4,w5,w0],[0xeeeeaaaa,w12,w46,w4,w5,w0],[0xeeeeaaaa,w2,w46,w4,w5,w0],[0xeeeecccc,w1,w2,w4,w5,w0],[w62,w19,w1,w2,w5,w0],[w62,w9,w1,w2,w4,w5,w0],[w62,w8,w1,w2,w4,w5,w0],[w62,w8,w1,w4,w5,w0],[w62,w8,w1,w4,w5,w0,w3],[w62,w21,w1,w2,w4,w5,w0],[w62,w1,w12,w4,w5,w0],[w62,w1,w2,w64,w4,w5,w0],[w62,w1,w2,w6,w4,w5,w0],[w62,w1,w2,w6,w5,w0],[w62,w1,w2,w6,w5,w0,w3],[w62,w1,w2,w4,w7,w0],[w62,w2,w10,w4,w7,w0],[0xf0a0f0a0,w1,w2,w53,w4,w7,w0,w3],[0xf0a0f0a0,w1,w2,w4,w7,w0,w3],[w25,w15,w29,w1,w2,w5,w0],[w25,w15,w1,w2,w4,w7,w0],[w25,w27,w1,w2,w6,w5,w0,w3],[w25,w9,w1,w2,w6,w5,w0,w3],[w25,w24,w1,w2,w5,w0,w3],[w25,w100,w1,w2,w5,w0,w3],[w25,w29,w1,w2,w5,w0,w3],[w25,w81,w1,w2,w6,w5,w0,w3],[w25,w1,0xaaaaaaaafafaaaaa,w2,w6,w5,w0,w3],[w25,w1,w2,w10,w6,w5,w0,w3],[w25,w1,w2,w6,w4,w7,w0,w3],[w25,w1,w2,w6,w30,w5,w0,w3],[w25,w1,w2,w6,w5,w45,w3],[w25,w1,w2,w6,w5,w0,w22],[w25,w1,w2,w6,w5,w0,w36],[w25,w1,w2,w6,w5,w0,w23],[w25,w1,w2,w6,w181,w0,w3],[w25,w1,w2,w6,w7,w0,w3],[w25,w1,w2,w6,w14,w0,w3],[w25,w1,w2,w4,w30,w5,w0,w3],[w25,w1,w2,w4,w5,w38,w0],[w25,w1,w2,w4,w7,w0,w3],[w25,w1,w2,w4,w14,w0,w3],[w25,w1,w2,w30,w5,w0,w3],[w25,w1,w2,w39,w5,w0,w3],[w25,w1,w2,w14,w0,w3],[w11,0xffaaffaa,w1,w2,w4,w7,w0],[w11,w15,w29,w1,w2,w5,w0],[w11,w15,w1,w2,w4,w7,w0],[w11,w140,w8,w1,w5,w0,w3],[w11,w27,w1,w2,w6,w5,w0,w3],[w11,w19,w1,w2,w7,w0,w3],[w11,w86,w8,w1,w4,w5,w0,w3],[w11,w72,w8,w1,w4,w5,w0,w3],[w11,w9,w8,w1,w4,w5,w0,w3],[w11,w9,w1,w2,w6,w5,w0,w3],[w11,w9,w2,w4,w7,w0,w3],[w11,w24,w8,w1,w5,w0,w3],[w11,w24,w1,w2,w5,w0,w3],[w11,w13,w8,w1,w5,w0,w3],[w11,w13,w17,w1,w2,w5,w0,w3],[w11,w13,w1,w2,w7,w0,w3],[w11,w120,w1,w2,w4,w7,w0,w3],[w11,w8,w29,w1,w5,w0,w3],[w11,w8,w1,w2,w4,w7,w0,w3],[w11,w8,w1,w10,w4,w5,w0,w3],[w11,w8,w1,w4,w5,w0,w22],[w11,w8,w1,w4,w7,w0,w3],[w11,w8,w1,w70,w5,w0,w3],[w11,w8,w1,w32,w5,w0,w3],[w11,w29,w1,w12,w5,w0,w3],[w11,w29,w1,w2,w5,w0,w22],[w11,w172,w1,w2,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 2956 [0x51b1b1e71e5aa5,0xe55e7553ea577001,0xe12e505f1d1e8b0,0xdf67002e8b5e1d55,0xc25f776004e6c731,0xc6c70e61e8b664e6,0x320020e1b7e22e66,0x3220e322332df1df,0x20e1b7e24e320e,0x122332df1df321e3,0x6b0e5113320e31e2,0xdf352e30050e1b2e,0x310e6b333ea556d2,0xe10020e1b7e2335,0x4a0051e32211fb32,0xfb550e10050e1b3e,0x216e22e35e48ded,0x1e32211fb2e11e3,0xe30e100510ffb021,0xdfdfb2e12e305104,0x3b0023b006e25e48,0x3b10f20c0e220f0e,0x622e68e28b0b2fd2,0x6620e6224e60e21e,0x11e25e40e18e20e3,0x2e8b64e8b0e42e2,0xe8b1e7c42f7c7c60,0x532e54e60e8b1e60,0xe530e533b3f1e30e,0x20e35e6d66d60e30,0x260d21223322e34e,0xf626008e23322e32,0x25e62266263e0bf8,0xe21e62626008e266,0x35e26620e6224e60,0xe3223e32260d24e,0xaa56b4556b0b1332,0xd2df450050e1b4e4,0xe1b7e23e43ea545,0x4cf1df420e022002,0x2e50e11e40e21e5,0xf3e40050e1b1e40e,0x20303e43ea545d2d,0x1220e30e2001e3ae,0xe6b1e51e30303322,0xd7d36b6b1e300332,0x8e266010e6b33667,0xe6226622e62b0df6,0x6b30e50504e60e22,0x5b0e531e50055b6e,0x6b5b0e566fcfc70f,0x201056b6b9b60f9b,0x25b0e51001225bae,0x10105b5b9b2e210e,0x33e50015b6e6b110,0x22662b2b70f5b0e5,0x6016b6b0ecc6b5b5,0xe22e66a0df68e26,0xe23e6220e61e22e6,0x2e20e30e20300e38,0xb7e6b9b9b33220e3,0x6b6b5e7b67b60e1,0xdfa70df06b6b1e9b,0xe11e7b60f1e6ba70,0x66fc15b5113e54,0xf5b0e10e9b15b2e1,0x3038e511515b5b70,0x8b1e35530e58e0b3,0x68b431df8b8b002e,0x88a31df680e03e8b,0x7e83e62e8b1e6a3f,0xdf170df3f2fa2e3,0x30e530e535f0e317,0x621e65e86862e10e,0x6623e60b003e6c1e,0xb3e629e60e8b4e62,0x6002e8b68b18f8b8,0x626621e6a3f60b2e,0x1e32b32b2e37e84e,0x2e10e30e520e535f,0x71451df15e862b6,0x8b2a0f5189b134fa,0x68b281df8b8b003e,0x63e80e62663b226e,0xe10e7d1212e6222e,0x5116e7d6860e1332,0x8e212e2fb18e4315,0x1df0b0b4e63311e4,0x1e0b225e60b228ee,0x2e11e6225e63e7c6,0xe214e21e422e144,0xf51f12b2b21fb44,0x7783e6632df60b08,0xc9e61e7c5e6032df,0xb0b0b8e67c80f2e7,0xe6222e6002e8b664,0x6220e6225e60e0b0,0xe0b74f2e0b4e11e,0x1f0c4e2d0f1e20e1,0x809f0290f210c0c4,0x78962df068b60b77,0x71f66ac2df7780b7,0x1a62df0621f3b68b,0x516672f7dec2df00,0x1f472f392ffb58e4,0xf9b454e38dc0f8d6,0xfb18e43311e49bb9,0x90f8d21f2b2b1b1f,0xe49ba1f9b414e38d,0x66b62df682e63311,0x67c7c5e69c2df778,0x81f60e7c2e63e80e,0x2df0044e661f3b3b,0x70df6b44e9b4e476,0x9b6b6b9b66170df1,0x9f6b0e486b6b441e,0x33004e500446b6bb,0x223311332b226e2b,0x2f31e1fb1f2df6e1,0xf2e1220c91f4131,0xb2e13311e4131e1b,0xe45e0b4e9b2e43e0,0x6002e8b3e63e42b2,0x220e6220e65e0b2e,0x1e3bff2df6e3b1e6,0xf20c2e222f2220f,0xf63e23b1e241f228,0xecc291f231f0e221,0x2e46ecc44e9b2e43,0x446b6ba1f6b42e9b,0x12e41e0b0e14e421,0xf330e7d0e32b33e4,0x1ae7d62b64e3f03d,0xd7d67f7d43f7d7d1,0xb32232b2b33f1f7,0xb0b116e7d6863e3,0xc143f60b2b332233,0xe7d3a33b1f1152bc,0x7d67d7da0f7d1e30,0x170df310e7d67f5e,0x112210e392f1180e,0xb22f2b222e1213df,0x202f0e2f1f2e20e2,0xb6112f0e1b1f2b0e,0xffe6cb5e66ecb6c,0x2df03fe101fe622f,0x20e0c84f0c25e12f,0x36f6e11e246f2e9f,0xfe11e0c1e1a2f2e1,0xc94f0c0c5e1fb00,0xfe1cefbae11efb0e,0xf1c21e1fbbe1fb03,0xb03fe102fefb1c76,0x320e0cd2f0c25e1f,0x30b330cefbae1fb3,0x3fe53582f7d366f,0x4fe5ce0ae501fe0,0x7fe5ce0ae501fe0,0x5ce09e57e03e52e0,0x5ce0ae501fe007fe,0xfe09e50500ce505e,0xe0ae58e002fe2b0b,0xae501fe003fe50bf,0xe07e52e003fe5ce0,0x7b7b07e204e50bf,0x6e55e0c2f02e24e,0x1e23e0110e02e24e,0x2e55e0b2e05011e0,0xafe0551e02e2ae0,0x55e03e36e02e55e3,0xb7b07e202e55e01e,0x3fe51e01e26e07,0xe5ce09e57e03e52e,0x8e06e5de03e26e04,0x110e01e7b1e06e5,0x1e6b2e51e05014e,0xe7b8e01e6b309fe,0xfe04772e55e05500,0x3355300e6b1e300,0x1e2be6c2f0afe64e,0xe26c2f06fe606fe0,0x1e67763b6618fe01,0xe5ae62e6c2e64e6c,0x4373f41e8b2e5340,0xefc0e5440e58b50e,0xf68b0e04e6c4e8b5,0xe8b0e645f68b931d,0x60e6c0e61e8b1e63,0xec9bfc83f0795f2e,0xfa0a5ba1df5e2f53,0xc9b45af107b3191d,0x53e3a6fc4f13f53e,0xe9b0e4fcfc5513e,0x3553aa0df03f13e4,0xc6b6b2e4a2e4343e,0xfc6613e40e9b0e4f,0x10e522e53231e41e,0x551efc6614efc3e5,0xff40df062df55044,0x80df9b95f95ff52d,0xba55d6f545080df0,0x366fcfc54372df07,0xb2df005362df0fc5,0xffcfc23f6fc107bd,0xbbc2df0e6fc5336a,0x7e0f778b771af63,0x667980dffc4fc2df,0xe5f52df5372df553,0xec59b9d2df9b5512,0x33f44af4d2df552e,0xe49b37f9b42e51ec,0x23f30e5117e40e15,0xe31e538d8af447f3,0xf3313e49b24f9b40,0x73344d2df5e4337a,0xe1f74e48db6f8d74,0x470e3110e51e15e7,0x1df74e48d3af8d7,0xe5062df7b7b55e75,0x549d2df45ecec442,0x9b1e41e59b66fcfc,0x82df81e64453e40e,0xdd2df657f4e68ed7,0x6c4f677ed2df633f,0x2e68af6603f27f5e,0x44e67768b8ba4f,0x49a0df9b4e4162df,0xfce2ffc4746e2df4,0x1e49b1e43e6b9b66,0x4070b446b6be1f6b,0xc7452e15e5166714,0xe60e58e75e58b8b0,0xbf2df68b0e05e6c1,0x60e6c4e62e6c3b3b,0xf0042e6771e60e6c,0x470e42b9b4e4262d,0xb9b664a70dfa70df,0x1df6b45e9b1e43e6,0xcfce0faa440e6b50,0x77980df4af980dff,0xfcfcc6f6efc13ffc,0xfc5560e9b695f47f,0xc5510e51e11efc31,0xe4553970df27ffcf,0xfc41e3511e970df2,0xf080df9b1e4d6ffc,0xbe1f9b9b37f4080d,0x9b9b60efca6ffc49,0xb24fae9b60f5e9b6,0xb002e6c0021e6ee9,0xe8b3e626621e68b8,0x342e52e60e6c0e61,0x5522373f41e8b2e5,0x22e65efc551e10e2,0xf63b2e6004e6c2e6,0x1e8b3e626620e645,0xe13e32e60e6c0e6,0xb2e13377f3114143,0x9b2b83f0031033e0,0x5e61e3b3e62af519,0x620e69660b0b6622,0x5101e6224e68b8b6,0x231512621517f140,0x1206f21f6fdd9b41,0x21f6fdd9b4130e15,0x9af133abf151553f,0x8b2cce6f2b5199b4,0xb66cb3b3b219f22e,0xb660e3b008b3b008,0xe8baaf8b7a0df0e8,0xe6f60e3b53f3b0b0,0x3315e38b3b8b3e3b,0x10e40e9b0e0b1122,0xe14e34e0b11e0b1,0x13e40e9b2e0b1133,0xe13311331be31e0b,0xb333e0b5e12e4140,0x3b60ecb607f152b2,0xb660b0b61e3b6c1e,0xb0b07f0b994e3b0,0x6c0b6c1e0b3b0b3b,0x1df963bcb228b3b2,0x422e432120b62241,0x226614efc14e420e,0xb0b68b8228288244,0x5223b0b0b53f6220,0x8e45117f41623100,0x13e46e20e11e2331,0x6f22ae622880e21e,0x2ae6223b3b0b0b60,0xb0b0e1511222e62,0xe350e1318efc20e1,0x7f0e43e0b15e4113,0x1512e50e13112e47,0x41e51660e14efc4e,0x23e420e12e43e12e,0x42212121210e214e,0x226614efc441120e,0x3e4]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w11,w17,w1,w2,w4,w5,w0,w22],[w11,w17,w1,w2,w32,w5,w0,w3],[w11,w17,w2,w4,w7,w0,w3],[w11,w40,w2,w4,w7,w0,w3],[w11,w1,w113,w2,w5,w0,w3],[w11,w1,w12,w4,w7,w0,w3],[w11,w1,w2,w33,w5,w0,w3],[w11,w1,w2,w66,w5,w0,w3],[w11,w1,w2,w28,w4,w5,w0,w3],[w11,w1,w2,w112,w4,w5,w0,w3],[w11,w1,w2,w26,w4,w5,w0,w3],[w11,w1,w2,w129,w4,w5,w0,w3],[w11,w1,w2,w10,w6,w5,w0,w3],[w11,w1,w2,w53,w4,w7,w0,w3],[w11,w1,w2,w6,w4,w7,w0,w3],[w11,w1,w2,w6,w30,w5,w0,w3],[w11,w1,w2,w6,w5,w0,w22],[w11,w1,w2,w6,w5,w0,w36],[w11,w1,w2,w6,w7,w0,w3],[w11,w1,w2,w6,w14,w0,w3],[w11,w1,w2,w4,w5,w142,w0],[w11,w1,w2,w4,w42,w0,w3],[w11,w1,w2,w4,w59,w0,w3],[w11,w1,w2,w4,w79,w0,w3],[w11,w1,w2,w4,w7,w0,w22],[w11,w1,w2,w4,w14,w0,w3],[w11,w1,w2,w176,w5,w0,w3],[w11,w1,w2,w41,w5,w0,w3],[w11,w1,w2,w39,w5,w0,w3],[w11,w1,w2,w32,w7,w0,w3],[w11,w1,w2,w14,w0,w3],[w11,w1,w10,w4,w5,w0,w22],[w11,w2,w10,w4,w7,w0,w3],[w103,w9,w1,w2,w4,w5,w0],[0xf3f30000,w1,w2,w4,w5,w0],[0xf3f3f0f0,w8,w1,w4,w5,w0],[0xfafa0000,w1,w2,w4,w5,w0],[0xfafaaaaa,w1,w2,w6,w4,w5,w0],[0xfafaaaaa,w1,w2,w6,w5,w0],[0xfafaaaaa,w1,w2,w6,w5,w0,w3],[0xfafaaaaa,w1,w2,w4,w5,w0],[w88,w9,w1,w2,w4,w5,w0],[w88,w8,w1,w2,w4,w5,w0],[w88,w8,w1,w4,w5,w0],[w88,w8,w1,w4,w5,w0,w3],[w88,w1,w12,w4,w5,w0],[w88,w1,w2,w6,w5,w0],[w88,w1,w2,w6,w5,w0,w3],[w88,w1,w2,w4,w7,w0],[0xfcfccccc,w1,w2,w6,w5,w0,w3],[w111,w8,w1,w4,w5,w0,w3],[w111,w17,w1,w2,w4,w5,w0,w3],[w111,w1,w2,w6,w5,w0,w3],[w111,w1,w2,w4,w7,w0,w3],[0xffaaffaa,w9,w2,w4,w7,w0,w3],[w15,w47,w1,w2,w4,w7,w0],[w15,w57,w1,w2,w4,w7,w0],[w15,w69,w1,w2,w4,w5,w0],[w15,w9,w1,w2,w4,w42,w0],[w15,w9,w1,w2,w4,w7,w0],[w15,w9,w2,w4,w7,w0],[w15,w9,w2,w4,w7,w0,w3],[w15,w48,w1,w2,w4,w5,w0],[w15,w13,w1,w2,w4,w7,w0],[w15,w29,w1,w2,w5,w0,w23],[w15,w49,w1,w2,w4,w7,w0],[w15,w21,w1,w2,w4,w59,w0],[w15,w21,w1,w2,w4,w7,w0],[w15,w87,w1,w2,w4,w5,w0],[w15,w99,w1,w2,w4,w5,w0],[w15,w127,w1,w2,w4,w5,w0],[w15,w81,w1,w2,w4,w5,w0],[w15,w61,w1,w2,w4,w5,w0],[w15,w131,w1,w2,w4,w5,w0],[w15,w131,w2,w4,w5,w0],[w15,w60,w1,w2,w4,w5,w0],[w15,0xaaaaaaaaa0a0aaaa,w1,w2,w4,w5,w0],[w15,w1,w35,w2,w4,w7,w0],[w15,w1,w2,w33,w4,w5,w0],[w15,w1,w2,w66,w4,w5,w0],[w15,w1,w2,w64,w4,w5,w0],[w15,w1,w2,w43,w4,w5,w0],[w15,w1,w2,w4,w32,w7,w0],[w15,w1,w2,w4,w5,w45],[w15,w1,w2,w4,w5,w77],[w15,w1,w2,w4,w5,w142],[w15,w1,w2,w4,w5,0xffff0000aaaa0000],[w15,w1,w2,w4,w5,w50],[w15,w1,w2,w4,w5,w38],[w15,w1,w2,w4,w7,w0,w22],[w15,w1,w2,w4,w7,w0,w23],[w15,w1,w10,w4,w5,w0,w22],[w15,0xaaaaaaaaeeeeaaaa,w2,w4,w5,w0],[w15,w2,w10,w4,w7,w0],[0xeeeeeeeeeeee,w1,w2,w4,w5,w0],[0xf0f0a0a0f0f0,w1,w2,w4,w5,w0,w3],[0xfafafafafafa,w1,w2,w4,w5,w0],[0x202222202022222,w1,w2,w6,w5,w0,w3],[w140,w8,w1,w4,w7,w0,w3],[w47,w24,w1,w2,w6,w5,w0,w3],[w47,w8,w1,w4,w7,w0,w3],[w47,w17,w2,w4,w7,w0,w3],[w47,w1,w12,w4,w7,w0,w3],[w47,w1,w2,w6,w7,w0,w3],[w47,w1,w2,w6,w14,w0,w3],[w47,w1,w2,w4,w7,w34,w0],[w47,w2,w10,w4,w7,w0,w3],[w27,w19,w1,w2,w6,w5,w3],[w27,w9,w2,w6,w4,w5,w0,w3],[w27,w9,w2,w6,w5,w0,w3],[w27,w24,w1,w2,w6,w5,w0,w3],[w27,w13,w1,w2,w6,w5,w0,w3],[w27,w100,w2,w6,w5,w0,w3],[w27,w100,w2,w4,w5,w0,w3],[w27,w29,w2,w6,w5,w0,w3],[w27,w29,w2,w4,w5,w0,w3],[w27,w67,w2,w6,w5,w0,w3],[w27,w21,w2,w6,w5,w0,w3],[w27,w1,w58,w2,w6,w5,w0,w3],[w27,w1,w58,w2,w4,w5,w0,w3],[w27,w1,w35,w2,w6,w5,w0,w3],[w27,w1,0xc4c44444c4c44444,w2,w6,w5,w0,w3],[w27,w1,w2,w74,w6,w5,w0,w3],[w27,w1,w2,w6,w5,w0,w3,w184],[w27,w1,w2,w6,w5,w0,w3,w22],[w27,w1,w2,w6,w122,w0,w3],[w27,w1,w2,w6,w7,w0,w3],[w27,w1,w2,w6,w14,w0,w3],[w27,w1,w2,w4,w14,w0,w3],[w27,w2,w10,w6,w4,w5,w0,w3],[w27,w2,w10,w6,w5,w0,w3],[w27,w2,w10,w4,w5,w0,w3],[w57,w24,w1,w6,w5,w0,w3],[w57,w8,w1,w4,w7,w0,w3],[w57,w17,w1,w2,w4,w7,w0,w3],[w57,w17,w2,w4,w7,w0,w3],[w57,w40,w2,w4,w7,w0,w3],[w57,w1,w2,w6,w7,w0,w3],[w57,w1,w2,w6,w14,w0,w3],[w57,w1,w2,w4,w79,w0,w3],[w57,w1,w2,w4,w7,w34,w0],[w92,w24,w1,w6,w5,w0,w3],[w92,w24,w1,w4,w5,w0,w3],[w92,w13,w1,w6,w5,w0,w3],[w92,w1,w2,w6,w7,w0,w3],[w92,w1,w2,w6,w14,w0,w3],[w92,w1,w2,w4,w14,w0,w3],[0xd0d00000d0d0000,w1,w2,w28,w4,w5,w0,w3],[0xe0e0e0e0e0e0e0e,w2,w10,w4,w7,w0,w3],[w155,w1,w2,w6,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 2619 [0x2b2bd4f122b2b233,0x10fbbf80e6075f15,0x5f6e6e11df777e68,0xe6773e6d4f6607f7,0x8b6225e60e7c2288,0x2e622660b0b2e61e,0xb0e412110e22e622,0x1e65e42e2b0e46e2,0x3b4e62e3b5e63e3b,0xe61e3b1e60e3b62e,0xe52e1803df11220,0x9b9b0e4112e8b2e1,0xe2b0e151e15112e4,0x5112e40e2b11e417,0xf1aaf115153903df,0x11df1215321514f6,0xf17f16110052214e,0x6100597f516641f7,0x4f62b0e100551412,0x2e6cc53397f2b2bf,0x901df63b3e67763b,0x2df1003fcfc0e977,0x19e4516672bcc4fc,0x8d54f2b2b3f4f32e,0x49b44f9b40e31e51,0x44d2df7e4331e13e,0xe48d87f8d747330e,0x82df81e65e7b2f74,0x7ed2df63bce68fd8,0x4f660b0b5e6e6f67,0x6770e3b801df2e65,0xe9b3e4e52df0044e,0x2afcc4746e2df44d,0xe91e43e6b9b66cc,0x500440e6bb2f6b44,0x5b2e55e2b5b5004e,0xe25b5b5112b2b5,0xb0b6e8b5e9b4e3b0,0x22e9b222e9b229b3,0xe46e8b5e9b4e3b00,0x281e6442b222e9b2,0x660b6e8b5e60e7c2,0x1e3b222e6222e622,0xc2e263f2292e3b8b,0x4f61e23b1e2d4f20,0x4cc00423b23b2e25,0xb6e45ecc774e9b4e,0xe510e515442e95e9,0x611fc3e15e2b1e10,0xe350e2b554e2b62b,0xb0b9e4f2b2b2e15,0xe9b0e477f2e41e51,0x5e0b117e31e13e40,0xb1e3b3113e40b1e3,0xe0b75f0b9963e3b8,0xb3e0be4f61e0b3b1,0xe9b2e40ecc48b0b8,0x44f5e9b06fecc999,0xb223e152e122ee9b,0xe2f7f4e20e2b63f2,0x3b21e1f4f2b0e210,0x60b0b8b8b22be61e,0x12e622ce663f621e,0x92715f75e20e153e,0x1df29f2e21bf7729,0x210e2faf29f29f42,0x881e505fe32221df,0x2e215fe313fe868f,0x2fe502fe87821df7,0x8e5ce0ae501fe00,0xe07b7b771e06e58e,0xb6b772e51e058e70,0x6b6b77509fe0606,0x2e55e055000e7b8e,0x6b1e500fe0602e6b,0x5fe55e01e6b00e,0x2003e1ce0ae501fe,0x8f02e24e07b7b07e,0x1e01e15e05e15e08,0xe10e02e12e00e1,0x2be01e11e015122e,0x13120afe0111e02e,0x1550e17e01e11e0,0x8e103fe54e02e15e,0x151e101fe09e17e0,0xe06b6b7710afe015,0x31e15e011000e7b8,0xe6b1e100fe0151,0x88f08fe64e011551,0x3a00506fe01e2be6,0xa21df551e307705e,0xe10021e38e45538d,0x1e0b22e11e305102,0x100578f1505103e4,0xdf111e305101e32e,0x265e0b8e45519c21,0x3e0b008b0b008b62,0xe0b3b0b0b78f0b9,0x28b0b8b1e3bc21df,0xb6e62e8b6220e8b6,0xe68b0e68b8b0e68,0x3e6c0ea6e600e8b,0x67674e03e8b2e05c,0xe00e78b8b68f8b8b,0x82e7002e6c08fa70,0x40e12e534552e76e,0x4e8b7ea0040e1b3e,0xe7b4ea002e8b01ea,0xea7e63ea0bbbb0,0x8b1e0aa1e0802e8b,0x6005e6c2e8b6e02e,0xe81e8b0e040f40f6,0x205febb2e6c3ebb0,0x86e62e8b6220e8b6,0xb3e7c0e60e8b0e68,0x5be360040f3e60e8,0xf8a556e80e1ba01e,0x4f6c6c60e6c5e898,0xab2e6c00a0b1e6c9,0x2e6cabab886c6c5e,0xb0e2b5e512e52eab,0xe65505f51d1d54e8,0x50df02e8b00bbaa3,0xe41ea2e6b7e83e0e,0x61e4000e401e4003,0x2c0a008a96fa775e,0x110be34e03e8b2e0,0x8f7a116e80e1ba00,0x404e51e12e54ea70,0x2e53ea5e40040e1b,0x10e1b103116e511,0xe50ea16611ea0010,0x1ba00ee0f4e51ea4,0x2e8b1e54ef40df0e,0xba05e52b2b8e32ea,0x18f8612b2b5e80e1,0xe1ba06e5aae35e8,0xaa1e50e3f2f3a5e8,0x2f03fe39e8431df8,0x1fe8baf881e50e3f,0xba0e2b5e51e16e51,0x62b0e54ec50df0e1,0x1e18e50ea567caf7,0xc50df0e1b1e8b5e5,0xea7731df7aa2e54e,0x7e898f8a0804e7c4,0xbc2e6c2ebc006c6c,0xe41e8b550e14e52e,0x6e48e06e53e40778,0x58e08e46e02e56e0,0x40df96f110aa514e,0xc74e8b3e40778e4d,0xe74e6c0e72e8b6c6,0x45f0c0c73f0ffe5a,0x7e10c0c04fe10e0c,0xb1e50e335f08fe3,0xefe50ffe8a3f8,0xe50e2b002fe55e2b,0xe51e002fe57e00ef,0xc42f0c84e5b3f0af,0x5f11fe50cfe10e0,0xf778b0e0c25f0c0c,0x7313e5d00fe5031d,0xe602e8b664e6c1e,0x3b2e61e8bae60e8b,0xe7664e6c0e6042f,0x7caf71e61e8b0e60,0xe62e6c66c6c76607,0x30e532e51e725f77,0x3550e30e2b62b64e,0x33e033b3f1e3552e,0x6fe60afe8be001fe,0xe2b17fe02e6c0bb0,0x105fe02e105fe0e,0xe2b5e50e2b3e4110,0xae105fe0ee13e44,0x71b1b2e750f744ce,0x3e71ea1557700107,0xb7af1df0e7006e2,0xdf70b0b3e727225e,0xc06e2151078abd02,0xe02e200e21e61e05,0xe64e7008acbf0ea4,0xb0ea7e00e70e0220,0x1ea2e61e05c03e3,0x82df0ea2e03b3b3e,0xa2e61e05c77008aa,0xb82df0e44e75e01e,0x9b6b6b75e2c3e047,0x70df4e7a8fa8f1e0,0xb6e65c7704e0b77a,0xe62e06e2666e01e0,0x8e27e022661e0221,0xe215519020e1b200,0x42bb01772772e200,0xa33aa2490dfc3f0e,0xea01ea0ebba0011e,0xa22490df26f3ea40,0x28f07448abf02dfa,0x449ab3110e0f65f,0xb32df07e0f38f28f,0xf075e493f5e47700,0x70e07be47700c32d,0xae09e25e493f7e47,0x710e05e401f5e477,0x872df5e401f9e42e,0x972df86f207a08bc,0x10a72df007208bc3,0xf7150f55f2aa09bc,0xd82df177aa08772d,0xf0a41df40a280df,0x78dad2dffc4e0dfe,0x5511589b1a03df17,0xd82df0ea0b7f62f1,0x2df2e71e0a772dfa,0xe75e7b1ea7b9b7ad,0xc77008ae82df0ea4,0x4e75e01ea2e61e05,0xe2c3e047f82df0e4,0x7726f7b9b6b6b75,0x5e786f773bf700e7,0x447092df0e477e2f,0xb6b6b74e2c6e7b00,0x4f700e7077c3f7b9,0xb0772af5e755f776,0x4411207b9bf1e47,0xf62f00aa0e01e7b0,0x207b1e0e8f0044a0,0x220e07b7b04e2002,0x12df435e0220b200,0xe23e487474419e40,0x7000e2ce1df22002,0xe260e7c302df7c4e,0x6dbfa0070aa06e84,0xe8007ae32dfa702,0x72260e7cebf7c8e7,0x22000e26e7877227,0x52df8b4e7002e24b,0x220e7270e260e8bc,0xe8752dfa70e05e7,0x860e7c2e2df7c8e7,0x2e4652df0048e76e,0x9b0e6b8e2df6b6e7,0xe45e70e477c9f774,0x9f2df8b4e7006e20,0xb70e05e73e260e8b,0xb0e7002e3b852df0,0xe7ae860e3b003df3,0x19e4112df438b8b2,0xe4fbf413e4874744,0x41312df112e8741d,0xe0773e487470e1ae,0x7c8e70e8552dfa70,0x8e76e860e7c3e2df,0x6b6e72e4352df004,0x4f7749b0e6b9e2df,0xdf001e45e70e4771,0xdf6b6e701b5e4452,0x7d3f7749b0e6b503,0x2df4300e45e70e47,0xa22185f13aa2df8a,0x61e01e21e64e06e2,0x3e01750f1de01e26,0xdf71e015512e0177,0x1e707b7b1e7951]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w155,w1,w2,w4,w5,w0,w3],[w173,w9,w2,w4,w7,w0,w3],[w173,w2,w10,w4,w7,w0,w3],[w20,w1,w2,w6,w4,w0,w3],[w20,w1,w2,w6,w0,w3],[w20,w1,w2,w4,w0,w3],[w19,w69,w1,w2,w5,w0,w3],[w19,0x2020222220202222,w1,w2,w5,w0,w3],[w19,w9,w108,w2,w5,w0,w3],[w19,w9,w1,w2,w6,w5,w3],[w19,w9,w1,w2,w42,w0,w3],[w19,w9,w1,w2,w7,w0,w3],[w19,w9,w128,w2,w5,w0,w3],[w19,w9,w2,w4,w7,w0,w3],[w19,w9,w2,w7,w0,w3],[w19,0x2323222223232222,w1,w2,w5,w0,w3],[w19,0x2a2a22222a2a2222,w1,w2,w5,w0,w3],[w19,w48,w1,w2,w5,w0,w3],[w19,0x2f2f22222f2f2222,w1,w2,w5,w0,w3],[w19,w24,w1,w2,w6,w5,w3],[w19,w13,w1,w2,w7,w0,w3],[w19,w100,w1,w2,w6,w5,w3],[w19,w49,w1,w2,w7,w0,w3],[w19,w67,w1,w2,w6,w5,w3],[w19,w21,w1,w2,w59,w0,w3],[w19,w21,w1,w2,w7,w0,w3],[w19,w108,w1,w2,0xffa0ffaaffa0ffaa,w0,w3],[w19,w108,w1,w2,w7,w0,w3],[w19,w108,w2,w10,w5,w0,w3],[w19,w61,w1,w2,w5,w0,w3],[w19,w1,w35,w2,w7,w0,w3],[w19,w1,0xc0c0ccccc0c0cccc,w2,w7,w0,w3],[w19,w1,w2,w138,w7,w0,w3],[w19,w1,w2,w33,w5,w0,w3],[w19,w1,w2,w66,w5,w0,w3],[w19,w1,w2,w64,w5,w0,w3],[w19,w1,w2,w180,w5,w0,w3],[w19,w1,w2,w43,w5,w0,w3],[w19,w1,w2,0xececeeeeececeeee,w5,w0,w3],[w19,w1,w2,w10,w6,w5,w3],[w19,w1,w2,w6,w30,w5,w3],[w19,w1,w2,w6,w39,w5,w3],[w19,w1,w2,w6,w7,w3],[w19,w1,w2,w6,w14,w3],[w19,w1,w2,w5,w0,w18],[w19,w1,w2,w7,w0,w3,w118],[w19,w1,w2,w7,w0,w3,w22],[w19,w1,w10,w5,w0,w3,w22],[w19,w2,w10,w4,w7,w0,w3],[w19,w2,w10,w7,w0,w3],[0xf0fffff0a0aaaaa,w1,w2,w6,w5,w0,w3],[0xf0fffff0a0aaaaa,w1,w2,w4,w5,w0,w3],[w168,w1,w2,w4,w5,w0,w18],[w86,w8,w1,w12,w4,w5,w3],[w86,w8,w2,w4,w7,w0,w3],[w86,w8,w4,w7,w0,w3],[w86,w1,w4,w5,w0,w3,w101],[w86,w2,w4,w7,w0,w3],[0x1313000013130000,w8,w1,w4,w5,w0,w3],[0x1313000013130000,w1,w2,w4,w5,w0,w3],[0x1f1f00001f1f0000,w1,w2,w4,w5,w0,w3],[0x2020000020200000,w8,w1,w4,w5,w0,w3],[0x2020000020200000,w1,w2,w6,w5,w0,w3],[w69,w8,w1,w4,w5,w0,w3],[w69,w1,w12,w4,w5,w0,w3],[w69,w1,w2,w96,w4,w5,w0],[w69,w1,w2,w6,w5,w0,w3],[w69,w1,w2,w4,w5,w34,w0],[w69,w1,w2,w4,w5,w0,w18],[0x2020303020203030,w1,w2,w4,w5,w0,w3],[0x2020a0a02020a0a0,w51,w12,w4,w5,w0,w3],[0x2020a0a02020a0a0,w1,w12,w4,w5,w0,w3],[0x2020f0f02020f0f0,w1,w2,w4,w5,w0,w3],[w72,w8,w1,w12,w4,w5,w3],[w72,w8,w1,w28,w4,w5,w3],[w72,w8,w1,w4,0xff22ff00ff22ff00,w0,w3],[w72,w8,w1,w4,w7,w0,w3],[w72,w8,w2,w4,w7,w0,w3],[w72,w8,w4,w7,w0,w3],[w72,w2,w4,w7,w0,w3],[w9,w24,w1,w2,w6,w5,w0,w3],[w9,w13,w1,w2,w6,w5,w0,w3],[w9,w13,w2,w4,w7,w0,w3],[w9,w8,w1,w28,w4,w5,w3],[w9,w8,w1,w4,w42,w0,w3],[w9,w8,w1,w4,w7,w0,w3],[w9,w8,w2,w4,w7,w0,w3],[w9,w8,w4,w7,w0,w3],[w9,w29,w2,w4,w7,w0,w3],[w9,0x5454545454545454,w2,w4,w5,w0,w3],[w9,w17,w2,w4,w7,w0,w3],[w9,w1,w12,w33,w4,w5,w0,w3],[w9,w1,w12,w4,w42,w0,w3],[w9,w1,w12,w4,w7,w0,w3],[w9,w1,w2,w63,w6,w5,w0,w3],[w9,w1,w2,w63,w4,w5,w0,w3],[w9,w1,w2,w33,w6,w5,w0,w3],[w9,w1,w2,w33,w4,w5,w34,w0],[w9,w1,w2,w53,w4,w7,w0,w3],[w9,w1,w2,w6,w4,w42,w0,w3],[w9,w1,w2,w6,w4,w7,w0,w3],[w9,w1,w2,w6,w4,w14,w0,w3],[w9,w1,w2,w6,w78,w5,w0,w3],[w9,w1,w2,w6,w84,w5,w0,w3],[w9,w1,w2,w6,w39,w5,w0,w3],[w9,w1,w2,w6,w32,w5,w0,w3],[w9,w1,w2,w6,w5,w0,w3,w80],[w9,w1,w2,w6,w5,w0,w3,w36],[w9,w1,w2,w6,w5,w0,w3,w23],[w9,w1,w2,w6,w42,w0,w3],[w9,w1,w2,w6,w7,w0,w3],[w9,w1,w2,w6,w14,w0,w3],[w9,w1,w2,w4,w162,w5,w0,w3],[w9,w1,w2,w4,w78,w5,w0,w3],[w9,w1,w2,w4,w41,w5,w0,w3],[w9,w1,w2,w4,w5,w38,w0,w3],[w9,w1,w2,w4,w5,w0,w18],[w9,w1,w2,w4,w42,w34,w0],[w9,w1,w2,w4,w7,w34,w0],[w9,w1,w2,w4,w14,w0,w3],[w9,w1,w71,w4,w5,w0,w3],[w9,w128,w2,w4,w5,w0,w3],[w9,w12,w4,w7,w0,w3],[w9,w2,w33,w4,w7,w0,w3],[w9,w2,w28,w4,w7,w0,w3],[w9,w2,w10,w4,w7,w0,w3],[w9,w2,w53,w4,w7,w0,w3],[w9,w2,w6,w4,w30,w5,w0,w3],[w9,w2,w6,w4,w7,w0,w3],[w9,w2,w6,w30,w5,w0,w3],[w9,w2,w6,w7,w0,w3],[w9,w2,w4,w84,w7,w0,w3],[w9,w2,w4,w30,w5,w0,w3],[w9,w2,w4,w70,w7,w0,w3],[w9,w2,w4,w32,w7,w0,w3],[w9,w2,w4,w7,w34,w0],[w9,w2,w4,w7,w0,w3,w80],[w9,w2,w4,w7,w0,w3,w76],[w9,w2,w4,w7,w0,w3,w22],[w9,w2,w4,w7,w0,w3,w23],[w9,w46,w4,w5,w0,w3],[w9,w10,w4,w7,w0,w3],[w51,w29,w12,w4,w5,w0,w3],[w51,w29,w2,w4,w5,w0,w3],[w51,w21,w12,w4,w5,w0,w3],[w51,w1,w12,w94,w4,w5,w0,w3],[w51,w1,w12,w4,w135,w0,w3],[w51,w1,w12,w4,w7,w0,w3],[w51,w12,w94,w4,w5,w0,w3],[w51,w12,w4,w135,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 3243 [0xe01551ce012211e0,0x22ebb8e25e7a7f71,0xe22ebb0e201e8b,0x6221e62e08e23ebb,0x971df1e7be00e29e,0x708bf0777bf061df,0x77d8fb4f770bf770,0x5f3e71af763e7d7f,0xf2e2c0e7801df76f,0xdf70076bf758f7c7,0xf674bf61b1b77c51,0xf62bfd9fa71df6e7,0xf1e62e1b0e0766c7,0x71df63e1bc1f77c8,0xa4f761bf5f7681f6,0x6f77bf2e2c2e1b67,0x1df64e1b07748f75,0xfb71df6861df6777,0xb0e0766b8f6eafa9,0x661df775bf1e62e1,0x1b671f871df63e1b,0x22e1b67901df763e,0x40020e1b0e21ea0e,0xe25121220e15513e,0xe40020e1b0e21ea0,0x4e25121220e15513,0xbb3e40e2000e10ea,0x4772e204e14e40e,0xdf1002e19020e1b2,0x1df2bba5fbb22d71,0x21e01ea4e229fc7,0xea00ebb223e8baa0,0x1e61e0802e206e23,0x2001e102e2ee60e2,0x2bb008e25e01100e,0xe20ebb3e21e8b2bb,0x60ebba5fbb23ebb1,0xbbbb006e28b0e3b2,0xe80e00e3b2bba5f,0x267ebb0e8b22ebb2,0xe12ebb2e61e03b3b,0xe13e01e17e03e104,0xe80e1b204e34e100,0xe15e8f71df823e14,0x3e14e80e1b204e34,0x1444e25e8081df82,0x121221e14e00f06e,0x1b2014e230e13315,0x412e20e12e59020e,0xb004e23b3bab4e24,0xe3b381df3b222ea,0x42e03d446eab0e26,0xe015509001b1b04e,0xbb2202e2440040,0x2e07e87e6f60df02,0x5519020e1b2004e2,0x1ea21e044220e401,0x21e42e8b2e4001e2,0x222e61e0904e204e,0xe4001e21ea4e26e6,0x204e22e42e20e8b2,0x6e6222e61e0904e,0xe07b7b021e100e10,0x1e34e13e0110e010,0x2e14e80e1b2012e2,0x23e31e8281df81e2,0xe2081df22020884e,0x21e826e7c2003e81,0xe2f71df22020884e,0x21e826e7c2003e81,0xeab0e202e3bab4e,0x76f3b226629eab22,0xf18e2444e2ab3b3b,0xe01104e152e16e00,0xe10e02e15e0119,0x2e16e02e14e010e,0xfa2df010e00e10e,0x44e102e16e02e13e,0x12e4042012216e24,0x12216e2444e151e,0xdf05e151e12e4042,0xb5f02202e20e0fa2,0xe13e070410e200,0xd71df04e7007b551,0x2e70e20011e00e70,0x4055001109001b1b,0xe21e17727e43e26e,0xf01e3b22e1b20e05,0xe699002022a5f2b5,0x3b3b261e1b2723b1,0xe92e68b76f5f2e1b,0xc71df7b41e92e1b7,0xb181df2e1b47747b,0x771e4a8fa8f6b6b9,0xe1b1e6b0e91e6b1b,0x81df1c25e1fbbe11,0xb1e1fbae13efb1c3,0x20e69663b3b66bef,0x2e3b228e68b8b1e6,0x8e60e265e26229e6,0xd21e130e128e61e2,0x11e21e3221e32266,0x1e6020e08e23e322,0xe0b5f0202fe63e2,0x2e60b5f1e06e23e6,0x2e6b11e021fe6bb,0x3e052e73e015515e,0x554e02e58e05e5,0xc2df144331e0d4e2,0x1e20441144213e26,0x1100e52e01e203c3,0x2033000cf003e300,0x21e01cf1e0bb204b,0x1e01e21e6020e02e,0xbb005e60e00cf02,0xcf3e02e23e02cfae,0xb312e7d3310fe600,0x3e3227e7d680e0,0x21cfe61e201fe0bb,0xe0b19f1df420778e,0x778e21e40e244223,0x22e4244225e0b420,0x221e01551023e0ae,0x5e21e0681df021e0,0x448f1df420020e1b,0xe47ea23125ef1df5,0x4ea2df440040e1b2,0x1ea4431457d2df54,0x20e1b5e2000e23e4,0x1df5448f1df3e400,0x4111e422113125ff,0x15513e40040e1b3e,0xdf12e22e40e1aa2e,0x22b2b20e9b1e26c2,0x110e4112211e2433,0x40040e1b1e4002e4,0x58d2df544ea2df3e,0x3e4113e41ea44314,0x13f2df1410040e1b,0x2c03df1e2517ea1e,0xd4f2df0d222a2df2,0xe41222b12e40c0e0,0x1120e53e40776e22,0xebb1e43cf44115ea,0xe1a0e15513e48040,0xb3e4112e40e10ea1,0xa4e15513e40040e1,0x2e4110012e40e1a,0xa1140e53e40770e4,0xe1b3e2000e2005e,0x3323220e303e3802,0x23e3001e8781df82,0x52f027b5f1df7b3e,0xbb881dfbb1ea8e0b,0xe0ba5f1dfa2007e2,0x2806e23ea02ebb5,0xe62e20226e67f1df,0x288602df82823e0a,0x21ebb0e25e7c002e,0xe03e7c21e8781df8,0xfbb881dfa0e81e20,0xdf88001e21e0b24c,0x267ebb0e0b2bb781,0xe02ebb2e61e0206f,0xb2bb4b4b0e81e20,0xb0b0b267ebb1e20e,0xb2e61e08b8b267eb,0x8ab4fc1df07042eb,0x4981df35cf107ba0,0xe109ab4dd1df010,0x286e2a81df3f81df,0xb0023b002e2fd1df,0x240f0e3b7a1df1e3,0xb22a81df23b23b1e,0xdf7b3e204e26c0b0,0x5e0bc60df027b6f1,0xb1e2bbb81dfbb223,0xdfa20022004e21e7,0x3ea02ebb5e0ba6f1,0x1df021e0804e24e0,0xae62e202206e0b7f,0xf820e823e00ebb22,0x25e7c002e288602d,0x7e7c0cbcb21ebb0e,0xb20e81e20e01ebb2,0xb24cfbbb81df2eb,0xb2cbcb88001e21e,0x61e0253f267ebb0e,0x20e60e04e22ebb2e,0xe12e08e204fe62e,0x7e68839f77a00ea0,0x4100fe6a220a0e02,0xaa1df340dff72df1,0x72df77a00ea391df,0x7b03b6c6c2ea0e0f,0xea2cbcb0aa4eeb7b,0x1e00e8082df77a04,0x4e0a0a0aa00aa1e6,0x2dfa472e0cbcb2e6,0x7b491dfa3000f89,0xcf1000fa92dfa472,0x200fd92df22107b6,0xff92df14122791df,0x92df78772891df00,0x7720e020205b0dfc,0x7b0d92df77aa92df,0xb92df77220dbbbb2,0xa020208e92df77a,0x7477447742a9f00a,0x1df0bbc3f7b4a2df,0xdf10a550df74aac7,0x7422021df307ba91,0x447221df3b91df29,0x447c91df4487070,0x2df7dd91df449701,0x7e91df1530b0dfbd,0xca2df55a38d8d76b,0x6b77cff91df8a1df,0xcf2bda2df11a1597,0x892df77a00eacc8,0x7c7cabd2df2ea0e,0xb1ea00ebbaa7b7b0,0xf77a02ea22b51df7,0xaa1e61e00e8992d,0x1e022d9fbe6a0a1e,0x81df2e7b47740044,0x6b9b1e7b5a2df7bc,0xb7b26f7b40049b6b,0x71df003e7b0bbbb7,0xea7b7ba6f7cf7bc,0x1df208a2df797477,0xdf74aa5107b1011a,0x5107b02a1df10550,0xa1df202297020441,0x1a2df1107b102024,0x9a2df77a2df77297,0xe251101206a1df15,0xdf0d222a2df22114,0xa2df3320c0e0d5f2,0xd7a1df0d1e22e1b,0xb10b2f81df21330d,0xe0b0e0f92df772e0,0xb00ebb0b0b1ea002,0xf772e0ba0b3ea0b0,0xe00e0b5e60e80a2d,0x7740044ee60b00b0,0xb6a2df7b9cf2e7b4,0xebb040041ecc1e7,0x203e27b0ecc7e7b0,0x1903df0e2803df1e,0x330d0d19f0d2101e,0x1e206e2511abf15,0x1df3b3ba1e00e15e,0xb66c6c63ebb0e839,0xb67ebb0e3b6bb9ec,0x6e22ebb2e61e00e3,0x3b3b2513df2340df,0xf20080e2391df2e2,0x691df8b8b262026c,0x891df0e8b791df8b,0x13dfa813dfa2e08b,0xaacf60204b4b28a5,0x81dfa2aa0e02ebb6,0xba6221ebba2a6cfb,0xe61e0802e23ebb68,0x6e01e21e65e01e21,0x2002e6c2f60040f6,0xcf691df991df82eb,0x1ebb2828bbbbbcfb,0x200268b8b61ebb22,0xd71df07b21e41ebb,0xfa6cf22a1df200bb,0xbbbb88791dfab91d,0xa81df8d91df82828,0x22eafbb061df6ebb,0xa5fbb24ebb68b8b6,0xe4001ebb6e6f8cf6,0xf07baa00110e07b1,0xb0013f8a1df0d71d,0x1dfaa91dfa7e0bbb,0xae91df63ebb0e849,0x8981df8c91df86,0x2bf2ebb0e7c64ebb,0xc4ff91df6bba5fbb,0xf29b0df6e2cebb66,0x91df0e23b3e2813d,0x200eb3b22b91df29,0xb2240f622021a1df,0xe4008b3b3b421df3,0xb1e2b3e0110e07b1,0x1e20e04e24e0bbb,0x688f60040fde6220,0xb3e2913df286e20e,0xf0e3bd91df1e3b23,0xb024a1df203b3a1d,0xdf3b3b0b0e08b3e0,0xb2ebb1e0b60e8891,0x3b67ebb2e0b002e3,0xb0e6bb40fcebb0e,0x6c3e0bacf0b8b0df,0xb0b4e8be91df4e0b,0x8b00b8b0b0800b8,0xb0b660e00b0022,0x229e01e8b001e0b0,0x28e7c3e27c2820e6,0xdf2e25e7c0203b2e,0xe24b1e2b13df28a0,0xcf65e23b22c13df1,0xb0225a1df1e26228,0xb3b08b8b6a1df8b3,0x7b00aa1df11a1103,0x2b3e00cfe2b4e00e,0xe64b01e204b0e0de,0xe1007b1100112bf,0x200e10e03e16e010,0x100e10e01e16e0be,0xe13cf12ea0e1004e,0x12e48040ebb40e00,0xfd72df1412e43e,0xea00f49f141e1ccf,0x2ea0e0d72df77a00,0x3ba1e7b03b3b6c6c,0xc6c2ea2eeb1e7b3b,0x7a04ea2cbcb7b7b6,0xa1e61e00e8e72df7,0xe61e080e0a0a1e0a,0x440e1ccf2e0cbcb2,0xe427e340df59f11,0x7b50e1441e14e00f,0xebb0e859f3b3ba0e,0xbb4ecb3e3b6c6ca3,0xbebb1e3b7ebb1e3b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w51,w12,w4,w7,w0,w3],[w51,w2,w94,w4,w5,w0,w3],[w51,w2,w4,w135,w0,w3],[w51,w2,w4,w7,w0,w3],[w51,w46,w4,w5,w0,w3],[w51,w10,w4,w5,w0,w3],[0x2323000023230000,w8,w1,w4,w5,w0,w3],[0x2323000023230000,w1,w2,w4,w5,w0,w3],[0x2323222223232222,w1,w2,w4,w5,w0,w3],[0x2a2a0a0a2a2a0a0a,w8,w1,w4,w5,w0,w3],[w48,w8,w1,w4,w5,w0,w3],[w48,w29,w2,w4,w5,w0,w3],[w48,w1,w2,w6,w4,w5,w0,w3],[w48,w1,w2,w6,w5,w0,w3],[w48,w1,w2,w4,w5,w34,w0],[w48,w2,w4,w7,w0,w3],[w55,w1,w2,w6,w4,w5,w0,w3],[w55,w1,w2,w6,w5,w0,w3],[w55,w2,w6,w4,w5,w0,w3],[w55,w2,w6,w5,w0,w3],[0x2f2f00002f2f0000,w1,w2,w4,w5,w0,w3],[0x2f2f22222f2f2222,w1,w2,w4,w5,w0,w3],[0x3020302030203020,w1,w2,w53,w4,w7,w0,w3],[0x3020302030203020,w1,w2,w4,w7,w0,w3],[w24,w8,w1,w12,w4,w5,w3],[w24,w8,w1,w52,w4,w5,w3],[w24,w8,w1,w121,w4,w5,w0],[w24,w8,w1,w4,w5,w0,w31],[w24,w8,w1,w4,w89,w0,w3],[w24,w8,w1,w4,w7,w0,w3],[w24,w8,w1,w5,w0,w3,w23],[w24,w68,w1,w2,w6,w5,w0,w3],[w24,w1,w183,w2,w6,w5,w0,w3],[w24,w1,w2,w52,w6,w5,w3],[w24,w1,w2,w96,w4,w5,w0],[w24,w1,w2,w121,w6,w5,w0],[w24,w1,w2,w121,w4,w5,w0],[w24,w1,w2,w10,w6,w5,w0,w3],[w24,w1,w2,w6,w4,w7,w0,w3],[w24,w1,w2,w6,w30,w5,w0,w3],[w24,w1,w2,w6,w70,w5,w0,w3],[w24,w1,w2,w6,w5,w0,w31],[w24,w1,w2,w6,w89,w0,w3],[w24,w1,w2,w6,w7,w0,w3],[w24,w1,w2,w6,w14,w0,w3],[w24,w1,w2,w4,w30,w5,w0,w3],[w24,w1,w2,w4,w5,w0,w31],[w24,w1,w2,w4,w5,w0,w18],[w24,w1,w2,w4,w89,w0,w3],[w24,w1,w2,w4,w7,w0,w3],[w24,w1,w2,w4,w14,w0,w3],[w24,w1,w2,w5,w0,w3,w36],[w24,w1,w2,w5,w0,w3,w23],[w24,w1,w6,w39,w5,w0,w3],[w24,w1,w6,w32,w5,w0,w3],[w24,w1,w4,w41,w5,w0,w3],[w24,w1,w4,w39,w5,w0,w3],[0x30300000ffff0000,w13,w1,w2,w4,w5,w0],[w13,w120,w1,w4,w7,w0,w3],[w13,w8,w1,w96,w4,w5,w0],[w13,w8,w1,w4,w5,w0,w18],[w13,w8,w1,w4,w7,w0,w3],[w13,w8,w1,w5,w0,w3,w23],[w13,w17,w1,w2,w96,w4,w5,w0],[w13,w17,w1,w2,w4,w5,w0,w18],[w13,w17,w1,w2,w4,w7,w0,w3],[w13,w17,w1,w2,w5,w0,w3,w23],[w13,w17,w2,w4,w7,w0,w3],[w13,w40,w2,w4,w7,w0,w3],[w13,w1,w130,w4,w7,w0,w3],[w13,w1,w12,w4,w7,w0,w3],[w13,w1,w2,w96,w6,w5,w0],[w13,w1,w2,w96,w4,w7,w0],[w13,w1,w2,w33,w5,w0,w3],[w13,w1,w2,w28,w4,w5,w0,w3],[w13,w1,w2,w64,w5,w0,w3],[w13,w1,w2,w26,w4,w5,w0,w3],[w13,w1,w2,w10,w6,w5,w0,w3],[w13,w1,w2,w53,w4,w7,w0,w3],[w13,w1,w2,w6,w4,w7,w0,w3],[w13,w1,w2,w6,w30,w5,w0,w3],[w13,w1,w2,w6,w5,w0,w18],[w13,w1,w2,w6,w7,w0,w3],[w13,w1,w2,w6,w14,w0,w3],[w13,w1,w2,w4,w30,w5,w0,w3],[w13,w1,w2,w4,w5,w102,w0],[w13,w1,w2,w4,w137,w0,w3],[w13,w1,w2,w4,w42,w0,w3],[w13,w1,w2,w4,w89,w0,w3],[w13,w1,w2,w4,w59,w0,w3],[w13,w1,w2,w4,w79,w0,w3],[w13,w1,w2,w4,w7,w34,w0],[w13,w1,w2,w4,w7,w0,w18],[w13,w1,w2,w4,w14,w0,w3],[w13,w1,w2,w5,w38,w0,w3],[w13,w1,w2,w7,w0,w3,w23],[w13,w1,w66,w4,w5,w0,w3],[w13,w1,w43,w4,w5,w0,w3],[w13,w1,w6,w39,w5,w0,w3],[w13,w1,w4,w39,w5,w0,w3],[w13,w2,w10,w4,w7,w0,w3],[w119,w1,w12,w4,w7,w0,w3],[w119,w1,w2,w4,w7,w0,w3],[0x3070307030703070,w1,w2,w4,w7,w0,w3],[w187,w8,w1,w4,w5,w0,w3],[w187,w1,w2,w4,w175,w5,w0,w3],[w187,w1,w2,w4,w5,w0,w3],[0x3131303031313030,w17,w1,w2,w4,w5,w0,w3],[0x3232000032320000,w8,w1,w4,w5,w0,w3],[0x3232000032320000,w1,w2,w4,w5,w0,w3],[w133,w1,w2,w6,w4,w5,w0,w3],[w133,w1,w2,w6,w5,w0,w3],[w133,w1,w2,w4,w5,w0,w3],[w147,w8,w1,w4,w5,w0,w3],[w147,w1,w2,w6,w5,w0,w3],[w147,w1,w2,w4,w7,w0,w3],[w120,w1,w35,w4,w7,w0,w3],[w120,w2,w10,w4,w7,w0,w3],[w120,w10,w4,w7,w0,w3],[w56,w1,w12,w4,w0,w3],[w56,w1,w2,w4,w0,w3],[0x3333000003030000,w8,w1,w4,w5,w0,w3],[0x3333000011110000,w8,w1,w4,w5,w0,w3],[0x3333000022220000,w8,w1,w4,w5,w0,w3],[0x3333000022220000,w1,w2,w4,w5,w0,w3],[w150,w8,w1,w4,w5,w0,w3],[w150,w1,w2,w4,w5,w38,w0,w3],[w150,w1,w2,w4,w5,w0,w3],[w8,w144,w1,w4,w5,w0,w3],[w8,w107,w1,w4,w5,w0,w3],[w8,w29,w1,w12,w4,w5,w3],[w8,w29,w1,w5,w0,w3,w23],[w8,0x7070505070705050,w1,w4,w5,w0,w3],[w8,w97,w1,w4,w5,w0,w3],[w8,w49,w1,w4,w7,w0,w3],[w8,w167,w1,w4,w7,w0,w3],[w8,w105,w1,w4,w5,w0,w3],[w8,w68,w1,w4,w5,w0,w3],[w8,w21,w1,w12,w4,w5,w3],[w8,w21,w1,w4,w59,w0,w3],[w8,w21,w1,w4,w7,w0,w3],[w8,0xa2a2a0a0a2a2a0a0,w1,w4,w5,w0,w3],[w8,w87,w1,w4,w5,w0,w3],[w8,w99,w1,w4,w5,w0,w3],[w8,0xa8a8aaaaa8a8aaaa,w1,w4,w5,w0,w3],[w8,w127,w1,w4,w5,w0,w3],[w8,0xaaaaaaaa22220000,w1,w4,w5,w0,w3],[w8,w61,w1,w4,w5,w0,w3],[w8,w60,w1,w4,w5,w0,w3],[w8,w1,0xb0b0a0a0b0b0a0a0,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 3050 [0xbb0e849f3b3ba0e0,0xb6bb9ecb66c6c63e,0x61e00e3b67ebb0e3,0xf200e21de22ebb2e,0xb2250e1441e13e00,0xe0b24ebb7e4b7b7,0x3b7ebb1e0bbbaecb,0xebb7e4b1e0bebb1e,0xb26bbaecb0e0b24,0x61e03b3b267ebb0b,0xccf11a1102ebb2e,0xfe011e514e00e7b0,0xfe4b11ce01e10e,0xe08e2be01e10cfe0,0xb20223e0b169f020,0x20e08e20e42000e0,0x20e420024007e8b0,0x100e11e01e14e08e,0xe80e1b9e200e1001,0x5e80b1df80e25e34,0xe25e34e80e1b9e2,0x24e48e25e81b1df8,0x428b1df074004400,0x43e3183b1df5b1df,0xf3e34e80e1ba0400,0xf3e87b1df8aa6b1d,0xb0b07e1331182b1d,0xdf80b117e30e80e1,0x86e4b0227e3889b1,0xcb1e4b613df1e4b2,0x4b1df1ecb1b1dfae,0xa27b1df5b1df2ad2,0xb1ead1e3b081df2,0x8ba9b1df0b0b8b8b,0x207400440020b98f,0xdb1df4114422c1df,0x40043e318bb1df8,0xac5f45e34e80e1ba,0xf3e35e80c1df8aa4,0x22c1df233118ab1d,0xf84be8cb1df41144,0x5e14e83e11e83c1d,0xfb1df884ac5f42e3,0x81c1df8404fe34e8,0x77220ae2ee30e11e,0x4c1df2e45e8b1420,0x2077010ae20e4244,0xe144213e21e1400,0xe27267c2df3bbc85,0xb203df0b222eab6,0x8c14e26eab0e260e,0xe12e58020e1b1e2,0xe23e1222e31e10e2,0x2ab1f1dfab222e34,0x24e41e12e5590df8,0xe9b1e2fb34e23e12,0x12e20e1b70df0d20,0x102df0d7e22e30e2,0x51e21e30e5fb0e0d,0xf42886e244324422,0xe0b102df0b441f1d,0x20e42442242e29b0,0xab20f1dfab20e07e,0xe0b402df0b22dcf,0xb22eab2ab2ab4e26,0x1229b9b72e2ab0b0,0x44022e3227e3220e,0x2dfc42df32ff42df,0x7ba448abd42dfe4,0xbb80df672df572df,0x44c42df4572df48a,0x92dfab441104479f,0xdf0e12e511f84ab5,0xe211ae411f11fbc1,0x2b2b20e9b1e2fb14,0xdfb80df45e33e211,0x11fb30e4d42dfb80,0x70dfb70df40e9b44,0x41b70dfcc1df0e1b,0x1e2514e21e41e32e,0xe33e2112b2b20e9b,0x7b50f004252df05,0xdf432d1df34c2df1,0xf0886b34dc1df951,0xe726cc2df3b192d,0xf07872df442b4fab,0x8ab795f1d2df492d,0xb3115107b72df6b3,0x3e4e42df4672df46,0xe5fbfb41ccd2df1c,0x557e4fbec1df0e30,0x82e4f42df7b7b0e4,0xd2df6b44592df448,0xe47c1dfab9b0e6bc,0xb8877a00a446b6b7,0xf292dfabac1df2ea,0xc1df6692dfabbc1d,0x1dfed4e2df0e2dfe,0x88981df2d1df66cc,0x2c1f2eab7878abab,0x41eab03f0d1df2,0x92df44882e4052df,0x9b0e6bae2df6b447,0xb6b4484e48c1dfab,0xce2df07972df1e46,0xdf0d7e2518ab372b,0x43e22e10c0e0d6f2,0x7f2df0d7e244321e,0x213e20e3110c0e0d,0xb0e42886e2441144,0x43e29b0e0b6f2df0,0xfab20e07e20e421e,0x3df0b23b3b2392d,0x1e20eab0e260e0b3,0xdf004ab0b0b23eab,0x3df6b1e4882e4152,0x49c1dfab9b0e6b60,0x1d1d446b6b0eab4e,0x5116b6b9b9b76b77,0x30ea80df0d1df2e3,0x211229b9b72e256e,0x1e42e318e31e2112,0xe44e7ea0df74479f,0x4e7dd74411e42e32,0x2dd74411e42e32e4,0xd1df13e49c9c5e42,0xe75e210e22e3441,0xe14142e3112e32e4,0x3d1df0e12e314142,0xe200220e33e440df,0xb4e2660e2ab22003,0x31eab0b22eab20ea,0xe3121211fb14e22e,0xe22e30e20e33e11,0x2330e13e41217e21,0xe24411442211e,0x2dcfab22eab006e2,0x4e260e0b502df0b2,0xb0b20eab20eeb2ab,0x6e33e11e213e2ab0,0xd1dffb121212e322,0xa0aa08d1df312127,0xecf31226922dfa00,0x1df65eab88770aa0,0xf10f332df132df8d,0x7878229922667d1d,0xe21eab07fecf3eab,0xbfcf0b222eab006,0xeab1e2ab280e260e,0xb02e3b00ab0b0b23,0xbab1eeb60e3b6aba,0xaab0e3b1eab1e2a,0xdf3b3b65eab2e3b0,0xabab1eeb60e3b582,0xbab224d1dfab4e3b,0x3fb2e1414ab0e3ba,0xd1df0e12e314144e,0xe12e4440df440dfa,0x60e220f0b4e22e40,0xdf20d20e3b6623b6,0xb0b223b23b1e27d1,0x206e2ad1df3d1df0,0x13e2112a2df0e10e,0xba2df021050e1442,0x5e21423fd1df33,0xe144213e20e12211,0xf33cb2df22100250,0xdf519ab142330e1d,0x5c2df0e100410bd1,0x14bd1dfa7f4389f3,0x7268c2df0e3b0025,0x726dc2df3b088002,0x30442661dfab0e,0xb795f2d2df492df1,0xe310e40e1414519a,0xfbcd1df32e15efb0,0xeab77a00a44117e4,0x692dfab3b5eab882,0x5e2df1e2dfcd1df6,0x81df89f66ad1dffd,0xf2eab7878abab99a,0xf0041eab6c6c22d7,0xab0e41b1b2e4b42d,0x2df6b44792df444e,0x45d1dfab9b0e6bbe,0xf1002e46b6b0e94e,0xe0b519ab372bde2d,0xe1310e40e16efb14,0x11440e0b2e12e0b0,0x4f2df0b224eab6e2,0xe421e43e29b0e0b,0x5f2df0b224eab6e2,0xb23eab3e29b0e0b,0xf0b224eab6e2ab0b,0x1e43e29b0e0b7f2d,0xf0b224eab6e20e42,0x1e43e29b0e0b8f2d,0xb222eab006e20e42,0xab3e260e0baf2df0,0xab84e0bab0b0b23e,0xe0b103df0b0b61e,0xe3b0eab0e0b1eab6,0xbabab0b0babab0b2,0xb23b23b23b6e2ab0,0x28d1df20d0e260e3,0xb22cd1df23b23e3b,0xeab2ea8f0043b0b0,0x9b0e6b703df6b445,0x8f0eab4e46d1dfab,0xe13e370e11d140ea,0xe10e33e19ed1df34,0x3b2661e20e511551,0x23b22ecf292e262e,0x6ced1df6c0b2e23b,0xe22b12e41105e20e,0x121105e250e11e43,0x11e43e211c03df0e,0x74479f1e405e450e,0x3e22e42e7111b0df,0x1e10e73e20e10e20,0xf1e3b0023b006e25,0xcbcb3e260e3b823d,0xe1df990e0b223b2,0xa6c0b0b2289f0e2,0xdf3b3b65eab2e3b0,0xabab1eeb60e3b682,0xeab3b2e1dfab4e3b,0x804e3b002ab0e3b0,0xb403df3b3b65eab8,0x2e3babab1eeb60e3,0xe3b002ab0e3b2eab,0xb882e3b62eab0224,0xb0e3b2eab0e3baba,0x2df521e10778e2a,0x50f225512e231250,0x78e2150f1215111e,0xf12212e21e14e507,0x123722df02101e50,0xe01b1b09e23e1df,0xe10011001551e1,0x1b1b09e200b0b21e,0x1e100e11e03e10e0,0x73113177100e10e0,0x17733e0207b0e720,0x71e015514e01e7b0,0x6f4e1df2207b1e07,0xb4e01b1b09e200c,0xe19e02b2b23e026e,0x110011004e15e01,0x15e017134e00e11e,0x2e107b1e0771e01e,0xe02e2be68e24b220,0xebc4e21e63e0220,0xbc00e20ebc0e2020,0x2eeb22003ebc66bc,0x6cb04e21e62e02e2,0xbcb01e2de00eebbe,0xc1df006eeb2efe6c,0xc61e1b7e1df3b3b5,0x9e1dfcb0cbcb66c6,0x1b003b05e1df1ecb,0xcb2e1df2ecb1e62e,0x63e1b60e3b661bcb,0xe1b07eeb2e1b1e3b,0xb8e1df3b3b6c1df0,0xcb0cbcb66c6c61e1,0xb06e1df1ecbae1df,0xdf2ecb1e62e1b003,0x60e3b661b2ecb4d1,0x8e22e1b1e3b63e1b,0x20e12e21e1551077,0x210e50778e21e32,0x20e3222e30e2330e,0x202e30e50e08e233,0x50e08e23e01e300e,0x8e23e31e0221e03e,0x1e11e3fb321e1077,0x71512e320e3221e3,0x778e255113b0f10e,0x15e30e12e2114e50,0x2e25e300116e031,0xe32e22e33e04e54e,0x1fb3e11e30216e22,0xe01e203110e3220e,0x20e02e12e0100e11,0x1e1d2e210e21e10e,0x3e25e3441e1d4e2,0x3e2be31e21e34e8,0x4e23e31e21e13e81,0xe6960df02e2bb220,0x52f02e2bb2204e2d,0x10e1b4e2112e2de6,0x21ea222e1aa00100,0x20e1b0e2001ea4e,0x22ea2e2155aa0010,0x8020e1b20e04e12e,0xe01ea2e2112206e1,0xe21e42e21e0b2e41,0xe60e27e62c02e204,0xe34e80e1b3e27e36,0xe34ea7be1df72111,0x111e34e80e1b3e27,0xe12e24ea7ce1df72,0x552e40020e1b3e20,0xe20e14e21e4220e1,0xe1552e40020e1b3,0x34e2112e22e40e2,0x2ee0f0010010e1b1,0x34e21e301ea113e2,0xe304e80e1b3e20e,0xe303e31e8de1df82,0xe80e1b3e20e14e21,0x31e8ee1df820e304,0x1b1e2334e212e23e,0x2e22e30f0020020e,0xaa22aa5527fe1df7,0x34e01b1b028e05e3,0x7e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w8,w1,w148,w4,w5,w0,w3],[w8,w1,w35,w4,w7,w0,w3],[w8,w1,w139,w4,w7,w0,w3],[w8,w1,w12,w4,w7,w3],[w8,w1,w2,w28,w4,w5,w3],[w8,w1,w2,w26,w4,w5,w3],[w8,w1,w2,w4,w41,w5,w3],[w8,w1,w2,w4,w5,w0,w156],[w8,w1,w2,w4,w5,w0,w31],[w8,w1,w2,w4,w5,w0,w18],[w8,w1,w171,w4,w5,w0,w3],[w8,w1,w71,w4,w5,w0,w3],[w8,w1,w90,w4,w5,w0,w3],[w8,w1,w52,w4,w5,w3],[w8,w1,w33,w4,w5,w0,w3],[w8,w1,0xd0d0f0f0d0d0f0f0,w4,w5,w0,w3],[w8,w1,w66,w4,w5,w0,w3],[w8,w1,w28,w4,w5,w3],[w8,w1,w64,w4,w5,w0,w3],[w8,w1,0xe0e0f0f0e0e0f0f0,w4,w5,w0,w3],[w8,w1,w43,w4,w5,w0,w3],[w8,w1,w26,w4,w5,w3],[w8,w1,0xf0f0f0f030300000,w4,w5,w0,w3],[w8,w1,w109,w4,w5,w0,w3],[w8,w1,w170,w4,w5,w0,w3],[w8,w1,w143,w4,w5,w0,w3],[w8,w1,w4,0xf3f3f0f0f3f3f0f0,w7,w0,w3],[w8,w1,w4,w41,w5,w3],[w8,w1,w4,w32,w7,w0,w3],[w8,w1,w4,w5,w50,w3],[w8,w1,w4,w5,w0,w3,0xffffffff03030000],[w8,w1,w4,w5,w0,w3,w146],[w8,w1,w4,w5,w0,w3,w156],[w8,w1,w4,w5,w0,w3,0xffffffff22220000],[w8,w1,w4,w5,w0,w3,w80],[w8,w1,w4,w5,w0,w3,w31],[w8,w1,w4,w5,w0,w3,w18],[w8,w1,w4,w5,w0,w3,w174],[w8,w1,w4,w5,w0,w3,w114],[w8,w1,w4,w5,w0,w65],[w8,w1,w4,w5,w0,w156],[w8,w1,w4,w5,w0,w31],[w8,w1,w4,w5,w0,w18],[w8,w1,w4,w5,w0,w101,w23],[w8,w1,w4,w7,w0,w3,w101],[w8,w1,w4,w7,w0,w3,w22],[w8,w1,w4,w7,w0,w3,w23],[w8,w2,w10,w4,w7,w0,w3],[w8,w10,w4,w7,w0,w3],[w144,w1,w2,w6,w5,w0,w3],[w144,w1,w2,w4,w7,w0,w3],[0x3333333330300000,w1,w2,w6,w5,w0,w3],[w107,w17,w1,w2,w4,w5,w0,w3],[w107,w1,w2,w6,w5,w0,w3],[w107,w1,w2,w4,w7,w0,w3],[0x3f2a3f2a3f2a3f2a,w1,w2,w4,w7,w0,w3],[w93,w1,w2,w6,w4,w5,w3],[w93,w1,w2,w6,w5,w3],[w93,w1,w2,w4,w7,w0,w3],[0x4c4c4c4c4c4c4c4c,w1,w2,w4,w59,w0,w3],[w100,w1,w2,w5,w0,w3,w36],[w29,w1,w12,w5,w0,w3,w23],[w29,w1,w2,w4,w5,w0,w18],[w29,w1,w2,w5,w45,w0,w3],[w29,w1,w2,w5,w38,w0,w3],[w29,w1,w2,w5,w0,w3,w118],[w29,w1,w2,w5,w0,w3,w36],[0x50505050d0d0d0d0,w1,w2,w4,w5,w0,w3],[0x50505050dcdcdcdc,w1,w2,w4,w5,w0,w3],[w172,w1,w2,w5,w0,w3,w23],[w37,w1,w2,w6,w4,w0,w3],[w37,w1,w2,w6,w0,w3],[w37,w1,w2,w4,w0,w3],[w178,w1,w2,w4,w5,w38,w0,w3],[w17,0x7070303070703030,w1,w2,w4,w5,w0,w3],[w17,w97,w1,w2,w4,w5,w0,w3],[w17,w49,w2,w4,w7,w0,w3],[w17,0x8888cccc8888cccc,w2,w4,w7,w0,w3],[w17,w21,w2,w4,w7,w0,w3],[w17,w145,w2,w4,w7,w0,w3],[w17,w40,w2,w4,w7,w3],[w17,w1,w35,w2,w4,w7,w0,w3],[w17,w1,w2,w71,w4,w5,w0,w3],[w17,w1,w2,w90,w4,w5,w0,w3],[w17,w1,w2,w192,w4,w5,w0,w3],[w17,w1,w2,w33,w4,w5,w0,w3],[w17,w1,w2,w43,w4,w5,w0,w3],[w17,w1,w2,w191,w4,w5,w0,w3],[w17,w1,w2,w109,w4,w5,w0,w3],[w17,w1,w2,w4,w32,w7,w0,w3],[w17,w1,w2,w4,w5,w0,w3,w18],[w17,w1,w2,w4,w5,w0,w65],[w17,w1,w2,w4,w5,w0,w18],[w17,w35,w2,w4,w7,w0,w3],[w17,w2,w112,w4,w7,w0,w3],[w17,w2,w4,0xf5f5f0f0f5f5f0f0,w7,w0,w3],[w17,w2,w4,w32,w7,w0,w3],[w17,w2,w4,w7,w0,w3,w22],[w17,w2,w4,w7,w0,w3,w23],[w151,w1,w2,w4,w5,w0,w3],[0x55550000dddd0000,w1,w2,w4,w5,w0,w3],[0x55550000ddddcccc,w1,w2,w4,w5,w0,w3],[0x55550000f5f50000,w1,w2,w4,w5,w0,w3],[w159,w1,w2,w4,w5,w0,w18],[0x5555555550500000,w1,w2,w6,w5,w0,w3,w36],[0x5555555550505050,w2,w4,w7,w0,w3],[0x5757000057570000,w1,w2,w4,w5,w0,w3],[0x5a5a5a5a5a5a5a5a,w1,w2,w5,w0,w3],[0x5d5d00005d5d0000,w1,w2,w4,w5,w0,w3],[0x5d5d0c0c5d5d0c0c,w1,w2,w4,w5,w0,w3],[w54,w67,w1,w2,w6,w5,w3],[w54,w21,w1,w2,w6,w5,w3],[w54,w1,w2,w6,w4,w5,w3],[w54,w1,w2,w6,w5,w3],[w54,w1,w2,w4,w5,w0,w3,w114],[w54,w1,w2,w4,w5,w0,w3,w22],[w54,w1,w2,w4,w59,w0,w3],[w54,w1,w2,w4,w7,w0,w3],[0x6666666666666666,w1,w4,w5,w0,w3],[w134,w1,w2,w6,w5,w0,w3],[w134,w1,w2,w4,w5,w0,w3],[0x7070505070705050,w1,w2,w4,w5,w0,w3],[w97,w1,w2,w6,w5,w0,w3],[w97,w1,w2,w4,w7,w0,w3],[0x7575000075750000,w1,w2,w4,w5,w0,w3],[0x7777000077770000,w1,w2,w4,w7,w0,w3],[w49,w1,w2,w53,w4,w7,w0,w3],[w49,w1,w2,w6,w4,w7,w0,w3],[w49,w1,w2,w6,w7,w0,w3],[w49,w1,w2,w6,w14,w0,w3],[w49,w1,w2,w4,w7,w34,w0],[w49,w1,w2,w4,w14,w0,w3],[w105,w1,w2,w6,w5,w0,w3],[w68,w1,w2,w6,w4,w5,w0,w3],[w68,w1,w2,w6,w5,w0,w3],[w67,w1,w2,w6,w4,w7,w0,w3],[w67,w1,w2,w6,0xffa0ff00ffa0ff00,w0,w3],[w67,w1,w2,w6,w7,w0,w3],[w67,w1,w2,w6,w14,w0,w3],[w67,w1,w2,w4,w14,w0,w3],[w67,w2,w6,w30,w5,w0,w3],[w67,w2,w4,w30,w5,w0,w3],[w21,w1,w130,w2,w4,w7,w0,w3],[w21,w1,w12,w2,w4,w7,w0,w3],[w21,w1,w12,w4,w59,w0,w3],[w21,w1,w12,w4,w7,w0,w3],[w21,w1,w12,w4,w141,w0,w3],[w21,w1,w2,w6,w4,w7,w0,w3],[w21,w1,w2,w6,w59,w0,w3],[w21,w1,w2,w6,w7,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 2886 [0xe86e27e300fe05e3,0x1e8221b1df220201,0x1e86e25e7c5ebc2,0xc21e8220b1df2202,0xf22781df25e7c5eb,0x3e7c002e20e020c,0xecb1e68801e21ecb,0xe26600e3b261e1bb,0x8602df82333e2004,0x1e303201e200222e,0x1cf7e00e203e30e0,0xe31e01e21e010100,0xe134e24e16e21e01,0x5e3212121221e130,0xe22e04e50e08e244,0x1e01e50e00e51e01,0x31e27e0b0e3238e2,0x21e30e51e3552232,0x1216e22e10e3238e,0x5e21e30e11e31122,0x4e30e505203e28e3,0x25e55e23321e3002,0x15e29e355105106e,0x21100e101206e25e,0x21e50f136f0e1312,0xe12e323235e1012e,0x1590df8abdcfab25,0x4205e20e14e210fe,0x4e20e42441522e40,0x41522e404206e244,0xe02e10e26e00e424,0x11e069f021e01e21,0x3303220e4200152,0x3c25e3232e23320e,0x4cfbb7f1df02e23c,0xdf0202c60df0bbbb,0xa30ec60df0a223f1,0xc60dfc60df20a82f,0xe20ec60df02f6f23,0x4e23e0152101fe04,0x5e23e0152101fe0,0x42001105e0b10e2,0x1e41522e49f1df42,0xe30e02e212e032e0,0x7f230afe02cfbe01,0x16e86e0b7e31e021,0xe0b9e31e52e3fb55,0xe1330e1fb0e16e86,0x404205e20e12e232,0x1fe06e452441002e,0x276e20055000e510,0x66de7201e2be1df2,0x3e20e7c821df7c22,0x2e32320e13323313,0xd87af1df724772e2,0xf6e9c10e8c41551d,0x1dd77bf1df779c77,0x2e27209e21551155,0x1e7af1df3e70b5e7,0x21e106fe370e0b26,0xfe13b0df89bf8f9b,0x15505e45e0b5e312,0x180dfce0b1e13e31,0x501511554e1180df,0xfe05e59e07e3110,0x5335e0b4e30b0b30,0xb323e30b0b5503e,0x503e5335e0b4e30b,0x7e0b7e323e30b0b5,0xb7e322defb4e50e3,0x1e1cefb5e10e37e0,0xe0b119e03e200be2,0x503e5950df950dfd,0x3221e950df50b0b5,0xe87302df72e203fe,0x6e200fe37e81e33,0x1e50afe03552551e,0x35525533236e2be0,0x3efb1c402df1c2e2,0xbefb1e57efb0b552,0x2e231121133236e2,0x1123efb1c502df1c,0x2e2befb1e17efb0b,0x2fb23e35e48e20e1,0xf0b4e65e7c61e0b2,0x20b226601e0bde1d,0x9e69e7c62e2ae628,0x266022f8f24e62e2,0x2fe1df21e66e263e,0x4b220026be74e61e,0x221e6020e02e22e0,0xf8e6cb021e01e2bb,0xe02e23e0bb05e61c,0xfe62cf01fe6cbcb3,0x1e35e01e6b3e015,0xe6b330e00e6b1e,0x2be65e21e40f220e,0x500a7e622660e00e,0xfb552e307501e30e,0x377ca0dfa02df0e3,0xb0210335310e6b3e,0x1e30e100ab02dff,0x2df0e1fb112e3071,0x15110e6b3e3779c0,0x3b005e202204b223,0xe262220f1e3b002,0xe23b23b22b02df29,0xb6c0b0e2c02df0b1,0x68b8b22ebc2e29ee,0xc22bcbc220ebc0e2,0x1e17e214e22e33eb,0x32e1410e43311e9c,0x242612df29e311be,0x12df3e30e8712df8,0xe30e8812df848e39,0x3e203e202204b225,0xe21e826e7c00220,0x8712df8220ecb228,0x4e0b2e424207e21e,0xe6b772e42442422,0x666b6b11e1d9b9b7,0xd1e1441e1d441e1d,0x20e1aa661e6b12e1,0x21e1a12df11d50e1,0x15e20e12e424245e,0x112efc1e14411442,0xe10efc1216612e4,0x2df1173f140e11e4,0x2df1e1d30f3e1d3a,0x12df1d1226611d47,0xd441d1d11441d1da,0x114efc1e105f50e1,0x51e15e41e2661122,0xd551d55e8b12e1d5,0x12e404207e2551e1,0x9e150e144213e20e,0x11e20e12e42b2b20,0x2ecc2e250e144112,0x441e1d221d1d3e2,0xdf2e064f7ae0971e,0x9c1dfd3f222dfd12,0x1dfc9f122dfe12df,0x6570df570df1e05d,0x3e6181df0570df4e,0x6e03bf01fe02c6e0,0x1df14f022dfc12df,0xae6181df2e63e08c,0xf570dff12df11fe0,0x1d0afe66d1df570d,0x4d0422df706221d,0x522df412110031df,0xbba0622df0ea110,0xee6a622df77a5e02,0x2df77a4e0aa0bba0,0x4e020227002fe652,0xee6a008ae22dfa6,0xaf22dfa64e0700a7,0xe61e210fe004fe68,0x101220a0aa22002f,0xf3cbf122112bbf51,0x110c22df42122046,0x22df12211239f413,0x4110f22df401442e,0x70aa220fb032df15,0x132df0b110155120,0xf1e3221e841143e3,0x4122be3287ebf7db,0xf0b110b221efb411,0x2fb1c332df1c922d,0x8020713df2a06efb,0x7c65ebcab877222e,0xea2e06ebc88771e,0x6a77c22dfbe6a220,0x81e00ea0e02200fe,0x225e6be73e1df77,0x5e7ab0e782277a77,0x262e778f765e775f,0x10f77cd4f4e7cce6,0x313df79e6228ae67,0x2df77880f677ecf7,0x1100176de762e7b0,0x220770011a10a122,0x267432df70ea0550,0x4d0e30fd0f30faa2,0x770411410a8e3aa,0x8532df80ea0e3022,0x41140e2b5e37ea8,0xe2b632df4e2b04e8,0x1ee0f1e120024e30,0x7e18ea4e107700e1,0xdf0c1e8b330b1e0c,0x2df0b1e120c0ca32,0xdf1e7a1d1d10b193,0x205fe0d13df00e60,0x7706e400118fe61e,0x1e21e08ea551220,0xde2b3e008fe2b7e,0xe322077001108e30,0x5e38ea7d32df7a1,0x32df7a1e34e80011,0xa01fa4222e06ea7e,0x5c047b042df7b4e4,0x10e044aa0e401e6b,0x47b142df7b6e40ea,0xe40e044aa3e6b5c0,0xf32df0a04420e414,0x1ea1e6b0e5c6e45c,0x6b4fa0df4e5c03e4,0x1fa442df040a044,0xa0a5c00242df0e0,0x2df7b2e6b0e5c2e4,0xe5c01e6b5c07b34,0x10b0b6b05011512b,0x7b7e40026b122122,0xe4046b42b223e,0x1e7b44142df1e422,0x6227e0aa228002ea,0x4b4b0e00ea0aa2e,0xe6242df6f32df1e6,0x8fe2b7e01e21e03,0xe30a00400de2b3e0,0xe31e10040e1b402,0x1e31e42e8542dfa4,0xe1b40330e102002,0x4e8642df143e1004,0xe21e34e807e230e1,0x4e1ce82e10045e33,0xe11e42e8842df22,0x42df200a60df7e23,0x22df280e24e3b026,0x42df2742df23b226,0x5e120028b3b3b228,0xe01e4b7ea3e10770,0xe6221e0a22642df8,0x1ecb04b4b001e83,0x2df7a60df772bb4e,0x42df772bb6b0df74,0x1df0d5f842df77a6,0x42df77a00bbaa286,0xe7f05e87e6d5f0a5,0xe1b3e40e7b41e022,0xe6b1e7b942df7b40,0xb44001e7b000e401,0xe3b00bb0b0b446b6,0x4667e87e6860df02,0xdf7b40e1b3e40e7b,0xb00443ecc1e7ba42,0x1e144140ecc5e7,0x1aa0010010e1b103,0xe132fb42df1ea2e,0xf0e4207300310015,0x750f0e4232f152d,0x14e32f0e1ba03001,0xdf3ea4aa252df155,0xdf2c00aa2232f052,0xe47727bf07020f32,0xe6b4042df44004,0x2b2dfa775e4000e4,0xa242dfaa2c0a008a,0xf2e60e00ea0aa1e6,0x44004e4771e022c7,0xe400e6b4342df,0xe477446b6b4402e4,0x2e41e00e6b0e4004,0xb32df04e46b6b440,0xe48e70e4442df1e4,0x2926e04e4c32df02,0x20207b0df8c72df9,0xc8a282df8821b2df,0xe47726e1df0a0202,0xe402e6b2e4004,0xa008a182dfa775e4,0xea0aa2e61e02c0,0x11e0225e1df0e60e,0xe12e48842e7b003e,0x2df092e02e412e05,0x4e4772b8f07020f3,0x4142df3e40e01e7b,0xa775e4000e400e6b,0x1e00e94e08a3b2df,0xea0aa1e6a242dfaa,0x1e0228bf2e60e00]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w21,w1,w2,w6,w14,w0,w3],[w21,w1,w2,w4,w5,w0,w18],[w21,w1,w2,w4,w59,w34,w0],[w21,w1,w2,w4,w7,w34,w0],[w21,w1,w2,w4,w141,w0,w3],[w21,w1,w2,w4,w14,w0,w3],[w21,w12,w46,w4,w5,w0,w3],[w21,w2,w169,w4,w5,w0,w3],[w21,w2,w46,w4,w5,w0,w3],[w21,w2,w10,w4,w7,w0,w3],[w21,w2,w6,w30,w5,w0,w3],[w21,w2,w4,w30,w5,w0,w3],[0xa0a0a0a0e0e0e0e0,w1,w2,w4,w5,w0,w3],[0xa0a0a0a0ecececec,w1,w2,w4,w5,w0,w3],[w108,w2,w10,w4,w5,w0,w3],[w145,w1,w2,w4,w7,w0,w3],[w132,w1,w2,w6,w4,w5,w0,w3],[w132,w1,w2,w6,w5,w0,w3],[w87,w1,w2,w6,w5,w0,w3],[w87,w1,w2,w4,w5,w34,w0],[w87,w2,w4,w7,w0,w3],[0xa8a88888a8a88888,w1,w2,w6,w5,w0,w3],[0xa8a8a0a0a8a8a0a0,w1,w12,w4,w5,w0,w3],[w99,w1,w12,w4,w5,w0,w3],[w99,w1,w2,w6,w5,w0,w3],[w99,w1,w2,w4,w5,w34,w0],[w99,w2,w10,w4,w5,w0,w3],[0xa8a8fcfca8a8fcfc,w1,w2,w4,w5,w0,w3],[0xaaaa0000a0a00000,w1,w2,w4,w5,w38,w0,w3],[w40,w1,w2,w4,w41,w5,w3],[w40,w1,w2,w4,w5,w0,w65],[w40,w1,w2,w4,w5,w0,w18],[w40,w35,w2,w4,w7,w0,w3],[w40,w2,w4,w32,w7,w0,w3],[w40,w2,w4,w7,w0,w3,w22],[w40,w2,w4,w7,w0,w3,w23],[w127,w1,w2,w6,w5,w0,w3],[w81,w1,w2,w6,w4,w5,w0,w3],[w81,w1,w2,w6,w5,w0,w3],[w160,w1,w2,w4,w5,w0,w18],[w61,w1,w2,w6,w4,w5,w0,w3],[w61,w1,w2,w6,w5,w0,w3],[w61,w2,w4,w7,w0,w3],[w73,w1,w2,w6,w4,w5,w0,w3],[w73,w1,w2,w6,w5,w0,w3],[w73,w1,w2,w6,w5,w0,w3,w36],[w60,w1,w12,w4,w5,w0,w3],[w60,w1,w2,w6,w5,w0,w3],[w60,w2,w4,w7,w0,w3],[w1,w152,w2,w4,w5,w0,w3],[w1,w113,w2,w6,w4,w5,w3],[w1,w113,w2,w6,w5,w3],[w1,w113,w2,w5,w0,w3,w23],[w1,w128,w2,w5,w0,w3,w118],[w1,0xb0b00000b0b00000,w2,w6,w5,w0,w3],[w1,0xb0b00000b0b00000,w2,w4,w5,w0,w3],[w1,0xb0b0a0a0b0b0a0a0,w2,w4,w5,w0,w3],[w1,w148,w2,w6,w5,w0,w3],[w1,w148,w2,w4,w7,w0,w3],[w1,0xc080c080c080c080,w2,w53,w4,w7,w0,w3],[w1,w58,w2,w6,w4,w7,w0,w3],[w1,w58,w2,w6,w30,w5,w0,w3],[w1,w58,w2,w6,w7,w0,w3],[w1,w58,w2,w6,w14,w0,w3],[w1,w58,w2,w4,w30,w5,w0,w3],[w1,w58,w2,w4,w14,w0,w3],[w1,w58,w6,w39,w5,w0,w3],[w1,w58,w6,w32,w5,w0,w3],[w1,w58,w4,w39,w5,w0,w3],[w1,w35,w2,w53,w4,w7,w0,w3],[w1,w35,w2,w6,w4,w7,w0,w3],[w1,w35,w2,w6,w30,w5,w0,w3],[w1,w35,w2,w6,w7,w0,w3],[w1,w35,w2,w6,w14,w0,w3],[w1,w35,w2,w4,w30,w5,w0,w3],[w1,w35,w2,w4,w59,w0,w3],[w1,w35,w2,w4,w79,w0,w3],[w1,w35,w2,w4,w7,w34,w0],[w1,w35,w2,w4,w14,w0,w3],[w1,w35,w66,w4,w5,w0,w3],[w1,w35,w43,w4,w5,w0,w3],[w1,w35,w6,w39,w5,w0,w3],[w1,w35,w4,w39,w5,w0,w3],[w1,w139,w2,w4,w7,w0,w3],[w1,0xc0d0c0d0c0d0c0d0,w2,w4,w7,w0,w3],[w1,w12,w94,w4,w5,w0,w3],[w1,w12,w33,w4,w5,w0,w3],[w1,w12,0xdcdc5050dcdc5050,w4,w5,w0,w3],[w1,w12,w66,w4,w5,w0,w3],[w1,w12,w158,w4,w5,w0,w3],[w1,w12,w64,w4,w5,w0,w3],[w1,w12,w123,w4,w5,w0,w3],[w1,w12,w43,w4,w5,w0,w3],[w1,w12,w4,w176,w5,w3],[w1,w12,w4,0xfcfcf0f0fcfcf0f0,w7,w0,w3],[w1,w12,w4,w32,w7,w0,w3],[w1,w12,w4,w5,w38,w3],[w1,w12,w4,w5,w0,w18],[w1,w12,w4,w5,w0,w157],[w1,w12,w4,w7,w0,w3,w110],[w1,w12,w4,w7,w0,w3,w22],[w1,w12,w4,w7,w0,w3,w23],[w1,w2,w171,w6,w5,w0,w3],[w1,w2,w154,w6,w5,w0,w3],[w1,w2,w71,w6,w5,w0,w3],[w1,w2,w71,w4,w7,w0,w3],[w1,w2,w90,w6,w5,w0,w3],[w1,w2,w90,w4,w7,w0,w3],[w1,w2,w74,w6,w4,w5,w0,w3],[w1,w2,w74,w6,w5,w0,w3],[w1,w2,w74,w4,w5,w0,w3],[w1,w2,0xcf8acf8acf8acf8a,w4,w7,w0,w3],[w1,w2,0xcfcecfcecfcecfce,w4,w7,w0,w3],[w1,w2,w52,w6,w5,w3],[w1,w2,w52,w4,w7,w0,w3],[w1,w2,w138,w4,w7,w0,w3],[w1,w2,w63,w28,w4,w5,w0,w3],[w1,w2,w63,w6,w5,w0,w3],[w1,w2,w63,w4,w5,w0,w3],[w1,w2,w94,w4,w5,w0,w3],[w1,w2,w192,w4,w5,w0,w3],[w1,w2,w33,w28,w4,w5,w0,w3],[w1,w2,w33,w6,w5,w0,w3],[w1,w2,w33,w4,w5,w34,w0],[w1,w2,w33,w4,w42,w0,w3],[w1,w2,w33,w4,w7,w0,w3],[w1,w2,w33,w32,w5,w0,w3],[w1,w2,w33,w5,w0,w3,w23],[w1,w2,0xd0d0f0f0d0d0f0f0,w4,w5,w0,w3],[w1,w2,0xd5d50000d5d50000,w4,w5,w0,w3],[w1,w2,0xd5d5c0c0d5d5c0c0,w4,w5,w0,w3],[w1,w2,0xd8d8d8d8d8d8d8d8,w4,w5,w0,w3],[w1,w2,0xdcdc0000dcdc0000,w4,w5,w0,w3],[w1,w2,0xdcdc5050dcdc5050,w4,w5,w0,w3],[w1,w2,0xdcdcccccdcdccccc,w6,w5,w0,w3],[w1,w2,0xdcdcccccdcdccccc,w4,w5,w0,w3],[w1,w2,w66,w6,w5,w0,w3],[w1,w2,w66,w4,w5,w34,w0],[w1,w2,w66,w4,w7,w0,w3],[w1,w2,w66,w5,w0,w3,w23],[w1,w2,0xdcdcfcfcdcdcfcfc,w4,w5,w0,w3],[w1,w2,w28,w4,w84,w5,w0,w3],[w1,w2,w28,w4,w32,w5,w0,w3],[w1,w2,w28,w4,w5,w0,w3,w80],[w1,w2,w28,w4,w5,w0,w3,w23],[w1,w2,w28,w4,w42,w0,w3],[w1,w2,w28,w4,w7,w0,w3],[w1,w2,w112,w4,w7,w0,w3],[w1,w2,w153,w4,w5,w0,w3],[w1,w2,0xdddddddddcdcdcdc,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 3108 [0xf3e40e06e7b4e477,0x4000e400e6b4342d,0xdf2e2446b6b4402e,0xf2df1c1e210e2c03,0xe23e12e40c0c21c8,0x2e0b1e04e0b2e410,0xb40b1e4000e40400,0xb0b6e62c00b04e0,0xe7b003e18e60e0b0,0x1010e03e12e48842,0x40e00e1b5e4772e4,0x4402e400442ecc2e,0x1e7b0e03e140ecc,0x5e01e100e102e14e,0xe0113e07b7b04e2,0x2e14e01e7b0e03e1,0x62e06e25e01e10e0,0xf62e020e61e0221e,0xdf3e404e43e0b60d,0x6e402e48e70e4442,0x12e02e17e05e16e0,0x12e407709e14e00e,0x7b04e22e411e0b0e,0x7ae01e10e010e07b,0xea0aa2e67e0822a7,0xe70701100770ae60,0x7703e318452df0,0xf7a773e34e80e1ba,0x118352df2ea7552d,0x4e80e1ba007705e3,0x2ea7752df7a773e3,0xb07e1330e9652df,0xf70b117e30e80e1b,0xb0225e30e0b7852d,0x4bd32df1e4b296e4,0x71ecbce1dfaecb1e,0x1e72e90e7752df2e,0xb7852df0b0b8b70b,0x40e1b7e40e708f8,0x3e41ea1e41552e40,0x12e40040e1b407e1,0xb407e12e40e1aa4e,0xe1aa4e12e40040e1,0xe90e1b6e40e12e40,0x3e41ea1e41552e40,0x41e10040e1b407e1,0xe7b21100513ea5e,0xe4110011e43e2002,0x17ea155440220775,0xa952df0e74d0971d,0xe200e14e28b8b0b2,0xe27b52df72077010,0xfa52df0b228c28c2,0x9279f2df79e24b0d,0x3227c52df722e329,0xf2df1c9e23e30e23,0xb112fb20c0c21ca,0xfb233221cfcf1c0b,0x280e204b2200e23e,0xe20e7c265ebc21e8,0xe73e27274e25ebc0,0xb00e7b52df3e70b4,0x1e28e60e20e673e0,0x21e63e28e62e20e6,0xe63e20e6221e604b,0x31002e155126be72,0xe0f0010010e1b103,0xdfe52dfa0e11ea2e,0x730031001a0e15a0,0xe520c262df0e420,0xa033a00a11afb2df,0xf05504ef40df0e1b,0xaa55aa6641ea362d,0xe2aa22f40df162df,0xdf223e10e2013df2,0x1e0ccf2df0c22b12,0x2df0c212732df332,0x562df0e2122e0c66,0x741144772110b0e2,0x1e12bcc962df22b0,0xe1ba047740e300a,0xaa62df1aa1e304e8,0x2df1e31e8b62df8a,0x287e4b1e63311876,0xecb1e4b532df1e4b,0x26609f1ecbee1dfa,0x1df262b62df962df,0xe40f6e63b3b2628,0x70110011040f18f,0xf550b0cd62df0e7,0xf01a2c2df0e587f3,0xa0e1ba0e1d1e30,0xf62df7aa77a5e30f,0x62dfc0f30faa5567,0xfb6f30f22c50dfc,0xdf1e705d76b330f3,0x1ba0e1d8e1b6fe62,0x7aa2e15e30f00a0e,0x1aa1122e167172df,0x2b01a3c2df0e150e,0xf0e90e1ba002b0e3,0x72df762b772b5e30,0x2df90f30faa55672,0xf30f3af30f0e907,0xb297e4b2323df223,0xb1e21e4b432df1e4,0xdf266172df3b2663,0xdf41f0eb60df6fe1,0xe90e7272df2e7b60,0xdfcaf0eb60df6e64,0x2b2b313df5e2bb60,0x55aa0228e2b1221,0xa2b4d2baa51f2baa,0xe07e414e2006e200,0x1fe093f9e01e6b0,0xb02e6b0e02e46e01,0x2b7e21e01e6b00e7,0xd1d2b221d1d1e23e,0x661e14422472df21,0xe1212efc2e50e244,0xe7b03e35e0117e41,0x1e31e44e31e10e01,0xe06e10e01b1b0de2,0x4e01b1b0de200e10,0x407e101fe85e0be3,0xe20e01e23e00e11e,0x1e63e0221e64e04,0xb1df0772ab24b1df,0xc1e72412dfabab2d,0x7f02dfc5f03b0bfb,0x80a518bc7612df0,0x2ebcab7e80c1df8a,0x8712df88512dfbc8,0xbc8f1ebc88771e7c,0xb1df7b4041ebc3b3,0xdfbc86f441c1df4a,0x360df360df2e4c12,0x48445e6b4812df44,0x722c1df01e450df4,0x1df7b404518bc370,0xfbca8f443c1df4bb,0x60df360df2e4d12d,0x450df2e85e6b0e43,0x12df0e488747331e,0x47117e4912df1e41,0x9c1e4312df0e4887,0xfbf41188740e17e4,0x1e20ebc4b1df0be4,0xabab20ebc5b1df07,0xb1df025bfbc0e722,0x7612dfe02df00106,0x7b1df8a080a519bc,0xf825ebcab20e08e8,0x2ebc2771e7c8712d,0x2b1df041ebc22d8f,0xb2e4e12dfbc55f40,0x12df444ebc0e41b1,0x46b6b0e9445e6b48,0x9bc3720018b1df04,0xbc4e24b227b0e251,0x5ebc7e22e46e3b5e,0xb5ebc0e20e7c26,0xc0b7e89b1df80b08,0xc2ebc1e3b6e7c1eb,0xfbc9403b1df047c7,0x86e6b4ebc2e4f12d,0x1e1215e240ea8f2e,0x14421e12217e23e4,0x12df0e41e87472e4,0xc5e27e4912df1e40,0x6e804b2200e29e39,0x20e7c265ebc1e200,0xe24b2200e25ebc0e,0x8b265ebc0e23ebc3,0xcbc411df23ebc0e2,0xdfe72df11446e1b,0xe12e40770e427e34,0x82df143e150e1440,0x40770e427e340df0,0xe10e050e1440e12e,0xe15e03e102e11e08,0x11e03e11e00e1001,0xe1001e15e03e102e,0x7b1e06e10e09e100,0xe04e12e02e14e01e,0xa112e02e18e06e10,0xfbcf182df6e13cf1,0xdf0e1b403e14e4bc,0xb12111e41e14ed40,0x4bcfbcf282df1e14,0x40e12e407703e14e,0xfe101fe00e11e01e,0xa3b3bde03e16e003,0x3b3e76e3b7788070,0x70a3b3b71e3b65e7,0xe73b3e76e3b77880,0xda12df8e171e3b65,0x52df0e5d482df5d5,0xe5d0efe1422df779,0xfb7e15518e5d7e13,0xfbde14efb582dffb,0xf17efb1e12efb6e1,0x682dffbfbce1382d,0x2efb6e1fbde14efb,0x2e1382df17efb1e1,0x3b9e7c4e61eeb0e6,0x4e61eeb0e687e63e,0xb3b687e63e3b9e7c,0xb66077172df73e63,0xf9e72e63e3b662e3,0x110aa37601e7482d,0x77047752e30e566,0xe35310e6b10554e3,0xf782df0a05191df0,0xe307703e33e4ba0d,0x82df0105abf13e45,0x3e30e40e14a0df8,0x219f1e23e45e3051,0x3b23b1e2bbf20c2e,0x2006c2006c2e3b22,0x6c0b2882df0b0b26,0x770e9a82df440aa1,0xe107703000e150f1,0xa2f0e131150f1100,0x4b1e2510e9b82df1,0xb1e2cbf293e2020e,0x3b2003e3b223b23,0xdf0b84f0b2266220,0x10010e726c0b2a82,0x20d092df51013003,0x280dfe82df4400ea,0x4fa03df50f50f1e7,0x11982df077030013,0x9f531c82df1e50f0,0x280dff82df10af5f,0xf50f9e250f50f22,0x2100107201e20b25,0xe3b1e50f1552211,0xe22eab32f32f020,0x3b61eab22e3babab,0x1e20eab4e23eab2e,0x226625eab1e21eab,0x5e13eab0b7e0df0b,0x2dfab8428f492df4,0x79f9e1390df8ab69,0xb792dfab4ae10ae1,0x200e3b5e1390df8a,0x20eab4e3b4eab880,0x222eab02e3bdcfab,0x3b3b94f0e3b63b3b,0xb0e3babab692dfab,0x21eab3e20eab4e2a,0x2f0b226626eab02e,0x30ab0b0b2abab0bd,0x7b13f1df4413df4,0xdf4a440343401aa2,0x40e1b9e400f992,0x6b1e415544c1df44,0x2dfa40141401446b,0x20040e1b9e400fb9,0x4e1446b6b4415512,0xe12e404200e219e2,0x422e4be250e1440,0x3df10e42441522e4,0x2031141e20042151,0x8e400fe92df424,0x544c1df3e4077442,0xdf141e144551e415,0x10771e44e100f0a2,0xdfbe25144111e41e,0x2a92df27200e2f72,0x2d92df0d0d1e8b20,0xe4b4e28bf92df8b2,0x3b3b239f2f0f1e20,0x20080e2082df1e20,0xdf8b8b26202b92df,0xdf0e8be92df8bc92,0x442211219e28b0a2,0x73e215e250e14411,0x51a2df511e21226b,0x522e40422e4be20e,0x13df8a4e30e42441,0x2077040046e32886,0x7e8713df82e25e32,0x1e1de05e34e801e2,0x144e00e1001e15e0,0xb04e6b469f3e49e0,0x6b001551220e01b1,0x100e16e02e15e06b,0x5e00e1001e15e03e,0x514e03e6b2e41e04,0x229e06b6b1e415,0xe420015214e04e6b,0x3e6b2e41e044e00,0xe19e0551e415514e,0x111e01e11e01e102,0x22004b4e21e0100,0xe61e26600221e60e,0x21e12b12215e200f,0x3a2df512e5226b2b,0xe04e6b00227e00e5,0x13df10e420015214,0x308a2df0144a2218,0x1101421913df11bf,0xb2e350b0b1acf14,0xf5116b21b13df10b,0xb1ea9a2dfa557a2d,0x1dfa2be7b4ebb2e7,0xea700a2aa92df6f,0xaa1e7b0ea8ba2b,0xe0a0a1ebb2ea00aa,0x2df7f1df02ee64b2,0xe27e6221e0a22b9,0xe2ae62e21ebb6e20,0xc13df29f21e1de61,0x7202e20e102e29f,0xda2df1e12007a2df,0xe13e0d13df5e0511,0x1e01e15e03]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w1,w2,w189,w4,w5,w0,w3],[w1,w2,0xdfdfccccdfdfcccc,w4,w5,w0,w3],[w1,w2,0xe0e00000e0e00000,w6,w5,w0,w3],[w1,w2,0xe0e00000e0e00000,w4,w5,w0,w3],[w1,w2,w158,w4,w5,w0,w3],[w1,w2,0xe0e0c0c0e0e0c0c0,w4,w5,w0,w3],[w1,w2,w64,w149,w4,w5,w0],[w1,w2,w64,w6,w5,w0,w3],[w1,w2,w64,w4,w5,w34,w0],[w1,w2,w64,w4,w7,w0,w3],[w1,w2,w64,w32,w5,w0,w3],[w1,w2,w180,w4,w5,w0,w3],[w1,w2,0xe0e0f0f0e0e0f0f0,w4,w5,w0,w3],[w1,w2,0xe4e4e4e4e4e4e4e4,w4,w5,w0,w3],[w1,w2,w193,w4,w5,w0,w3],[w1,w2,w123,w4,w5,w0,w3],[w1,w2,w185,w6,w5,w0,w3],[w1,w2,w185,w4,w5,w0,w3],[w1,w2,w43,w6,w5,w0,w3],[w1,w2,w43,w4,w5,w34,w0],[w1,w2,w43,w4,w59,w0,w3],[w1,w2,w43,w4,w7,w0,w3],[w1,w2,0xececeeeeececeeee,w4,w5,w0,w3],[w1,w2,w191,w4,w5,w0,w3],[w1,w2,w26,w6,w4,w5,w3],[w1,w2,w26,w6,w5,w3],[w1,w2,w26,w4,w32,w5,w0,w3],[w1,w2,w26,w4,w5,w0,w3,w23],[w1,w2,w115,w4,w5,w0,w3],[w1,w2,w82,w4,w5,w0,w3],[w1,w2,w10,w6,w39,w5,w0,w3],[w1,w2,w10,w6,w32,w5,w0,w3],[w1,w2,w10,w6,w5,w0,w3,w36],[w1,w2,w10,w6,w5,w0,w3,w23],[w1,w2,w10,w4,w41,w5,w0,w3],[w1,w2,w10,w4,w5,w38,w0,w3],[w1,w2,w10,w4,w5,w0,w18],[w1,w2,w53,w4,w7,w0,w3,w22],[w1,w2,w182,w6,w5,w0,w3],[w1,w2,w182,w4,w5,w0,w3],[w1,w2,0xf0f0000050500000,w6,w5,w0,w3],[w1,w2,0xf0f00000a0a00000,w6,w5,w0,w3],[w1,w2,0xf0f00000a0a00000,w4,w5,w0,w3],[w1,w2,w6,0xf0f00000fafaaaaa,w5,w0,w3],[w1,w2,w6,0xf0f00000fcfccccc,w5,w0,w3],[w1,w2,w6,w109,w5,w0,w3],[w1,w2,w6,w170,w5,w0,w3],[w1,w2,w6,w143,w5,w0,w3],[w1,w2,w6,w4,w5,w0,w116],[w1,w2,w6,w4,w5,w0,w31],[w1,w2,w6,w4,w5,w0,w18],[w1,w2,w6,w4,w7,w0,w3,w22],[w1,w2,w6,w78,w5,w0,w3],[w1,w2,w6,0xf4f44444f4f44444,w5,w0,w3],[w1,w2,w6,0xf8f88888f8f88888,w5,w0,w3],[w1,w2,w6,w30,w5,w0,w3,w22],[w1,w2,w6,w39,w7,w0,w3],[w1,w2,w6,w39,w14,w0,w3],[w1,w2,w6,w32,w7,w0,w3],[w1,w2,w6,w32,w14,w0,w3],[w1,w2,w6,w5,w45,w3],[w1,w2,w6,w5,w50,w3],[w1,w2,w6,w5,w0,w3,w146],[w1,w2,w6,w5,w0,w3,w184],[w1,w2,w6,w5,w0,w3,w80],[w1,w2,w6,w5,w0,w3,w31],[w1,w2,w6,w5,w0,w3,w18],[w1,w2,w6,w5,w0,w3,0xffffffff50500000],[w1,w2,w6,w5,w0,w3,w174],[w1,w2,w6,w5,w0,w3,0xffffffffa0a00000],[w1,w2,w6,w5,w0,w3,w114],[w1,w2,w6,w5,w0,w3,0xfffffffffcfccccc],[w1,w2,w6,w5,w0,w65],[w1,w2,w6,w5,w0,w116],[w1,w2,w6,w5,w0,w31],[w1,w2,w6,w5,w0,w18],[w1,w2,w6,w7,w0,w3,w22],[w1,w2,w6,w7,w0,w3,w36],[w1,w2,w6,w7,w0,w3,w23],[w1,w2,w6,w14,w0,w3,w22],[w1,w2,w6,w14,w0,w3,w36],[w1,w2,w6,w14,w0,w3,w23],[w1,w2,0xf0f00000fcfccccc,w4,w5,w0,w3],[w1,w2,w109,w4,w7,w0,w3],[w1,w2,w143,w4,w7,w0,w3],[w1,w2,0xf0f0f0f0c0c0c0c0,w4,w7,w0,w3],[w1,w2,w4,w78,w5,w0,w3],[w1,w2,w4,w84,w42,w0,w3],[w1,w2,w4,0xf3a2f3a2f3a2f3a2,w7,w0,w3],[w1,w2,w4,0xf3f30000f3f30000,w7,w0,w3],[w1,w2,w4,0xf4f44444f4f44444,w5,w0,w3],[w1,w2,w4,w175,w7,w0,w3],[w1,w2,w4,0xf8f88888f8f88888,w5,w0,w3],[w1,w2,w4,w190,w7,w0,w3],[w1,w2,w4,0xfcecfcecfcecfcec,w7,w0,w3],[w1,w2,w4,w41,w5,w34],[w1,w2,w4,w41,w7,w0,w3],[w1,w2,w4,w41,w161,w0,w3],[w1,w2,w4,w39,w7,w0,w3],[w1,w2,w4,w39,w14,w0,w3],[w1,w2,w4,w32,w42,w0,w3],[w1,w2,w4,w32,w79,w0,w3],[w1,w2,w4,w32,w7,w34,w0],[w1,w2,w4,0xfdfdccccfdfdcccc,w5,w0,w3],[w1,w2,w4,w5,0xffff000005050000,w0],[w1,w2,w4,w5,w124,w0],[w1,w2,w4,w5,0xffff000011110000,w0],[w1,w2,w4,w5,0xffff000022220000,w0,w3],[w1,w2,w4,w5,w102,w0],[w1,w2,w4,w5,w102,w0,w3],[w1,w2,w4,w5,w102,w0,w18],[w1,w2,w4,w5,w77,w0,w23],[w1,w2,w4,w5,w177,w0,w3],[w1,w2,w4,w5,0xffff0000a0a00000,w0,w3],[w1,w2,w4,w5,w186,w0,w3],[w1,w2,w4,w5,w0,0xffff0c0c0c0c0c0c],[w1,w2,w4,w5,w0,0xffff303030303030],[w1,w2,w4,w5,w0,0xffffccccddddcccc,w3],[w1,w2,w4,w5,w0,0xffffccccfcfccccc,w3],[w1,w2,w4,w5,w0,0xffffffff10101010],[w1,w2,w4,w5,w0,w156],[w1,w2,w4,w5,w0,w188],[w1,w2,w4,w5,w0,w31],[w1,w2,w4,w5,w0,w157],[w1,w2,w4,w42,w0,w3,w80],[w1,w2,w4,w42,w0,w3,w22],[w1,w2,w4,w42,w0,w3,w23],[w1,w2,w4,w59,w0,w3,w114],[w1,w2,w4,w59,w0,w3,w22],[w1,w2,w4,w79,w0,w3,w22],[w1,w2,w4,w79,w0,w3,w23],[w1,w2,w4,0xffaaffaa0f0a0f0a,w7,w0,w3],[w1,w2,w4,0xffaaffaa33223322,w7,w0,w3],[w1,w2,w4,0xffaaffaacc88cc88,w7,w0,w3],[w1,w2,w4,w179,w7,w0,w3],[w1,w2,w4,w7,w45,w0,w3],[w1,w2,w4,w7,w77,w0,w3],[w1,w2,w4,w7,w50,w0,w3],[w1,w2,w4,w7,w38,w0,w3],[w1,w2,w4,w7,w0,w3,w146],[w1,w2,w4,w7,w0,w3,w65],[w1,w2,w4,w7,w0,w3,0xffffffff0f0a0f0a],[w1,w2,w4,w7,w0,w3,w118],[w1,w2,w4,w7,w0,w3,w80],[w1,w2,w4,w7,w0,w3,w18],[w1,w2,w4,w7,w0,w3,0xffffffff33223322],[w1,w2,w4,w7,w0,w3,w101],[w1,w2,w4,w7,w0,w3,0xffffffff88888888],[w1,w2,w4,w7,w0,w3,w114],[w1,w2,w4,w7,w0,w3,0xffffffffc0c0c0c0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 3182 [0x1df5e40401ea0101,0x114220770402e48f,0x21e4ea2df4415545,0x112e40720204e45e,0x400442e01e415522,0x440e01b1b09e4004,0xe401e7b1554681df,0xb1b09e41e0442e01,0x7e13e01551220e01,0x4e01e7b1e04e10e0,0x15219e0be22e02e1,0x2b06e100e13dfbe0,0x400448e00e11e07e,0x1551681df029e08e,0x4e04e17e01101e7b,0xe2001e20015e01e1,0xe206fe63e2660e04,0xbe22e40e1440e215,0xe0fa2df0102e1ee0,0xbe01e2b219e0be21,0x1e01e15e03e102e1,0xdf0b2df4420400ea,0xe6b9f1df5e43ed40,0xe41551220040e1b5,0xebcf1b2df5e1aa11,0xdf0e1b403e12e44,0x700ea1e41e14ed4,0xb3e4d40df2b2df44,0x23e41552e40774e6,0x522e40423e42449e,0xb2df441100ea1e41,0x774e6b3e4d40df3,0x2e17e0b3e41552e4,0xe2513e41e10773e4,0x22e40423e424424b,0xe2020e4b1e21e424,0x220e0b2e22df20d3,0xb22282df2c72df,0x62020b2df20090e2,0x96f0b23b2df0b0b2,0x2e404202e12219e2,0x23e42449e21e40e1,0xbf4e01e41522e404,0xf3221e0f13df4e09,0xfd03dfbd1df37b2d,0x7b4e0112e010e043,0x397f9b2df32e01e,0xbe0023df2e0e8fde,0xe03dc1df36b2df3,0x11e0367f3e03df33,0xaf8b2df300e7bce0,0x4231123df10e0336,0xdf7b2df519701041,0x666b2f1f21610ab2,0xf9b2df0554b2df51,0xb223df2b4e20bb2d,0x2e102f11e24e12b2,0x2004b2df2b2b2022,0x1e11c2df2b2e5002,0x11e0d323df0d4e25,0x7201e174f11e20e,0xf0e510022005b2df,0x423df44510e53c2d,0x6b336b2df0704743,0xdf0104741523df44,0xf6b792f61d5337b2,0xf0550c2df5338b2d,0xb2df22b1f62be60d,0x20cc0551c2df5339,0xf0704142332723df,0x206107b10533ab2d,0x71d4b2df1d112f1,0xd4e25110533bb2df,0x11e2330d0d823df0,0xdcb2df1e0d2e122,0xc2df2e1eb2df1223,0xf0a047223b610b15,0xb402e35e6b389c2d,0xe3fb341e10040e1,0xb403e3be0b2e32e4,0x2e133114e50040e1,0xe1b7e466a403013,0x4551e410010e5004,0x50e01b1b07e47e04,0xe49e0551e415510e,0x55003e50e01b1b07,0xb6b771660100ea00,0x60e1b3e6b54e6b76,0x704771007012e700,0x3e34e7032e78e870,0xe35e518ac2df0104,0xb3e13e8100e12e47,0x6e46603112231e1f,0x2e53e40450554e40,0x551e41e06e47e044,0x41144774004e55e0,0x180e7503df77be87,0xce2df2335e16e73e,0xbe4fbcc2df455442,0xe50c0c41c603df1c,0xde2df2444e54efb3,0x6e1fbdc2df411442,0xc0c41c703df1c2e4,0xf66444e14efb3e10,0x4f627223b8b6871d,0x100ea3b3b7fd77c5,0x101fc1df7550df70,0xdf1b1b0e75af6e70,0x71daf5753174e550,0xe35e033be45e0307,0x32e78e870700ea5,0x7f6d3e34e81b1b77,0xf00d2df050151664,0x788070ac91df423d,0x5e727f7e7ab0e787,0xf707042e7a21df76,0xb4e7447e74e4022d,0xad91df523df441e6,0x7e7ab0e787799070,0x42e7c21df765e78b,0x47e74e4122df7070,0xdf41e1441e6b4e74,0xed2dfecec483ffc2,0x401fe170f5e10eec,0x11ecec9b6e2df9b,0x3df01fe14d2df2e1,0xbb7f0d2df6b0e111,0x1e3f89bfd2df9b86,0xf89b7e2df9b80cfe,0x2bce17af4e1911e3,0x180df1050151662b,0x5003011510e6b3e1,0x66fcfc1105015115,0xb3e5180df50500ea,0xe0f75502e6b550e6,0x6b9e353667d7d54e,0x4e375501e6b3510e,0x50a3553fb0e2df5,0xdefb5e6b10e6b7e3,0x10a1551fb1e2df55,0xb3e355110e6b7e30,0xe6b3e57e011cef,0xe6b3e504fe03e6b,0xea661d1d9e03e6b0,0x6b2e530f30f50500,0x4e30f75503e6b50e,0xdf51100ea662b2b5,0x3e6b10e6b3e5950,0xa8d7553e950df755,0x551e109ee72e3050,0xe92e2df9947741e3,0x9778e2df770afe30,0x7746e33d2dfce31e,0x6fe34e83e2df884,0xe30e188779e2df77,0xcf4c2df3e33d2dfb,0xfbfb465f1d2df435,0x55462df4efb4e2df,0x1e56efb1e45832df,0x550efb1cae2df1c4,0xdf5c2df1befb1e6b,0xfb438f2d2df41f81,0x562df4efb5e2dffb,0x16efb1e41932df11,0xefb1cbe2df1c41e,0xc7c0e6befb1e6b11,0x22671df61e7c9e67,0xf3b6e67ed77c8af6,0x6f91df682e60fd2d,0xdf766077f62df74e,0x2df77861f6770d1,0xf676de761e76677a,0x66077272df74e68c,0xc02df77821f0e622,0xdf76de761e76677,0xb0450df66660df66,0x8fa8f82e6b3e9b06,0x6e9b1e6b24f1e6ba,0xe9b06b6b7e2df6b,0x70c62df666b776b4,0xe6b1e74e6b72e6b0,0x76b449e70e6be1f0,0xe6b070072df666b7,0x1df1e6b1e74e6b72,0x89e0b449e70e6b50,0x32df0b84e0b7e3ee,0xb81e0b3b5e0b0,0xe220f1e3b000b3b,0x8b0b8b3e3bac2df,0xe61e0b0e61e05e0b,0x3b28e7c0c4e206f,0xdf70100eabe7c20,0x1e70101dd1df755,0x1b1b0e79af1e7101,0x7155751174e550df,0x9b2b6e73b6e7be27,0x9eeb73b3b15f3b22,0xe78b76ce74ecb1e7,0x74e8070204b72882,0x95e700e71ecb03e8,0x22e768f8b77664e7,0xa002e15e0118e0de,0x804b4b2e02ea001e,0xe6221e09028e0272,0x100fe870200ea115,0xf32e14e81b1b7701,0x79902023a1df623d,0x68b76de70e20201e,0x600fe7222e74e277,0x70b47745e170e0b2,0xfee1290df87ee2df,0x779e10e8c6e11d1d,0xf7e1290df77fe2df,0x29902024a1df723d,0x20700e7877b52df7,0x7077af1df720e720,0x6f77000e7e4f995e,0x2df0b0e768b76771,0xdf322df7477477ee,0x40e72e41b3e47a52,0x4997e71b44bf1df4,0xfe2df6b41e6b1e94,0x1e73e20e74e26b6b,0xb265e70b0e71e20,0x4e4222df7070470e,0xe6b4e7446e71b2e7,0xb5e70b4e79e2441,0x265e70b4e79e272e,0x4e3b0e74e0b70e0b,0xdf71e0b63e70b1e7,0x15e270b0b00e7ee2,0x4fe052e1be700e2,0xe101be02e12e0ee1,0xafe30e8df2df885,0x4fe0de33d2df37e1,0xb7e00e2b30e02e50,0x51e3be0b55ce01e2,0xe51e32e0c055331e,0xc0b4111e0b151e30,0x2e0bfbfb1cef2df1,0xb1e380df2e1fb33,0x46efb382dffb110e,0xe1ce0b11cefb331,0xe50e16e0c00e19e3,0xe0b0e1ce0b154e32,0x37e0c1e1fbfb0e13,0xdf411213df31e10e,0xe3113e31e0b0cff2,0x311fb130e15e4111,0x3e4cf1df44e57ea3,0x227440445d2df450,0x5be0b550e41e5004,0x50df950df1011e0b,0x1e500b0b2e0c0559,0xea2e307ea0e50b0b,0xdf32e533df1df330,0xe51e34e0c0e36d2,0xe8003df885e151e3,0xe105fe32e106fe34,0x3efb1c103df1c0b5,0xb1e12efb6e1fbee1,0xe2330e20e35e2bef,0x14e20e57e32b2203,0xe10e722017e32e21,0xae504fe00e52e33,0x506fe0de2b2e06e5,0xb00de2b2e06e50ae,0x6e5ff1dfae504fe4,0xf2df6e0c5e58d2df,0xc303df0c6e21e0c0,0x6e5fbee5fb3320e0,0xc5e12efbae0c2efb,0x1efb0e0c403df0c0,0xae0c2efb6e1fbee1,0xdf4e0b6c7e0b2efb,0xb8b4ecc4e8bbd2,0xe9b2e28e7c7e208b,0x2e3b1e74e2778e28,0xe0b6b7e0b3b3b7e7,0xb6b4ecc4e8b6b4,0xe9b1e21e9b7e206b,0x61e29e628e9b2e20,0xe20e68e28e62e20e,0xe63b3b626be72e63,0xb0e60e3b5e62e3b6,0xb0b3e69eebee68b8,0xb662141df20b1e60,0xe7c9e60e3b00fe60,0xbe63b3b0e63b3b25,0x728666e90e65a1df,0x6e68e77e631f0e62,0xe3b64e3b8e63b3b,0x3b0e6ed2df63b5e6,0xe3b1e68b8b1e601e,0xb660e0b0e645f662,0x1e0b661ecbde64b0,0xe7c4e6ff2df66282,0x3b3b0e6a3f5e7c01,0xf64e3b66f8f62ee6,0x226603b3b0e6fd2d,0x6a1df642f4e7c1e6,0x8ed1df74e64b72e6,0x1f0e6482df63b272,0x76008e7699628e69,0x228e61e0b625f3e6,0x1eeb2ee622661e0b,0x5e3bbe7c5e8b0e7c,0xb67e7c08b03b78b7,0x20e62e3b228e61e8,0xe3b6e61e8b62ee62,0x66e3b1e62e3b2260,0xe4b5e60e0b0e62be,0x61e8b223e6220e62,0x132df0b0c0e0b2ae,0xb3b00b0204b3e0b,0xb8b8b7e3b1e2df6e,0xb0b8b8b0b03b00b0,0xe60e0b0e62203b00,0x26606e0b5e64b0b3,0x23e80e62ae61e8b2,0x6606e0b5e64b0b0e,0xe0b662ae61e8b22,0x629e63e3b5e7c9e6,0xb1e62e4b5e61e0b,0x81e2ae62e8b0e62e,0x2e28e7c1e207c7c2,0x5e7c0203b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w1,w2,w4,w7,w0,w3,0xffffffffcc88cc88],[w1,w2,w4,w7,w0,w3,w110],[w1,w2,w4,w7,w0,w3,0xfffffffff0a0f0a0],[w1,w2,w4,w7,w0,w3,w36],[w1,w2,w4,w7,w0,w65],[w1,w2,w4,w7,w0,w18],[w1,w2,w4,w14,w0,w3,w22],[w1,w2,w4,w14,w0,w3,w36],[w1,w2,w30,w5,w0,w3,w36],[w1,w2,w39,w5,w0,w3,w36],[w1,w2,w39,w5,w0,w3,w23],[w1,w2,w14,w0,w3,w36],[w1,w2,w14,w0,w3,w23],[w1,0xccccccccdcdcdcdc,w4,w5,w0,w3],[w1,w43,w4,w5,w0,w3,w22],[w1,w26,w4,w5,w0,w3,w22],[w1,w46,w4,w5,w0,w3,w110],[w1,w129,w4,w5,w0,w3,w22],[w1,w10,w6,w4,w5,w0,w3,w22],[w1,w10,w6,w5,w0,w3,w22],[w1,w10,w4,w5,w77,w0,w3],[w1,w10,w4,w5,w50,w0,w3],[w1,w10,w4,w5,w0,w3,w101],[w1,w10,w4,w5,w0,w3,w110],[0xaaaaaaaaeeeeeeee,w2,w4,w7,w0,w3],[0xaeaeaeaeaeaeaeae,w2,w4,w7,w0,w3],[w130,w10,w4,w7,w0,w3],[w12,w158,w46,w4,w5,w0,w3],[w12,0xeeeeaaaa00000000,w46,w4,w5,w0],[w12,w46,w4,w7,w0,w3],[w12,w46,w4,0xffeeffaaffeeffaa,w0,w3],[w12,w10,w4,w7,w0,w3],[w2,w28,w4,w7,w0,w3],[w2,w112,w4,w7,w0,w3],[w2,w158,w46,w4,w5,w0,w3],[w2,w64,w10,w4,w7,w0,w3],[w2,0xeaeaaaaaeaeaaaaa,w6,w4,w5,w0,w3],[w2,0xeaeaaaaaeaeaaaaa,w6,w5,w0,w3],[w2,w169,w4,w7,w0,w3],[w2,w26,w4,w7,w0,w3],[w2,0xeeeeaaaa00000000,w46,w4,w5,w0],[w2,w46,w4,w7,w0,w3],[w2,w46,w4,0xffeeffaaffeeffaa,w0,w3],[w2,w129,w4,w7,w0,w3],[w2,w149,w10,w4,w7,w0],[w2,w10,w53,w4,w7,w0,w3],[w2,w10,w6,w4,w7,w0,w3],[w2,w10,w6,w7,w0,w3],[w2,w10,w4,w32,w7,w0,w3],[w2,w10,w4,w7,w34,w0],[w2,w10,w4,w7,w0,w3,w22],[w2,w10,w4,w7,w0,w3,w23],[w46,w4,w5,w0,w3,w110],[w46,w4,w5,w0,w3,w22],[w10,w4,w7,w0,w3,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 618) (nx := stop_x_6) (decHints stop_P 985 [0xe61e3b7e61eeb0e6,0x1eeb0e689e63e3b5,0xe63e3b5e61e3b7e6,0xc5e6971e61e8b687,0x61e8b67603fe73e6,0x666c6c71e604b71e,0x227de61e72e63e6c,0xc52df20e91e21ecb,0xecb0e8b2ebfdbf77,0x2df2e71ecb302dfc,0x8b73b1e72e90e72e,0x2768f8b7df2df3b7,0xc2e27a1df2823df2,0x922df1c1cfcf20e0,0xf0e0b662df2332df,0xf3b23b23b1e2a32d,0xe0b502df23b2582d,0xfdc2df21c28c2df1,0xe3b381df21c25e2d,0xf0b0b3b3b0b1e1c1,0xecc0b94f3b3bef2d,0x6b42e9b2e6b1e9b7,0x776b4ae9b1e6b44f,0x2e6b070d62df666b,0xbb2f1e6b5e74e6b7,0xa1df1d403fe9b0e6,0xf774e1df1e74e1d8,0x31e712e767672f95,0x3da0df76b77fc3e7,0x57e35512e73e50e7,0x31e211e7214e33e2,0xdf7cfe60df6b15e,0x2df5e9b69b760ee6,0xb9fbe9be60df77e6,0xce1f0cfe9b1e6b9b,0xe99ba1f7e9b08fec,0xae504fe0908fe9b5,0x3e200de2b2e06e50,0x153e16b2214e0b6b,0xd1ae6d62b62e30e5,0x3df3d03df1a110e6,0x2e32b2b3f7f0e3e0,0x58e31eeb60e6d3e1,0xe3550e1551e3661e,0xe32260d2112e3110,0x320e32211e21e320,0x2bcc1d03df622b3e,0x62f6d0e1f4f3552b,0xdf1e6d12e6d66d6d,0xdf310e6d10e6de03,0x1e323f3116d0e660,0xe0b686111e3113df,0xe3f03df33e0b0e33,0xf8e3213df330b0b2,0x34b12e6d66d61135,0x3df316d6d12e6d2e,0x611b3f6e3110e311,0x22333e0b318e7d68,0x5516e6d6eb6113e3,0x1e02e3110e3550e1,0x11fe6aecb05fe04b,0xe6aecb03fe04b1e0,0x2bfe63ecb0cb00ff,0x7b0e01e102e102e1,0x305e18e04e14e01e,0xcb0cb0cfe0ee10ce,0x29fe6cb09e1df08e,0xb09e1df03ecb0cb0,0xf08ecb0cb026fe6c,0x2ebb27fe6cb0ae1d,0x8fd1df8913df80e0,0x4cfbb602df4ebb00,0xba85fa413df0e7c6,0xebba66fa64b4b4eb,0xcebb66aafb13df67,0xb0b267ebb1e20e0,0xebb0b0b269ebb1e2,0xb2e61e02e11df267,0xe01e100e102e12eb,0xe28e04e14e01e7b0,0xe022be61e2661e05,0xde06e15e6e13df62,0x5e14e03e10e01e7b,0xe7b04fe004fe30,0xe67ecb2e0ee30e10,0x8123df804b3e02bf,0x2cf01cf8e080e1df,0x23df6f13df0efe6,0xfe2bde308e107fe6,0xe66ecb04b11fe000,0xfe66ecb0cb3e02ff,0xf39fe61e24b4b02c,0xe13df0efe61e2040,0xfe628280bb0cfe6,0x8280bb1e028e6220,0xfe689f8523df82,0xdf6971df8e6f13df,0x5e6b5f028e622b71,0x2d1df8423df80bb0,0xdfde6023df0cfe68,0xb1e203fe6b5f6a71,0x96e0b3b23b0e2cbc,0x22523df2e2123df9,0x723df200b623df0b,0x2e3b0bb06c3e0b02,0x6cb627e63e22efe6,0x623e62e28e62e2de,0x2223df24e63e222f,0xb1e128e61e24e61e,0xe10e55e30eeb6ebe,0xb09fe33e16e34e50,0x9fe33e17e30cfe2,0xafe61e2663f16fe6,0xcb0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1105 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xf0f0000,w15,w1,w2,w4,w5,w0],[0x22222222,w1,w2,w4,w5,w0,w3],[w106,w1,w2,w4,w5,w0,w3],[w91,w15,w1,w2,w4,w5,w0],[w91,w8,w1,w4,w5,w0,w3],[w91,w1,w2,w4,w5,w0,w3],[0x50505050,w1,w2,w4,w5,w0,w3],[0x55550000,w15,w1,w2,w4,w5,w0],[0x55550000,w1,w2,w4,w5,w0,w3],[0xa0a0a0a0,w1,w2,w4,w5,w0,w3],[0xaaaa0000,w15,w1,w2,w4,w5,w0],[0xaaaa0000,w1,w2,w4,w5,w0,w3],[w44,w16,w1,w2,w4,w5,w0],[w44,w11,w1,w2,w4,w5,w0],[w44,w15,w1,w2,w4,w5,w0],[w44,w19,w1,w2,w5,w0,w3],[w44,w8,w1,w2,w4,w5,w0,w3],[w44,w8,w1,w4,w5,w0,w3],[w44,w1,w12,w4,w5,w0,w3],[w44,w1,w2,w6,w4,w5,w0,w3],[w44,w1,w2,w6,w5,w0,w3],[w44,w1,w2,w4,w5,w0,w76],[w44,w1,w2,w4,0xff00ff00ffaaffaa,w0,w3],[w44,w1,w2,w4,w7,w0,w3],[0xcccc0000,w15,w1,w2,w4,w5,w0],[w16,w15,w1,w2,w4,w5,w0],[w16,w19,w1,w2,w5,w0,w3],[w16,w8,w1,w4,w5,w0,w3],[w16,w29,w1,w2,w4,w5,w0,w3],[w16,w17,w1,w2,w4,w5,w0,w3],[w16,w21,w1,w2,w4,w5,w0,w3],[w16,w40,w1,w2,w4,w5,w0,w3],[w16,w1,w2,w6,w4,w5,w0,w3],[w16,w1,w2,w6,w5,w0,w3],[w16,w1,w2,w4,w5,w0,w23],[w16,w1,w2,w4,w7,w0,w3],[w16,w1,w10,w4,w5,w0,w3],[w62,w1,w2,w10,w4,w5,w0],[w62,w1,w2,w4,w5,w0],[w62,w1,w2,w4,w5,w0,w3],[w25,w15,w1,w2,w4,w5,w0],[w25,w1,w2,w6,w4,w5,w0,w3],[w25,w1,w2,w6,w5,w0,w3],[w25,w1,w2,w4,w5,w0,w3],[w11,w15,w1,w2,w4,w5,w0],[w11,w19,w1,w2,w5,w0,w3],[w11,w9,w1,w2,w4,w5,w0,w3],[w11,w13,w1,w2,w5,w0,w3],[w11,w8,w1,w2,w4,w5,w0,w3],[w11,w8,w1,w4,w5,w0,w3],[w11,w29,w1,w2,w4,w5,w0,w3],[w11,w29,w1,w2,w5,w0,w3],[w11,w17,w1,w2,w4,w5,w0,w3],[w11,w21,w1,w2,w4,w5,w0,w3],[w11,w40,w1,w2,w4,w5,w0,w3],[w11,w1,w12,w4,w5,w0,w3],[w11,w1,w2,w10,w4,w5,w0,w3],[w11,w1,w2,w6,w4,w5,w0,w3],[w11,w1,w2,w6,w5,w0,w3],[w11,w1,w2,w4,w5,w0,w22],[w11,w1,w2,w4,w7,w0,w3],[w11,w1,w2,w70,w5,w0,w3],[w11,w1,w2,w32,w5,w0,w3],[w88,w1,w2,w4,w5,w0],[w88,w1,w2,w4,w5,w0,w3],[w111,w1,w2,w4,w5,w0,w3],[0xffaaffaa,w1,w2,w4,w7,w0,w3],[w15,w47,w1,w2,w4,w5,w0],[w15,w57,w1,w2,w4,w5,w0],[w15,w9,w1,w2,w4,w5,w0],[w15,w9,w1,w2,w4,w5,w0,w3],[w15,w13,w1,w2,w4,w5,w0],[w15,w85,w1,w2,w4,w5,w0],[w15,w29,w1,w2,w4,w5,w0],[w15,w29,w1,w2,w4,w5,w0,w3],[w15,w49,w1,w2,w4,w5,w0],[w15,w21,w1,w2,w4,w5,w0],[w15,w21,w1,w2,w4,w5,w0,w3],[w15,w1,w35,w2,w4,w5,w0],[w15,w1,w2,w10,w4,w5,w0],[w15,w1,w2,w10,w4,w5,w0,w3],[w15,w1,w2,w4,w70,w5,w0],[w15,w1,w2,w4,w32,w5,w0],[w15,w1,w2,w4,w5,w0,w76],[w15,w1,w2,w4,w5,w0,w22],[w15,w1,w2,w4,w5,w0,w23],[w15,w1,w2,w4,w7,w0],[w15,w1,w2,w4,w7,w0,w3],[w140,w8,w1,w2,w4,w5,w0,w3],[w140,w8,w1,w4,w5,w0,w3],[w47,w8,w1,w2,w4,w5,w0,w3],[w47,w8,w1,w4,w5,w0,w3],[w47,w29,w1,w2,w5,w0,w3],[w47,w17,w1,w2,w4,w5,w0,w3],[w47,w1,w12,w4,w5,w0,w3],[w47,w1,w2,w10,w4,w5,w0,w3],[w47,w1,w2,w6,w5,w0,w3],[w47,w1,w2,w4,w5,w34,w0],[w47,w1,w2,w4,w7,w0,w3],[w27,w1,w2,w6,w4,w5,w0,w3],[w27,w1,w2,w6,w5,w0,w3],[w27,w1,w2,w4,w5,w0,w3],[w57,w8,w1,w4,w5,w0,w3],[w57,w17,w1,w2,w4,w5,w0,w3],[w57,w40,w1,w2,w4,w5,w0,w3],[w57,w1,w2,w6,w5,w0,w3],[w57,w1,w2,w4,w5,w34,w0],[w57,w1,w2,w4,w7,w0,w3],[w92,w1,w2,w6,w4,w5,w0,w3],[w92,w1,w2,w6,w5,w0,w3],[0xe0e0e0e0e0e0e0e,w1,w2,w10,w4,w5,w0,w3],[w173,w1,w2,w4,w7,w0,w3],[w19,w9,w1,w2,w4,w5,w0,w3],[w19,w9,w1,w2,w5,w0,w3],[w19,w13,w1,w2,w5,w0,w3],[w19,w85,w1,w2,w5,w0,w3],[w19,w29,w1,w2,w5,w0,w3],[w19,w49,w1,w2,w5,w0,w3],[w19,w21,w1,w2,w5,w0,w3],[w19,w108,w1,w2,w5,w0,w3],[w19,w1,w128,w2,w5,w0,w3],[w19,w1,w35,w2,w5,w0,w3],[w19,w1,0xc0c0ccccc0c0cccc,w2,w5,w0,w3],[w19,w1,w2,w138,w5,w0,w3],[w19,w1,w2,w10,w4,w5,w0,w3],[w19,w1,w2,w10,w5,w0,w3],[w19,w1,w2,w6,w5,w3],[w19,w1,w2,w4,w7,w0,w3],[w19,w1,w2,w5,w0,w3,w118],[w19,w1,w2,w5,w0,w3,w76],[w19,w1,w2,w5,w0,w3,w22],[w19,w1,w2,w7,w0,w3],[w168,w13,w1,w2,w4,w5,w0,w3],[w168,w1,w2,w4,w5,w0,w3],[w86,w8,w1,w2,w4,w5,w0,w3],[w86,w8,w1,w4,w5,w0,w3],[w86,w1,w2,w4,w5,w0,w3],[w69,w13,w1,w2,w4,w5,w0,w3],[w69,w1,w2,w4,w5,w0,w3],[w72,w8,w1,w2,w4,w5,w0,w3],[w72,w8,w1,w4,w5,w0,w3],[w72,w1,w2,w4,w5,w0,w3],[w9,w13,w1,w2,w4,w5,w0,w3],[w9,w8,w1,w2,w4,w5,w0,w3],[w9,w8,w1,w4,w5,w0,w3],[w9,w85,w1,w4,w5,w0,w3],[w9,w29,w1,w2,w4,w5,w0,w3],[w9,w17,w1,w2,w4,w5,w0,w3],[w9,w1,w12,w4,w5,w0,w3],[w9,w1,w2,w33,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1105) (nx := stop_x_7) (decHints stop_P 6930 [0xcbe51a1df50103e5,0xfe52e5b49f5b4e0,0xcfd0c0c10f5e5110,0xe1ee5dce51e5b0e0,0xe5901e51b1bce50,0xfe4b2e55b4df0e50,0xe5a0f8e570fae504,0x10551550ebd6e0c7,0x105510550e106e10,0xc0f0c25e120f2e10,0xfde1380f3320e0c,0xe16e0c5e1d0f6e1b,0x337e52e30e505e50,0x38e59e359f0e3055,0x1f0c81e50e361f0e,0xae32e500fe30e0c5,0xe381f0e300e360f,0xdf2e31b0e300e39c,0xe201fe321f4e3433,0xe32ee3f89b31f9b2,0x5ce341f1e37ee3f1,0x55337e52e30e500e,0x1f0c2e20e372f6e3,0x6e32e50cfe30e0c9,0x6e4df54e02e38e0c,0xe2bce01e500db2e5,0xe2b2e06e50ae507f,0x5e0de51e00e51e0d,0xfe0ee5b2e0ba1df,0xb7e0de503fe0ae50,0xfe5b6e50ae507fe2,0x1e51b1bae52e105,0x9e53b4df0e500e59,0x43f6e534fae5ce4b,0xe0550ecd6e0c5e5,0x1e51b1b00fe52e3,0x51e5baa1df5b552c,0x6006005e55b03fe,0x36e5b1e505bae51e,0x901e51b1b00fe52e,0x5bae5de4b8e52b55,0xe5b8e0c6e5b4e52e,0x5113e5560df0e512,0x4fe500e53af06fe,0x2f2b24e52b55a2f,0x7fae52b3320c2b2b,0xe51e0c1e5f1f2e56,0x5c7f06fe5113e591,0x2b6e546f04fe500e,0xb22b20c2b2b12f0e,0xf50c0c1e592fce52,0x1e5b2e51e0c1e5b1,0xe51b1b00fe52e300,0xdf5b550e01e52c01,0xe52b03fe52e5baa1,0x5bae51e06006005,0x7e50e17e56e5b1e5,0xde56e5b901e51b1b,0x1e06006005e50e5b,0xe0552e5b7e51e011,0x32b222e31e56e5b2,0x2270f22123df222e,0x1e38020e1b3e23,0x6e22b334e50238e2,0xb5b1e305510323e5,0x60f23321e367f335,0x4f2332bf2df20e32,0xb02f23df29c29c23,0x5b2c0601b21b1b67,0xf330e50236e2006e,0xe0600602e25b3322,0x7e5b07b2031e0331,0xb00fe52e1ce5b92f,0x9e56e5beb01e51b1,0xe51e0111e0600600,0xe0556e5b4e52e5ba,0xe52b74e50e16e5b2,0x595595543f552b41,0x59060e1b55174df5,0x66050a0202005b00,0x6b0e055b5b7e5001,0x51e5b112b06b0ecc,0xb5b2e500106b501e,0xf52e35b5b5b1f555,0x6ba1f535a0f5314d,0xb64df6bed6be64df,0x601b51b1b67b06b,0xa0a0a03006e5b2c,0x331e0331e060060e,0xf1f7e5b07b7b1e6b,0xd90df07b36f7b05b,0xbce5b74f0e5b30e5,0x503fe09550004fe4,0xbe02e53e07e500ae,0xae512fe696ee51e6,0x6e68e0c6e64e52e6,0x4b4b664b4b664b4b,0xe61a0df1e64b4b66,0x2fbe61e2be65e4bc,0xdf04e3ce612fce60,0xf91dfe91df1e31b1,0x2c01e31b1b6e53e3,0x5e59e31e5319f0e3,0x9f881e50e384f311,0x2e31e5b2e311fe8e,0x85e53e3d91df3010,0x115e5ae32e519fce,0x8f9f881e50e30af3,0xe14cf0e108e111fe,0x76f1e12e3ce1ce83,0xe51e14e894f880e1,0x3413df30100afe38,0x80e3e23df3319c0e,0x411402fe32b2e3ce,0x367f1e34e882f80b,0x1e1ce311d2f117e8,0x12001001e1b53df2,0xe44e1440010e2b4e,0xe15510e4331e2b0,0x66f10e411e417e8b,0xe3c73df2b1e350e1,0x63df4d4d33e2b001,0x11410e2b4e35e80f,0xe3552b2b332e2b4,0x32b332e2be2f1e2b,0xb3df41e10e3c2f5e,0x4e12004b4b21144a,0xb5af5e0b001ebcf,0x2b49b7af9b1e410e,0x417e8b0e15513e48,0xb21e3001e33e411e,0xe800b220e32004b4,0x10e0b47f0b0b1e35,0x32b2b1e857f83e8b,0xe8a4f80e0b15521e,0xf00133225e30e0b2,0x144594df43e15d3d,0x311913344a64df41,0x127f15e81074df13,0x518c4f411440b2b4,0xe51e88af8444e37e,0xe1c6f3e14e80e14,0x36d3df30103310e3,0x3964df0e3f64df3e,0xf40e337f0e3ce80e,0x4e8d6f8847e0df13,0xb6f8404fe3f1f1e3,0xfe1ee303f30e11e8,0xf1120f5e12b4df06,0xc33f0c266f5e124,0x1fe11af1c2f3320e,0x6f0e440df9e1d2f0,0x440df6afde440dfc,0xb661f4df01ecb1e,0xecb0e67d3df4bcb,0x600ecb694df0ecb9,0xb6600ecb7c4df0b6,0xb0b2dcb0bbc4df0,0x861e8b1ecbe1fcb6,0xe2d6e2f0e6a4f68,0x3ecb82faecb2d02f,0x3bd6fc4f3b66a6f6,0xb3b33f3b3b94f3b6,0xd4e0df0e2d2e62d3,0x2bdb4e2b2df9f2e2,0xdbdbde4df5edb2e1,0xde2b35e2be1f9e2b,0x27f6e2b5b4e2b4af,0x1124f1176f13137f,0xe2b5bbe2b0afae2b,0x5f8e0aafce054e06,0x50e0e4f8e01e207,0x50e2b6e51e2b0efe,0x5f05da4df2b0053f,0xf00f4f0e05054f07,0xe560df2e51e0560d,0x411df87f009af50,0x2f44f560df560df5,0xe56e2b1e0d4f500b,0xfe2b0e0553e2b00f,0xe5f7fae597fae50d,0xe503e500e50ce2b9,0x1e51b1bce5c91df0,0x55b8a1df5b5ecec0,0xdf6e55bce52e5b1e,0x5b0e0cdaf0c0c021,0xd3df005eeecce51e,0x9050e1b502e32e52,0x455448bbaf4550e1,0xb4e47e55beca21df,0xe50e10c0c49bcaf9,0x505f3e54eec5b140,0x821dfa1f50e5b0e,0x4df5333d3df68f05,0xdf9b051e3571f541,0x21df3eec51b9b031,0xf35b73f5f74dfecc,0xf731df78f43faf88,0xc08fecec1bf4221d,0xf435b74f0e5b34ee,0x336eec4421df4496,0xf9b18f9b45b3398f,0x33550eec9b9b931d,0xb0e500e5ee5b73f5,0xe1901e51b1bce54,0xe0cf2f0c0c15f9e5,0xc5e50e5bee55e5b0,0xe5b2e5be5b5e55ee,0xbe5b91df0e502e51,0xe55b8a1df5b1aeec,0x45f5e511de52e5b1,0x51e5b0e0ca3f0c0c,0xe1010551e1eeecce,0x3e98e12b2e1ceec8,0xb0e935f994e13e5b,0xe5b1e10e5b8e55e5,0x2110e50e10e51b,0x11db0e1362df1e1,0x2e12b2b2e1005051,0xf9b8b8bb51df8b8b,0xf5f338b92b8b9b7b,0x8b2b112b2b2e51e1,0xdf580dfc3f580df,0xcc0e516f1e513358,0x7fe55b1e153e126f,0x64f119b5e12b5e10,0xdf55ff50df0bde1,0x50e1386f330b0ef5,0x15ef50df3e501f8e,0x110e50e10e51551e,0x11223df1130e1002,0x11e305100e311b0f,0x2e164f11e32b38b1,0xb7f2e53e1ecec32b,0xf1e51ec83f45516f,0xe10eec501f0e59b,0x13e415b0e365f3e3,0x5af2df11e381f531,0x331213df1050134f,0xf3141df9c9c1deec,0xeec442f443bf43b3,0xf145b41f0e5b0e12,0xec38fecec28f4193,0x9eec5b92f0e5b14e,0xe1001ce5b0e9c131,0x106e100e12000e51,0x31e2b0e44e12e405,0x612e2b0e15510e43,0x3e42b2b11e43e516,0xe2b5b2b115510e91,0x115f51e2b1e12b17,0x1df412e91653df15,0xfe2b951dfae2b4c5,0x2f1428f0e4e8f10e,0x10052b45fae2b116,0x63df34e2b52b512b,0x4d4d4eec00e380f9,0x2b10e2b12bd9f0e3,0x52b2b5b5b2e2b40e,0xe2bd3f1e2b12b2b5,0x5b5b86f14f2b2b32,0xd4d0e5b2b2b5bc9f,0x1000e10e515b2b34,0xe405106e100e120e,0x1e98bf941e2b4e12,0x4113e8b3e15513e4,0x50015255113e410e,0xe3223200212100,0x8b061df0e3224eec,0x51df8b8b118b8b41,0x92b69bb8f9b8b8b4,0x2b2b155251122b2b,0xe8b0e5b69b85f9b6,0x2231eec225b5b0b1,0xecbe10105515b5b3,0xca7fecece8fbe1ce,0x5e10e5bde51e14ee,0xe1002be5b4e15eec,0x5102e1001000e53,0xe2b4bf5e2b2e1005,0xf11b7f0e12b12130,0xb32ba9f4e2b4e156,0x3e12bf2b2e5110e2,0x50510be5b3e10055,0x11448b2b42e10105,0xbf94e47e519c1f4,0x3e133e90e12e53e9,0xdf1050143f5511e9,0x1d0f1514df1311d3,0x74df5b1deec8e5b3,0x4f4126f2bf1995bf,0xbe7f9b92b425f2bb,0x15bb1f0e5b13eec9,0x116eec464f446bf4,0xb861df9b45b11d7f,0x51e10eec9b9b58f9,0x106fe5ee5b5661df,0xc262f5e156f1196e,0x13c9f3320e0cc8f0,0x10c0c4e565fee50e,0xb550e16e0c9e1d7f,0x3bcb3b4b3b1e64b8,0xe6cb3bc0f3b614df,0x6c4df3b1e663f8b0,0xbac4df3b1e6f2f8b,0xb6c3f8b4bf63b993,0xe685f6990e6968b8,0x3b2d12f0e2d6d3f0,0x663b55f3b3b48f3b,0xf83f66a7f3ba41df,0xaf2d3b3bc8f3b638,0x5f969e7fc1f91e6e,0x1df0e2d3e61e9663,0xe12e52da3f2e2da3,0x7e105fe2b6e11e5a,0xe2bd8f0e2b7e193f,0xbae106fe5ee2b5b4,0x14f330b0e948f992,0xe97e59bfbe50e13,0x51e15e94e12e95bf,0x1df505105e11e2b5,0xa5f01ba4df10097,0x92e11e00e90cf3e9,0xff71df00281df10e,0xe9381df0e910081d,0x10550e10de16e2b5,0xdfae10dfe2b0e055,0xce2b9e1b5fae1181,0x1fe101055105510,0xae10105510550e10,0xdf330b0e9a81df99,0x5781dfce50e13881,0x1e15e97e5981df8e,0xe690f0e6cb6e655,0x81df02fe690e663f,0xdfae62e6c02fe6b,0x500fe6a31dfce64e,0x1b1bce53d55108fe,0xc81df00506e5be2c,0x2e3ce2cae52e2c00,0x6fe3771df0e35b,0xe81e52e3991df301,0x87e5ae89cf881e5e,0xe3030533553355ce,0xe3bdbd30532e53,0x3a1df8b1e55cfa0e,0xdf1b7bf81df7b08b,0xb31e0335e3c3ee50,0xbb191dfbb7cf02e8,0xe500e300e50df0bb,0xfe50df502e3c1e82,0xe50e31e57e3ce50d,0x532e54e300e32330,0xf0e1b8b01e5004e3,0x1e33e54e30ee50d,0x500e36bbabfbb610,0xbd0e35500e57e3,0x4fe523f5515b2e51,0x5106e500e55cf510,0xfab85e55e4c011b5,0x1e4c990df8ab491d,0xdfe36e4c2e54cde5,0x2e501fe09e50e00,0x3e05030e00afe87e,0x5510f55021df2e5,0xe04a1df2e00e2b1e,0x57e0508fe03d0030,0x3e01e530308fe02e,0x10e05590e515f3e5,0x2e59e0500e52e01,0xe5001e55e010e031,0x2b12e0545f556cf0,0xb1bce53c0bfe30e0,0x6e506e32c01e31,0x6b550ffe800691df,0x1e5c6e5a00534553,0xcf46a1df42e5cdcd,0xb7b791df7b2e0345,0xe00e50e0a05be5c1,0xc2e52e5c00891df1,0x321e536b1e505fe5,0x100110e5c6e52002,0x5c0e1b6b0e00e50e,0x1100ecd3e53144e,0x3d3d1e53d51e8b66,0xfe31001ecd5501e5,0x81e53e3391df300c,0x5ce81e59e82a1df8,0xf3384f332e0ce8be,0x5b032e053f050361,0xce03002b2b1e02e5,0xe02e503c8e02b1df,0x313fe050e05a1df7,0x5503372f0e3db2e,0xe03e30e02e50e32e,0xb1df0e30e035e063,0x316e01e530af330,0x2b12e01e52e0551e,0x5b4e5971dfee50e0,0x59e03e52e00e12e0,0xe507fe04e50003fe,0x2e5a91df5e5110af,0xca90df877a1df780,0xe8c5e58c01fe51e8,0xe09e8c011b551052,0xe01b553e001fe5b3,0xe53e09e500ae503f,0x6fe54e0ba1dfce04,0xe30b1df311b8e30,0x4e30e0cccf0c81e5,0x55e32e500fe30e50,0xe359f1e31e54e32e,0xf6e51b7e5106fe54,0xe5b0e0c3cf0c0c6c,0xe55bce502e58cf51,0x49f5be5d3315e5d9,0x651f6e9f1e6502e5,0x1df2d2d3e6fd6daf,0x191df7cf2b1df069,0x2c00c81df0891df0,0xa1df2a1df2e1b02c,0x606fe1b491df9cf7,0xf2f0e691f0e6cb6e,0x4fe6abf02fe690e6,0x6f9f6ccf9e62e6c0,0x2d2dee6a3f63cfce,0xe14c3e24c2160e0,0x6e21e3d13df31014,0x1130e134e22e17e8,0xc14c9c2ae3112212,0xedd2113df20109c9,0x533df131233df8c9,0xdd31e9c2e239c9c1,0xb1df72e20e31e12e,0xe715518c332dd877,0x9c42f9c9c112e8c2,0xe1331e12e8c15edd,0x3df1131e2be2df21,0x1b10e0319c9c1132,0xe18e0b2e2c010e,0xe10120ae24e1077,0x3139c9c11e2c3e10,0xd72e03d9c29e2df2,0x33df131be2c1bddd,0x1e10776e239c9c16,0x1df0edd01e9c2155,0xc1002011e00edd9b,0x906e2c2e01e15e2,0x4fe2b0ee4b0283df,0x3daa00de2b0ffe00,0xe7b0e03aa63df0ea,0x10e01224e2b4e01,0xf0e00ea1554e0a0e,0x1bce13d119e0ab1d,0xf001001fe1be2c1b,0x19cde12e2c00bb1d,0x54e12e01e12e2c6e,0xb7b01e2054df5e25,0xfb1df0e0ae0b4e07,0xe16e03e10e011e0,0xdf1313d991e05510,0xc1b0e92e03991714,0x13991184df131be2,0xcb1df1e0700a0a0,0xb1df77105012e2c0,0xdb1df701e16e2c08,0x6e2c2e015511e977,0xc01e11b1bce13d11,0x106e12c10e08e12,0xe11e01e12c00c5f0,0xb251be2c2e12e2ce,0xe0cb0e4b814df2e4,0x70e0992d1fd1f970,0xbec4df0b67e94df,0x95e4b2fb1df22699,0x1e4bab1df1e4b01e,0xbb1df3b2003b1e2,0x2e70b0b269b1df20,0xe61e02e90e7cb1df,0xf0e46c81df66c5f2,0xb774e2c6e017914d,0x6d1df15514e2c1b1,0xc1df4004b421c1df,0xc1df4070ac1df4a6,0xdf272cc1df0e2c77,0x1df4e74c1df77dc1,0xe78b70b222c0e75d,0xe725f7e0f0c1df7,0xffc1df373d9c1dfa,0x3ec1df6b1df7a14d,0xe2c1b1b2d1df72e0,0xed7284df0d1df37b,0xdfa7d1df0ae0fe0f,0x1df1e09c1dfa02c1,0xa4e2c003d1df005c,0x3c1df77bc1df0a0,0xe0df1d1dfe0f6e2c,0xc2c774d1df70e0f7,0x21df7e0f2c0c1df2,0xdf2e4b26e2c02e72,0xb6e2c2e010e4bb14,0x5250b12be2c1b1b4,0xf6e4b28d1df2210b,0xe202022c8e4b8c1d,0xb6e2c01e0b6e2c01,0x103e36e2c2e01e8,0xdf7e3aedd2f03df2,0x37edd3e35b2e3e33,0x33e87ad1df72e24e,0x483dfa04fe37e81e,0x4d4d0e3a003001e3,0xe32b0e3273df36e8,0x1df1e3221e841143,0x4d3e3287cd1df7bd,0x5e24b4b21e3007e3,0xe25b0e3bc3df36e8,0x22e3299270e1df79,0xe32e233227dd1df7,0x2e3fb3df30103313,0x2e3b84df302fe88c,0xed1df9947741e35b,0xdf77be3ecfce30e9,0xe100fe31e977fd1,0x16e86e10c3df0e10,0x1e19e35b2e16b4df,0x13be1be30e889f88,0x22f4df00e92de36e,0x91ecb21c3df4b920,0x20997b94df70201e,0xfc4df9967c94df70,0xecb222d61e9dd4df,0xf77dd1df20e91e21,0x920e8b2cd1dfbd1d,0xcbad1df6ecb9cb1e,0x2e90e7ed1df2e71e,0xb789f3b78b73b1e7,0xe1db3df00179cf8,0x1b133119110118c4,0x45b0e1374df16e70,0xe1df43e874114477,0xe314e1df11e3443,0x73e180e77e1df0e7,0x3df301033133e16e,0x4df302fe88c2e3eb,0x8847741e35b2e3c8,0x2e1df7e34e85e1df,0xe188776e1df77be3,0x17e0b50df7e2ee30,0x1e21e09e1df5e03e,0xe5100e19e03e100,0xf9924b20e09922e0,0x1b970e0cb0e9d14d,0x2260e90d4df9666e,0x200e2ce1df2de1df,0x1e21e62e1b099002,0x1b03e93b3b267e1b,0xdf21e1de1b99263e,0xdf014b4b21122692,0x1e29f4e14b210462,0x221f1df22003e13c,0xe1b22c02df221e1,0xbb5e22e13c002902,0x21e10e32bb8f1df,0x10e3c69f3c0e29f1,0xcf212df1df21152e,0x23f1df227f1df22d,0x3c69f3c0ef60df2e,0xb7b5f1df7b2e04e1,0x5e3c0ef60df01b21,0xdf0011e01e11e511,0xf0bbbb9f1dfbb6f1,0x20020100e300f60d,0x1552e01e12e3c101,0xf4e14c03fe12e3c1,0x90e103e100e11f1d,0x1712df2e14e4c10e,0xe9ff1df921e15b2e,0xe91e14cae14c3320,0xe04e304fe1551e15,0x6fe0107e102fe80,0x1e02e14e09002fe3,0xe02e91853df1109,0xe501fe010e0d02df,0x1be01e109fe01100,0x1b112e03c4e304fe,0x2e10ee3901e11b,0xefe32e800102df,0xe13d2e93e21e010e,0x121f1df2012df26,0x11be5c1b9302df90,0x402df00e200e11e5,0x16e5c002012e5c00,0xe0110e06e5c2e01e,0x2112df26e13d9e90,0x1b9502df90012dcf,0x1cf00e11e511be5c,0x602df0223f1df2,0x1e16e5c002014e5c,0xe1093e0106e5c2e0,0xe912e3df11091e02,0x100fe07f1df1e02,0xe0101fe0af1df0e,0x303fe1be01e19e05,0xcf923e1cf1df105e,0x10ffe3de8be30e92,0xe1bf1df105e302fe,0xe8be30e9a02df923,0xae14c02fe10ffe3d,0xe9b02df9211dcf10,0xe94e14cde14c3320,0x15b0e14c0e100e12,0x551e15e9112af2e,0x12e05e1bb3df012e,0xe03e1013e0e44df0,0x11003e21e0b12df7,0xe19e03e1e02df10,0x10e0fbf011e05510,0xdf2e03e11cf3e02e,0x102e10fbf2e0f02,0x18e03cce0c12df8e,0xfe0176f1a12df1,0x7e9de0d4f51e05b1,0x8f169ffbf14e911b,0x2df0c1df312dff,0xf115510e9512df99,0xe10e91ef1df1412d,0x115510e9612df991,0xf9924b20e0992155,0x6e1b0e0cb0e9024d,0x260e91d4df9661b9,0xdf228f1df2b12df2,0xe1b0990099202402,0xf1df1e922cf21e62,0x96e1b3b3b267e1bf,0x992662e1b512df1b,0x12e1b2e61e09935f,0x2e5b3e98e12e3df1,0xe5b0e9812df997e1,0xe5b7e15510110e55,0xbe50e10cfeec9e10,0x9e59e03e59e0de50,0xbe10e3be1550dfe0,0x912df9b20e1a12df,0xe355104e13ee3f9b,0xdf00900fe31e50ef,0x9a02df9b02df9602,0xdf61b512df1b1b00,0xc12df6102df69812,0xb099669f1df6f1df,0x912df67e1b1e62e1,0xe24b222e1b7e694f,0xd2cc2df221e2df1,0xe20e15510e4331e,0xf12df13e402105e1,0x50e144213e22b0e1,0xb50df00470df2e0,0xb10055ab4df502fe,0x1e16e02e104fe05,0xe04b20e000fe2b7e,0xc13df2e01e203c20,0xe31e01e3e13df300,0x2df2e04e30e02e22,0x2df331e01e21e012,0xe09c3e03c008e302,0xe0c23df8e0a23df0,0xb31e0f33df733df1,0x22df1e02e2032e05,0xe0321f3322df3300,0xb3f2306fe0222df5,0xf0e010e03c01fe02,0x1e0bb4df5ce0f44d,0xe2be0422dfbe05b1,0xde2b3e07e2b7e01,0xdf222e2df1e20220,0x92ab7d2dfab22ac2,0x2e10e23e15513e49,0xe1f22df13e41212,0x50e144213e2c22df,0x2f0f4b2f3f4b20e1,0x900e4b21b1b4b4b0,0x14344df40204b4b2,0xb14b155cb4df54b5,0xbf12122e104fe4b5,0xf414141e1bbf212c,0xdf0e141f1df0e439,0x5cf55e22df15ea60,0x20e1b3e201e20e01,0x2e304e3b13df3280,0x2df80e205e3232e2,0xdf3303200e22e883,0xdbf20e30e08e3432,0x7b02623df29c29c2,0x52f01b21b7b632df,0x3823df52f532df1e,0x30b60f0b833df0b3,0xdf30232e2330e00e,0x32df02e21e33c432,0x52f0bbbb932dfbb7,0xdf236e52f002024e,0xe36e52f2e02141,0xd24df21214b4b20e,0xe4b21b1b4b4b02,0xe35250b333c4b4b9,0xbba32dfbb7e4b000,0x2020200e30e4b0bb,0x201e32e3c303201e,0x233e3c870df870df,0xc30e870df2e08b8b,0x4e20103e14b222e3,0x2dfeb22ac2df2211,0x13bc2df3321eeb8d,0x202104e1010e20e,0xe2bd0e1f52df1e10,0x10e3ebebd32dfeb2,0xc51122c32df2121e,0xe1b3e201e20e06e3,0xe21e3b13df325e80,0x7e3232e22e3030,0x200e22e8142df821,0xe05e3c8e3db3103,0xdf29c29c2bbf20e3,0x1b7bf32df7b02523,0xf5e3c0e960df01b2,0xf0b33823df3ce32d,0x32230b70f0b933d,0x3dbdb30232e2330e,0x2dfbb042df02e21e,0xe300960df0bbbb24,0xdf960df20020200,0xf2e0216f233e3c96,0xf04b02e3c30e960d,0x4fe2b0ee4b0d83d,0xe22e100de2b0ffe0,0x2e24e2b4e07b7b05,0xe0342df07e2026e0,0xd4da002e302b2b25,0x2b4e01e7b0c63df4,0xa11010e020e033e,0xe0542df2e031554e,0xdf1e1cbfa0e00e19,0x42df7b00304df642,0x5115e3c3eeb1b7b7,0xdb772dfdb000e11e,0xfbb842df0e010a1e,0xe300eb0bbbb562d,0x1e13c4edb3e15010,0x2e01e13e3cebeb10,0x4b2213e22e3c1155,0xf924dff0f0e4b0e2,0x1551624df4421ef0,0xff0f662dff0f7e21,0xe2642df3e244f0,0x1200a42dff0ff0f2,0x42df8b22b42df152,0x8bc]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w9,w1,w2,w28,w4,w5,w0,w3],[w9,w1,w2,w10,w4,w5,w0,w3],[w9,w1,w2,w6,w4,w5,w0,w3],[w9,w1,w2,w6,w5,w0,w3],[w9,w1,w2,w4,w84,w5,w0,w3],[w9,w1,w2,w4,w70,w5,w0,w3],[w9,w1,w2,w4,w32,w5,w0,w3],[w9,w1,w2,w4,w5,w34,w0],[w9,w1,w2,w4,w5,w0,w3,w80],[w9,w1,w2,w4,w5,w0,w3,w76],[w9,w1,w2,w4,w5,w0,w3,w22],[w9,w1,w2,w4,w5,w0,w3,w23],[w9,w1,w2,w4,w42,w0,w3],[w9,w1,w2,w4,w7,w0,w3],[w9,w1,w10,w4,w5,w0,w3],[w9,w2,w4,w7,w0,w3],[w51,w1,w12,w4,w5,w0,w3],[w51,w1,w2,w4,w5,w0,w3],[w51,w12,w4,w5,w0,w3],[w51,w2,w4,w5,w0,w3],[w48,w1,w2,w4,w5,w0,w3],[w24,w13,w1,w2,w4,w5,w0,w3],[w24,w8,w1,w2,w4,w5,w0,w3],[w24,w8,w1,w4,w5,w0,w3],[w24,w1,w2,w6,w4,w5,w0,w3],[w24,w1,w2,w6,w5,w0,w3],[w24,w1,w2,w4,w5,w0,w3],[w13,w8,w1,w2,w4,w5,w0,w3],[w13,w8,w1,w4,w5,w0,w3],[w13,w29,w1,w2,w4,w5,w0,w3],[w13,w17,w1,w2,w4,w5,w0,w3],[w13,w21,w1,w2,w4,w5,w0,w3],[w13,w40,w1,w2,w4,w5,w0,w3],[w13,w1,w12,w4,w5,w0,w3],[w13,w1,w2,w96,w4,w5,w0],[w13,w1,w2,w10,w4,w5,w0,w3],[w13,w1,w2,w6,w4,w5,w0,w3],[w13,w1,w2,w6,w5,w0,w3],[w13,w1,w2,w4,w5,w34,w0],[w13,w1,w2,w4,w5,w0,w18],[w13,w1,w2,w4,w7,w0,w3],[w13,w1,w2,w5,w0,w3,w23],[w119,w1,w12,w4,w5,w0,w3],[w119,w1,w2,w4,w5,w0,w3],[w147,w1,w2,w4,w5,w0,w3],[w120,w1,w2,w4,w7,w0,w3],[w8,w85,w1,w4,w5,w0,w3],[w8,w29,w1,w2,w4,w5,w0,w3],[w8,w29,w1,w4,w5,w0,w3],[w8,w49,w1,w4,w5,w0,w3],[w8,w167,w1,w4,w5,w0,w3],[w8,w21,w1,w2,w4,w5,w0,w3],[w8,w21,w1,w4,w5,w0,w3],[w8,w1,0xbbbbaaaabbbbaaaa,w4,w5,w0,w3],[w8,w1,w35,w4,w5,w0,w3],[w8,w1,w139,w4,w5,w0,w3],[w8,w1,w12,w4,w5,w3],[w8,w1,w2,w10,w4,w5,w0,w3],[w8,w1,w2,w4,w70,w5,w0,w3],[w8,w1,w2,w4,w32,w5,w0,w3],[w8,w1,w2,w4,w5,w0,w3,w76],[w8,w1,w2,w4,w5,w0,w3,w23],[w8,w1,w2,w4,w7,w0,w3],[w8,w1,w10,w4,w5,w0,w3],[w8,w1,w4,0xf3f3f0f0f3f3f0f0,w5,w0,w3],[w8,w1,w4,w70,w5,w0,w3],[w8,w1,w4,w32,w5,w0,w3],[w8,w1,w4,w5,w0,w3,w101],[w8,w1,w4,w5,w0,w3,w76],[w8,w1,w4,w5,w0,w3,w22],[w8,w1,w4,w5,w0,w3,w23],[w8,w1,w4,w7,w0,w3],[w144,w1,w2,w4,w5,w0,w3],[w107,w1,w2,w4,w5,w0,w3],[w93,w1,w2,w4,w5,w0,w3],[w85,w21,w1,w2,w4,w5,w0,w3],[w85,w1,w2,w6,w4,w5,w0,w3],[w85,w1,w2,w6,w5,w0,w3],[w85,w1,w2,w4,w5,w34,w0],[w85,w1,w2,w4,w7,w0,w3],[w85,w1,w4,w5,w0,w3,w22],[0x4c4c4c4c4c4c4c4c,w21,w1,w2,w4,w5,w0,w3],[w100,w1,w2,w6,w4,w5,w0,w3],[w100,w1,w2,w6,w5,w0,w3],[w100,w1,w2,w4,w5,w0,w3],[w29,w49,w1,w2,w4,w5,w0,w3],[w29,0x8c8c8c8c8c8c8c8c,w1,w2,w4,w5,w0,w3],[w29,w21,w1,w2,w4,w5,w0,w3],[w29,w21,w1,w2,w5,w0,w3],[w29,w1,w35,w2,w4,w5,w0,w3],[w29,w1,w12,w2,w4,w5,w0,w3],[w29,w1,w12,w4,w5,w0,w3],[w29,w1,w2,w66,w4,w5,w0,w3],[w29,w1,w2,w6,w4,w5,w0,w3],[w29,w1,w2,w6,w5,w0,w3],[w29,w1,w2,w4,w5,w34,w0],[w29,w1,w2,w4,w5,w0,w3,w22],[w29,w1,w2,w4,w7,w0,w3],[w29,w1,w2,w5,w0,w3,w23],[w172,w1,w2,w4,w5,w0,w3],[0x5454545454545454,w1,w2,w4,w5,w0,w3],[w17,w49,w1,w2,w4,w5,w0,w3],[w17,0x8888cccc8888cccc,w1,w2,w4,w5,w0,w3],[w17,w21,w1,w2,w4,w5,w0,w3],[w17,w145,w1,w2,w4,w5,w0,w3],[w17,w40,w1,w2,w4,w5,w3],[w17,w1,w35,w2,w4,w5,w0,w3],[w17,w1,w2,w112,w4,w5,w0,w3],[w17,w1,w2,w4,0xf5f5f0f0f5f5f0f0,w5,w0,w3],[w17,w1,w2,w4,w32,w5,w0,w3],[w17,w1,w2,w4,w5,w0,w3,w22],[w17,w1,w2,w4,w5,w0,w3,w23],[w17,w1,w2,w4,w7,w0,w3],[w17,w2,w4,w7,w0,w3],[0x5555555544444444,w1,w2,w4,w5,w0,w3],[0x5555555550505050,w1,w2,w4,w5,w0,w3],[w54,w21,w1,w2,w4,w5,w0,w3],[w54,w1,w2,w4,w5,w0,w3],[w97,w1,w2,w4,w5,w0,w3],[0x7777000077770000,w1,w2,w4,w5,w0,w3],[w49,w1,w2,w6,w4,w5,w0,w3],[w49,w1,w2,w6,w5,w0,w3],[w49,w1,w2,w4,w5,w34,w0],[w49,w1,w2,w4,w7,w0,w3],[w49,w1,w10,w4,w5,w0,w3],[w167,w1,w2,w4,w5,w0,w3],[w105,w1,w2,w4,w5,w0,w3],[w67,w1,w2,w6,w4,w5,w0,w3],[w67,w1,w2,w6,w5,w0,w3],[w67,w1,w2,w4,w5,w0,w3],[w21,w1,w35,w2,w4,w5,w0,w3],[w21,w1,w12,w2,w4,w5,w0,w3],[w21,w1,w12,w4,w5,w0,w3],[w21,w1,w2,w43,w4,w5,w0,w3],[w21,w1,w2,w10,w4,w5,w0,w3],[w21,w1,w2,w6,w4,w5,w0,w3],[w21,w1,w2,w6,w5,w0,w3],[w21,w1,w2,w4,w5,w34,w0],[w21,w1,w2,w4,w5,w0,w3,w114],[w21,w1,w2,w4,w5,w0,w3,w76],[w21,w1,w2,w4,w5,w0,w3,w22],[w21,w1,w2,w4,w59,w0,w3],[w21,w1,w2,w4,w7,w0,w3],[w21,w1,w2,w70,w5,w0,w3],[w108,w1,w2,w4,w5,w0,w3],[w145,w1,w2,w4,w5,w0,w3],[w87,w1,w2,w4,w5,w0,w3],[w99,w1,w2,w4,w5,w0,w3],[w40,w1,w35,w2,w4,w5,w0,w3],[w40,w1,w2,w4,w32,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1105) (nx := stop_x_7) (decHints stop_P 7251 [0x24dfaa34dfa3e033,0xdf0a7be34df7baa6,0xf4b4b0204b4b2a50,0x4b22e300334bc34d,0x3c2eabb762dfbb1e,0xdfe32dfa2aa0e03e,0x220ea50df0a1aa42,0x7b03e20e11ea1551,0x4edb1015514e07b,0xe2b5e01e21e009f0,0x75f500bd16e01e21,0xc52df4b4200112e0,0x4a42df4b72994df7,0x1252df39f4a324df,0x724df4b42df91a9,0x3c0ed5f0e1be42df,0x62df02100115511e,0xa04b1c1df2f62dfa,0xbb62dfbbf42df0a0,0x452df32120e3d5fb,0x52df01e3cc32df3,0xe10ed5f7b262df7b,0x3c10010ed5f01550,0xc3c326f752df369f,0x2df922dfa0e00e33,0x2df6b1dfa774df15,0x852df7b0a224df94,0xf335e3c3ed5f1b7b,0x1e3a0fa384df552d,0xc1dfac62df0a31e0,0xd62dfbb952df0e02,0x300e300d5f0bbbb,0x83b32df3352df30a,0x52df7b01e32e3c1e,0xf33c69f3cd5f07ba,0xed5f2e03faf652d,0xf0e21e4b3e22e3c3,0x729927a94df722f0,0x80df7e22e1a34df7,0x780df780dfe62df7,0xe24e1190df190df,0x2df07b10122252df,0x71df0e1bd0e100b5,0xb022034df7e25116,0x2df07e22e14e07b7,0x11001102e11e007,0xe2011a5f100bd16e,0xe14b22b24df22114,0x7a4df722470df223,0x1e13b34df3329927,0xb2442df0e204b2e2,0x3e10e3ebeb172dfe,0xeb100e1452df1e12,0xe00e153e100fcfeb,0xc42df1e1e22df0b0,0x7b062df7b00824df,0xc3ebd113e860df1b,0xe0100b11e0115e3,0xbbbb272dfbb162df,0xe3001ebd01860df0,0x2e3c1e11e82e100,0x3c1e1860df860df1,0x13cbd30e01e2b03e,0xdfcc0b0b1e50e2b1,0xf330b0c2b0bccfb4,0xe0b2e11e4b12c34d,0x680df372df680df1,0xb51100e233680df,0xb0b5504e5552df4e,0x1e50011220500b50,0x1e10e514e01e7b0,0x13e012e0472df2e,0x22b3e27e01e50020,0x2e31eeb0c4dfeb3e,0x1e21e12e503e11e5,0x202e3ebeb572dfeb,0x4e26e3223e19e30e,0xc4df722c24df2211,0x53d34df33292b271,0xdf223e14b220e11e,0x9f672df29f4e2144,0xfcc5e213e23329f2,0xdf517b1104e1752d,0x27b1e4b211055e52,0x4df0e4ba94df4b4b,0xb4b4b2ebeb4b4b92,0xdf4b4bae34dfa0e7,0xcb2e4b29b0e4bfb4,0x2e4b29d9d4b4b2e2,0xb1e0d1e22e4b0ebb,0xbf32df2a2742dfc,0x2dfe42df27b20d1e,0x7b1e8b5f1df2a285,0xdf8ba062df2ecc1e,0x4b4b201e4b20bf81,0xb4b4ba24df4b4b29,0x34dfa0e04b4b2ebe,0x4b4b0b2d4df0b6af,0x4b872df09f0e4b26,0x4b072df4b4b2cb4b,0x4b0eb4b4b342df0e,0xb4b2542df00ebb4b,0x1e240f0e4b472df4,0xf200842dfcb200cb,0xd42df0b0b26042d,0xf202952dff42df20,0x2e61e08b8b266f1d,0x3edb067cf66162df,0x2b872dfee2b0ce4b,0x9f00de2b12fe05e,0xbe62df4b99f872df,0x32df4b0eeb662df4,0xb9f4df762dfbbbba,0x2dfcb40f4b372df4,0xdbbbbcbd32dfcb17,0x42dfbbbb562dfcb9,0xfcb572dfcb242df1,0xce1dfbbbb962df40,0xdfbbbbd62dfb62df,0x672df40f9f1df8f1,0xfbb40f1ebb40fc3f,0xbb272df40fbbb81d,0xe00e1bb191dfabf,0x4dfc72df1e1ebfa,0x2f1b7bd72df7b002,0xfdb001e11e511be5,0x10b72dfa0edb582d,0x2dfebeb0972df00e,0x3c03eeb182dfebe7,0xc4edb4e10e50114e,0xe13e3cebeb101e13,0x20e02e16e52f2e01,0x4df20e14b4b22edb,0xeeb21b1b4b4b0242,0xb001e11e5115e3c2,0x14b4b22edb682dfd,0xfbb0e4b0a72df00e,0x3c00eeb0bbbb482d,0xc5edb4e10e50114e,0xe13e3cebeb101e13,0xdfdb2e3c11552e01,0x72df11132dfdb582,0x3c0eeb082dfebebf,0xe13c4edb3e15511e,0x5eeb1e13e3c1eeb1,0xedb682dfdb12e3c1,0xdfbb4b282df114b0,0x5511e3cebebbb382,0x1eeb1e13c5edb3e1,0x2e3c15eeb1e13e3c,0x4b4b20edb2022e1,0x1b1b4b4b02f0f211,0xdfa3304b4b22eeb2,0x210e21e11e51ae24,0xfeb0e4bc82df1e4b,0x2e4b1e321eeb092d,0x1edbb82df5edb2e1,0x31e82dfd82df1eeb,0xdf15eeb1e1cf1df1,0x3e21e3391df33f82,0xd2dfab223224e2df,0xc3e20e14e5992ab9,0xf2e1221e12123119,0x13e23a2df0e10b2d,0x28c3e20e150e1442,0xdf321e18020e1b1e,0x4e80e235e21e3f13,0x22323230e2338e0b,0xf29c9c2ae3992df3,0x2332a03df20202db,0x81b21babd92dfab0,0x3df11fa92df1e11f,0xa33dfc92df0b3342,0x92df0b81f0b043df,0x32330e9c32e25b3b,0x2e21e34c992df332,0xb23e11fabe92dfab,0x2df233e4c24240e0,0x46e11f2e823bf4f9,0xb401e31e4c93df00,0x474df541e19040e1,0xdf442ea2df25b145,0xdf7a2df48b1df9a2,0x1df449b2df421360,0x4ecf447b2df0e43e,0xdf84ab3b2dfab4e,0x413e11f41550e136,0x2df0e40e6b4ef1df,0xf0a2df0401a2df92,0x40e38c6b2df4d93d,0xf1b41babba2dfab0,0x14df11f2a2df2e11,0xf484dfaa2df6b33e,0x4a2df6b71f6bd84d,0x43b32df6a2df35b3,0xdfab843c1df8a2df,0x31e4c360df8abca2,0xf346b2df40e36b6b,0xab41e36e11f32e1d,0xf1df0e11fabda2df,0xdf6b4b2df6b311fe,0x4b26e11f2e86b421,0x38c9b2df24b20202,0x21bab1b2dfab020e,0xdf52e10e360df81b,0xa2df155db4df5fa2,0xab2b2dfab6e25b15,0x115514c332360df8,0xc1212119c39c9c13,0x113e4c14141e12e4,0x1552e8164f15b2df,0xe20e14e4c212e4c1,0xe1023df3e18e88c3,0x4e22e16e8116e230,0x2ae3112212330e13,0x202bbf28c114e4c,0xeab102331903df1,0x1423df4c14e4c201,0x43dfb33dfdb2df13,0xe25b3cb2df1b0f11,0x30e133232330e133,0xf8abeb2dfab2e20e,0x41415514c332e90d,0x1f1fb2df113e4c1,0x10012e4c11552e81,0x4e1000e20e14b21e,0xe1553df13e40210,0x2210e21e2df2e22b,0x42197e20e12e41e9,0x2dfa21a100250e14,0x334d4da00a00103,0xf1c2df31e4c01b1b,0xc2df80f373df173d,0xb941141220e32b30,0xb2c2df1551229aba,0x232f90dfab4c2dfa,0x3c2df1e4c4d34d33,0x1e14b214c4c86f,0x402104e1010e20e1,0x2e2cd0e1ea3df13e,0x2df91e210e22e2df,0x214e23e12e41e9ad,0x220014b2250e144,0x4c00201b1b6e2121,0x25b0e0bcc3df0b22,0xc2992abbd2dfab9e,0x2ab5c2dfab215514,0xc0b0b21e4c2e2332,0xe106e100e1cbf14,0x4df2e14e4c10eeb,0x2dfebeb7e15b2e1e,0xc02fe11e4c0eeb7c,0x15eeb3e12e4c6e14,0x12b0e1c22df1551e,0x19b0e12b1e120f5e,0xf2be130e13a2df0e,0xe070df9c2df070d,0xdfbe13e30c2df332,0xdf2e1ab2dfce1cb2,0xe21e070df1e18c2,0x2e1001e14b23e100,0x1764df1e10020210,0xeb5e2dfeb4e22b0e,0x22122dbdb3e233eb,0xdf1eeb110e2cc2df,0x2df1e50e12233dc2,0xe4c1e1004510e5ec,0xe1010e4041032e15,0xd2df25b0e1574df3,0x41190d2df4114425,0xe411e92e1444e2df,0x3e91e13e9ed2df92,0xdf1040139f455e13,0x1043115e4c991b93,0x4df4c15e4c010eab,0xf584df2d2df131e1,0xb38c2df1d0f1e84d,0xdf41c32dfec2df15,0xd2dfab944c1df1d2,0x5511e4cf80df9ab3,0x4e1df143e2df40e1,0xfab41e12e4c1e844,0x51e1f80df9ab4d2d,0xf12e4c11552e811e,0xb0e106e100e1e22d,0xc15b2e17b4df4e11,0xbcd2dfab0b5e14e4,0xe11e4c1e1b90df8a,0x81e12e4c8e14c02f,0xdf0e1f22df15111e,0xb2df14e20f6e1f12,0xf25e15b2e1fb0e10,0xf4420e20fdd2df20,0xe1db2df02fe11c2d,0xf15e20f7e12d2df6,0xb202024b21e16d2d,0xb892df2cbcb29924,0x2b2df2c14df3b1ea,0xb63bf14df3b1eab,0xbed4df3d4dfdd2df,0x222d69c2df0bc0f0,0xe92e2d32df25e2df,0x2c2dfabab5c2df20,0x992cb20e0b24c2df,0xdf23b26c2df3b9cb,0xdf23b27c2df3bbb2,0x2ab2fc2df1e0beb2,0xdf2ab23d2df0d2df,0x55f3b0e2df20bff1,0xb0b6c6c0b1eab3b,0xb491df6c6ccd2df,0x5b2df1995e12b1e1,0x90e2df924e15b9e1,0xdfde133c2df3320e,0xf0e51e19e99e1fb2,0x100e1ebf14e5fd2d,0x14e4c10eeb0e106e,0xb7e15b2e1f04df2e,0x1e4c0eeb6e2dfebe,0xe12e4c6e14c01fe1,0xe14b1551e15eeb3,0x2e14e4c19eeb9e10,0xbeb5e15b2e1eb4df,0xe11e4c0eeb7e2dfe,0xb3e12e4c6e14c03f,0xe11e04b1551e15ee,0xe1ee2df10e90e10b,0x4f2df004e109e100,0x2df2e10ce11e0900,0x2e07e13f2df6e12f,0x20e04b27e9d554e1,0xb104df29292892df,0x4d4df0b665e1b0ec,0x6f2df02260b90f0b,0xeb01e2009d27f2df,0x5f2df21e62e1b0eb,0xb0e0cbcbbb2df0e2,0x67e1b60b0b2665e1,0xe30de1b2a41df2,0xf0e09c1e001fe32e,0xafe02e301fe0713d,0xdf223220e000fe30,0xe10e02e24e022882,0x2723df21e00e1550,0xce2026e02031002,0x24240e0303df011e,0x782df030e00e4200,0x20303df1e02e23e0,0x3df01fe03d2e0424,0xfe0dddd3e030e0c3,0xe0228f4403df2405,0xc3313c00fe301e3e,0x1b1b1e3603df3319,0x3df02e2de32c01e3,0xe36e801e32e80070,0xe39c0e33cee3009f,0x1e31b1b1e3503df0,0x803df02e2de32c0,0xfe36e801e34e80,0x22622df223224b22,0x234e0b0e10248e23,0xe0322bbf22b23df2,0x6e0b2e5c020e1b20,0x21e479f4104206e2,0x22df232dbf21e424,0x23d79f40246e2325,0x3df7b2e09c9c1e0b,0xdf0b32be5c1b7bc0,0xe9c0030b34f0bd33,0x22e5c00d03df1e00,0xc2e024246e5c0020,0xfe002fe33e0306e5,0x1fe09c0e0613df05,0xce310dfe37e04e30,0x3df82e202b82df20,0x301fe84c3e34e881,0xe3dddd0dfe37e82e,0xdf82e202a82df20a,0x1fe84c3e34e8913,0x432df00fe37e82e3,0x92df1b1b33022df3,0x9f2edb2e31e83119,0xbacfebeb303df117,0x2e1aeeb3e15510ee,0x33e04b03e32e0155,0xdf5e05e30e02e20e,0x1e01e23c221e0643,0x3e01e21e30e0db01,0x87f303e30e0c13df,0x1e022ee2df9e22e3,0x3e03ee24e11e0322,0xe00e10e012f2df11,0x100316e011003e10,0x1e3116e2011f71df,0x3ce0b6e82e14c4c1,0xe311221214c0e12e,0x8e3d13df310410a,0xf2df04e31e01e53e,0xe51e013e01e33e0d,0xf022e08e35010e02,0xf7e27e01e500103d,0x53e3232110e25b2d,0x1e122003df220e15,0xb2df119c9cbe21e3,0x15b5b2e31122121f,0x111e9c1330e1d2f1,0x1103e10e5d1203df,0xdf4b832df2114e5d,0x22df0122df0e0a32,0x2922b2df20e04b24,0xcbcb5e1b2004df29,0xb91f0b5d4df0b66,0xdf643df02703df26,0xdf142df042df2743,0x2e1b08801e202242,0x2333df2813df21e6,0xb6e1beb2df2ad1df,0x3df2662e1bacf1bc,0x267e1b60b82f0b44,0xe02e1b2e61e0283f,0x2e21b033e03c0033,0xf3fe4df33dbdb1e0,0xce0743df5e01e372,0x3dfae09c0e0923df,0xdf97f1e05b36e0c2,0x3be02b7f239e0411,0x3df2e2ae33e9c3e,0x87133df72033102e,0x3ee87e34e9c2e33e,0x6e2de3871df2e35b,0xe12e031e02de2df,0x4e9cee03e9c00155,0x9c9c93f9c9c112e0,0xdf181df1e05b3ee0,0x9c32e9c2e2de0081,0x2328c8c33e9c4c9c,0x13df2e20e30e133,0x7333df7209c9c102,0x733115518c332dd8,0xc9bf9c9c112e8c2e,0x233df8c4edd109c9,0x781df9c9c1314e8c,0x1e32e8c15edd9c9c,0xb455404fe3322df,0x322f1e34e8343df8,0xf337e802e3313df3,0xc2e3d23df1e3243d,0x3550b1e0330dfe89,0xe0cf2df01e3552e0,0x33df2e5ee03de032,0x305b0dfe09c1e050,0x9b2e21b0cfe32b1e,0x8e3770df89b443df,0xe31e770df0270f20,0xe31b0f19c1e365f7,0x7e3433df8e3021b9,0xe13edd22f92df2e2,0xf2df25b33243df31,0xf0e9c2239c9c132e,0x3e5d7543df72403d,0xc9c102513df21551,0x4fedd0e5b19e5d09,0x32df732df9cde5b0,0x2df803df222df009,0x13df7b1df133dfe9,0x343df61bacf2e1b9,0x69b1df6d03df631f,0xe1b1e62e1b02c2c6,0xe1b7e638f543df67,0x1b0e50be52ebd22,0xe509e51e0df2df20,0x3a0df00943df004,0xe5103df2e50ce51e,0xd1e52e05e5843df8,0xbe100e14b1550eb,0xe1003df10e90e1,0xd43df92ae120f4e1,0xfe13b43df3320e9,0xe1c43dfae1203df0,0xe34b2551e15e97,0x130e14c33111b7e3,0x153df82e28e3be89,0xedb6e30e9c4e34e8,0x3df8f43df2e82e32,0x54df2000fe32e805,0xb020e06e16e05e20,0x11005e23e14e07b7,0x44d94df42e14e0,0x11e09100444e3df4,0xe0102e15e016e3df,0x3e10e01e7b0be37,0x874df1e33e05e14e,0xe3de00e33e3df0e3,0xb0002fe300fe0307,0xe12e0ee30e1000e7,0xbe02e1000fe35e09,0xe003fe32e001fe1,0x3df0e091ecb0099f,0x2ee0cb8e601fe07e,0x2b7e3de2b1cfe61e,0x109fe33e17e30afe,0xb00101207e2f3f2,0xbcf0e24b4b22116e,0x1e12e41ebcf253df,0x2e40e01e412216e2,0x1b1b005c5c404b,0x42e01550fd3df009,0xb7b0be42e046c1df,0x443e01e6b0e40e07,0x4df5e00e6b4002df,0x1b2e03d0030e033,0xf0e00e3df0e02c2e,0x5c1df7e030e0684d,0x7b02e6b6e02e4be0,0x3df6b40002df000e,0xdf02fe06b1bf6b35,0x1b2e03d0010e0434,0x2e40bfe2b3e092e0,0xfe2b3e05e2b6e0,0xe0103e1034df10e0,0x14e07b7b06e21e16,0xdf1000e11e07e21e,0x16e01000e22e0470,0x1100be8b4e07e21e,0x6e00e2110e00e100,0x4e07b7b02e22e102,0xb7e01e20e4b15e2b,0x4b01fe02e90e02e2,0xde2b3e00afe2b0ee,0x1e1010f0f222e100,0x1e92210e2cf3df22,0xc82df220101e12e4,0x993e1200101208e2,0x4df13e050e144211,0x504df102e11e023,0x11e01e16e010111e,0xe11e013e011a72df,0xe06e1010e07b7b03,0xe1001e1303df013,0x3d0010e0404df4e0,0xdf0e01100e501fe0,0x7b02e1be014e0972,0x7e01e10303df000e,0x4fe01e8f1453df11,0x200ce8b6e0201e10,0x15214e04e6b002,0x1b4002e40e00e42,0x1b3e05c5c404b41e,0x2e01550fd3df001b,0xe40011e0448c1df4,0x1550e10e07b7b0b,0x34df5e01e6b9014e,0xd1e01b1b1e030e05,0xdf0e00e3df00fe03,0x7c1df7e030e0784,0xe7b02e6b6e02e4ce,0xf6b953df6b499000,0xe0634df02fe06b15,0xce05e2b8e03d0010,0x6e02e10e02e1be01,0xb5e202bce01e2b11,0x20e13e54e12332e2,0x62f2e16b2e12219e,0xe0110201511222e1,0x64b00cb0e0734df3,0x1e94e6342df0afe,0x1e11cfe61e22e64e,0x1e3dfae2b2834df2,0x53df10afe2b95e2b,0x6f0e2b1403df2124,0x2b6cf0e2b1de92b6,0xf8e092b2e9753df9,0x1fe04b0010e0934d,0xe01e206fe010e050,0x4c53df246e02e6b7,0x470df02fe02451df,0xdf6e2b8e0de910e0,0xe02e1ce012e2b442,0xe000fe2b7e01e16,0x411010e022e03c3,0x3df4d4d30e01e34e,0x1e34e01b1b03026,0x3c3ae0363df00330,0xe2b4e04111e032e0,0x2b5e0163df4d4d36,0xca5e02e2b463df5e,0x5c0e010e01220e02,0xd63df0ea1550e02e,0x3e2b4e01e7b0e03a,0xe01aae0563df00ea,0x4e2b6e0aa0e040a0,0xf5e2b7e03ae63df3,0x1e1b7e02e2b663d,0xb1e25e0763df1ffe,0xf24df2a2e302fe2,0xe3221e841144e302,0x8473df8863df0a02,0x4d1e35e804c3e328,0x201e33e03004e34d,0x2b573df8e2b4e0a2,0xe0a4dab63df2e02e,0xa3e01224e00e2b35,0x673df8e2b4e03d0e,0xaace2dfaa302e2b,0x1141220e302e2b9e,0x98c3df4a3e4d0404,0x3df0a0a155122977,0x320a0df7773df707,0x38c8c4d4c0e4d332,0x1b1b014f4d8c8c3,0x8c4d881df4d31e8c,0x6b112b10e2b3e38c,0xe3020522b5e32e2b,0x332e2b873df1e2b0,0xf4d3c9f8e32b2b0,0x2b1227e31e2b04d8,0x2b22e2b6b0e2b10e,0xed3df4d2b110115e,0x32e2b973df0e2b4d,0xf0e5b3c2df4d1e2b,0x2b4db43df4d4d3c2,0xd2b6e5d01e4d1e5b,0xe0cb0e0044df3e04,0x3e6be0cb3df0e090,0xe6542df0e6363df,0x5e6ab1df0e6563df,0x3df863dfae6763df,0xafe62c2dfbd1df07,0x2df0af4df573df01,0xdf0673df0463df42,0x1b763df3e1b0663,0x1df773df473df0e6,0x73df67e1b4c2dfcd,0xf973df67e1b6e2f8,0xe0de13e0ce1b66d3,0x37e002fe3be0ce1d,0x10e0244df3e000fe,0xdf2e01ae2b8e0de9,0x1e16e03e159e0083,0x4e40012e0de2b7e0,0x40ea1551225e5c00,0x47bb83df7b4002e,0x3df4b4b0204b425c,0x3ea0e40f70df4b98,0xe04b4b1e4683df44,0x22df4444df414941,0xdf4b4bce5c2e0146,0x145b9f54f70dff70,0xc83df1e0a0040a04,0xa0a04b004b5c5c00,0xf4a83df46e5c2e40,0x5c783df1e5c0f70d,0x4d44d42e5c883df,0xbe100e14b16e5c2e,0xe1f83df10eeb0e10,0x3dfeb21e14bce100,0x13263df3320eeb29,0x93df6e1603df00fe,0x4b3551e15eeb7e11,0xdf30e880df7e31e0,0xe306e3be810e3f83,0x8800493df0e01040,0xe3ce82edb01fe34b,0x4f94df43e13c100f,0x1913344f83df4114,0x10e1b11193df1331,0x10402020e105e390,0xa93df84be8693df0,0xe35e12e8103e11e8,0xe3974df3310e03c0,0x1e31b1b1e3e83df0,0xe0a042e30ee32c0,0x4fe32e800793df,0x1ee30e11e8893df8,0x2c01e11b1bce13c1,0x993df006e10ee3,0xb4b2de36e108fe38,0xb4b294b4b20e09d4,0xb29d9d4b4b293df4,0xb6a493dfa0e04b4,0xcb0e64b4b0b6d4df,0x3df1e4b08801e22e,0xb703dfaecb1e4b36,0x693df200593df1ec,0xb26102df202793df,0x66993df2e61e03b3,0x83df01e4b06691df,0x3fe012fe2b0ce4bd,0x1b32e4b3300de2b0,0x3093df0e310e32e0,0xfe3901e31b1b1e,0xe8005fe3ce4b2e30,0xbee11e4b1100fe36,0xf0e100e1901e11b1,0xae1be4b02fe1393d,0x5e1b93df6e1903df,0x2e4177554e12e32f,0x3df449040e1b42e0,0xb424a3df40155478,0xbe45ce93df0a0404,0xb225c047b2a3df7b,0xe6b4f8f423e5c2e6,0xdf4342c9c1dfa440,0x7b2e034922df4354,0x3df4e5c1b7bf93df,0x4df6b34883df5c58,0xe0a0436ba1f6b88,0xdf1e09c1dfa3a3df,0x2e40a0a2e5c000a3,0xb1a3df7b2e6b6e5c,0x1e6b5cf8f5c5c07,0x454df2e4b26e5c2e,0x1b1b4b4b2e010e4b,0x5250b123d4b3e5c2,0xe5c01e206fe4b10b,0xe01e6b6e5c01e0b6,0x2b50df222e16e5c2,0xe2df3df220e104b2,0xe41e98f3df91e210,0x24b224b3df101e12,0x4226e1200101208e,0x4b44254df442e12e,0x4cbf44904df443e1,0xe14e5c0e1b40e014,0xa0104b125b3df102,0x11ebcf6a3df01100,0x219017b1b3df7b2e,0xe1479f413e5c6e1,0xebf4804df42e11e4,0x1b7b7a3df7b2e014,0x3df00e11e511be5c,0xe00e10e0b72dfa3b,0x15012e5c008a3df1,0x5c5c07b9a3df7b3e,0xe15e5c101e15c79f,0x11e4b1e26e5c2e01,0xf3f754dff3f1e21e,0x42446e27e0b2e41e,0xe21e41522e40423e,0xb4e07b7b020e015,0x21e06b3df00e208e,0xcd16e01e22b2002,0x3d2e40e12e054f50,0x445e5c0e1b44e04e,0xb3df4021554783df,0xa3df00e91004b428,0x513e92b3df9be49a,0x441e6b94102e9015,0x439f4554df4340e9,0xbba3df7b2e05e3d3,0xdf5c683dfbe5c1b7,0x3f6b984df6b34883,0x7b3df0040a0436b4,0xca3df1e0ac1dfa,0xb6e5c2e40a0a2e5c,0xc5c07bda3df7b2e6,0xe16e5c2e01e6b995,0x14e22df4654df42,0xe5c1b7bfa3df7b2e,0xb0b015e3d3ecd113,0xb3df1e00e1000,0xb2e10e00e0b015c,0xce5c1e16e5c2e101,0xb1e2b0e50e13dcd,0xb0c2b0bcc2c4dfcc,0x983df950df950df0,0xb59e8b1e11e4b12,0xb50b0b5504e56b4e,0xb0e00e50e1220500,0xb000e10e514e01e7,0xe01e5002001007e0,0x1e210e27e4df4e27,0x32eb2b29b3c4df9b,0xe13e53e13a83df3,0x1225e16b4e0b19e2,0x4df2e4b211020151,0xb4b4b253df0e4b75,0xdf40e7b4b4b21e97,0xe4b2c4df4b4b4b83,0x2de4b0e94b2e29b0,0xf0e47a3df424241e,0x3df424242424c03d,0x7b2424302df0e4ba,0xdf6b4fa3df2ecc1e,0x4b854df2e4b24791,0x4b4b21e90e0cb0e,0xd4df0b6ac83dfa0e,0x26b3df2264b4b0b7,0xe4b0990e00e91e4b,0x2b60df2e4b563df1,0xf6a3df2025a3df1e,0xb26d03df2028a3d,0x3dfaa3df200d1f0b,0x8b8b26402df202ca,0x1df660b3df2e61e0,0x3df04b1e20e10689,0x11fe2b06e4b0028,0xdf22e10cfe01e13e,0xb1e06e914b4b2954,0x1e511be5c1b1b4b4,0xe12e4b2bb3df00e1,0x3e12013d6e4b1e00,0x9e95e5c101e16e5c,0x4a54df4141a8e3d1,0x2bbe5c2e014032df,0x40a042b2b5456b2b,0xe5c00cb3df1e0a00,0x2e6b6e5c2e41e2b2,0x16e5c2e01e6b6e5c,0x1b4b8e90edb2022e,0xfa3304b4b22e921b,0x10e21e11e51a383d,0x321e91c3df94b5e9,0x3df5edb2e12e4b1e,0xe9fb3df2e91edbf0,0x13991df330c3df1d,0xb8e904b4b2f3f22e,0x204b4b22e921b1b4,0x20e11e514183df40,0xe4b0e11e4b27c3df,0x2124c3df12122e1c,0x5c3df2e91e1013df,0xa91df556c3df1de9,0xe24e34b220202e31,0x203e321e89f3df83,0x802e22e8dc3df80e,0x4b9e23e30e21e35e,0xa4df722020122110,0x3df76e0b8c299278,0x228c8c4e233227ec,0xf8c201b200b28c8c,0x8b0e0b232e8cac3d]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w40,w1,w2,w4,w5,w0,w3,w22],[w40,w1,w2,w4,w5,w0,w3,w23],[w40,w1,w2,w4,w79,w0,w3],[w40,w1,w2,w4,w7,w0,w3],[w40,w2,w4,w7,w0,w3],[w127,w1,w2,w4,w5,w0,w3],[w61,w1,w2,w4,w5,w0,w3],[0xaaaaaaaa88888888,w1,w2,w4,w5,w0,w3],[w60,w1,w2,w4,w5,w0,w3],[w1,0xaaaaaaaaeeeeeeee,w2,w4,w5,w0,w3],[w1,0xaaaaaaaafafafafa,w2,w4,w5,w0,w3],[w1,0xaeaeaeaeaeaeaeae,w2,w4,w5,w0,w3],[w1,w113,w2,w4,w5,w0,w3],[w1,w128,w2,w4,w5,w0,w3],[w1,w148,w2,w4,w5,w0,w3],[w1,0xbabababababababa,w2,w4,w5,w0,w3],[w1,0xbbbb0000bbbb0000,w2,w4,w5,w0,w3],[w1,0xbbbbaaaabbbbaaaa,w2,w4,w5,w0,w3],[w1,w58,w2,w6,w4,w5,w0,w3],[w1,w58,w2,w6,w5,w0,w3],[w1,w35,w2,w6,w4,w5,w0,w3],[w1,w35,w2,w6,w5,w0,w3],[w1,w35,w2,w4,w5,w34,w0],[w1,w35,w2,w4,w7,w0,w3],[w1,w139,w2,w4,w5,w0,w3],[w1,w130,w2,w4,w7,w0,w3],[w1,w12,w2,w4,w7,w0,w3],[w1,w12,w46,w4,w5,w0,w3],[w1,w12,w10,w4,w5,w0,w3],[w1,w12,w4,w70,w5,w0,w3],[w1,w12,w4,0xfcfcf0f0fcfcf0f0,w5,w0,w3],[w1,w12,w4,w32,w5,w0,w3],[w1,w12,w4,w5,w0,w3,w76],[w1,w12,w4,w5,w0,w3,w110],[w1,w12,w4,w5,w0,w3,w22],[w1,w12,w4,w5,w0,w3,w23],[w1,w12,w4,w7,w0,w3],[w1,w12,w4,w141,w0,w3],[w1,w2,w171,w4,w5,w0,w3],[w1,w2,w71,w4,w5,w0,w3],[w1,w2,w90,w4,w5,w0,w3],[w1,w2,w52,w4,w5,w0,w3],[w1,w2,w138,w4,w5,w0,w3],[w1,w2,w33,w4,w5,w0,w3],[w1,w2,w66,w4,w5,w0,w3],[w1,w2,w28,w4,w5,w0,w3],[w1,w2,w112,w4,w5,w0,w3],[w1,w2,w64,w10,w4,w5,w0,w3],[w1,w2,w64,w4,w5,w0,w3],[w1,w2,w169,w4,w5,w0,w3],[w1,w2,w43,w4,w5,w0,w3],[w1,w2,w26,w4,w5,w0,w3],[w1,w2,w46,w4,w5,w0,w3],[w1,w2,w129,w4,w5,w0,w3],[w1,w2,w149,w10,w4,w5,w0],[w1,w2,w10,w6,w4,w5,w0,w3],[w1,w2,w10,w6,w5,w0,w3],[w1,w2,w10,w4,w32,w5,w0,w3],[w1,w2,w10,w4,w5,w34,w0],[w1,w2,w10,w4,w5,w0,w3,w22],[w1,w2,w10,w4,w5,w0,w3,w23],[w1,w2,w10,w4,w7,w0,w3],[w1,w2,w53,w4,w7,w0,w3],[w1,w2,w6,w4,w30,w5,w0,w3],[w1,w2,w6,w4,w39,w5,w0,w3],[w1,w2,w6,w4,w5,w0,w3,w76],[w1,w2,w6,w4,w5,w0,w3,w22],[w1,w2,w6,w4,w5,w0,w3,w36],[w1,w2,w6,w4,w7,w0,w3],[w1,w2,w6,w4,w14,w0,w3],[w1,w2,w6,w30,w5,w0,w3],[w1,w2,w6,w70,w5,w0,w3],[w1,w2,w6,w39,w5,w0,w3],[w1,w2,w6,w32,w5,w0,w3],[w1,w2,w6,w5,w0,w3,w76],[w1,w2,w6,w5,w0,w3,w22],[w1,w2,w6,w5,w0,w3,w36],[w1,w2,w6,w5,w0,w3,w23],[w1,w2,w6,w7,w0,w3],[w1,w2,w6,w14,w0,w3],[w1,w2,w109,w4,w5,w0,w3],[w1,w2,w170,w4,w5,w0,w3],[w1,w2,w143,w4,w5,w0,w3],[w1,w2,0xf0f0f0f0c0c0c0c0,w4,w5,w0,w3],[w1,w2,w4,0xf3f30000f3f30000,w5,w0,w3],[w1,w2,w4,w175,w5,w0,w3],[w1,w2,w4,w176,w5,w0,w3],[w1,w2,w4,w30,w5,w0,w3],[w1,w2,w4,w70,w5,w34,w0],[w1,w2,w4,w70,w7,w0,w3],[w1,w2,w4,w41,w5,w0,w3],[w1,w2,w4,w39,w5,w0,w3],[w1,w2,w4,w32,w5,w34,w0],[w1,w2,w4,w32,w7,w0,w3],[w1,w2,w4,w5,w45,w0,w3],[w1,w2,w4,w5,w77,w0,w3],[w1,w2,w4,w5,w142,w0,w3],[w1,w2,w4,w5,0xffff0000aaaa0000,w0,w3],[w1,w2,w4,w5,w50,w0,w3],[w1,w2,w4,w5,w38,w0,w3],[w1,w2,w4,w5,w0,w3,w146],[w1,w2,w4,w5,w0,w3,w65],[w1,w2,w4,w5,w0,w3,w118],[w1,w2,w4,w5,w0,w3,w80],[w1,w2,w4,w5,w0,w3,w18],[w1,w2,w4,w5,w0,w3,w101],[w1,w2,w4,w5,w0,w3,0xffffffff44444444],[w1,w2,w4,w5,w0,w3,w174],[w1,w2,w4,w5,w0,w3,0xffffffff55550000],[w1,w2,w4,w5,w0,w3,0xffffffff88888888],[w1,w2,w4,w5,w0,w3,w114],[w1,w2,w4,w5,w0,w3,0xffffffffaaaa0000],[w1,w2,w4,w5,w0,w3,0xffffffffc0c0c0c0],[w1,w2,w4,w5,w0,w3,w110],[w1,w2,w4,w5,w0,w3,0xffffffffeeeeeeee],[w1,w2,w4,w5,w0,w3,w36],[w1,w2,w4,w5,w0,w65],[w1,w2,w4,w5,w0,w18],[w1,w2,w4,0xff00ff00ffaaffaa,w0,w3],[w1,w2,w4,0xff0aff0aff0aff0a,w0,w3],[w1,w2,w4,w42,w0,w3],[w1,w2,w4,0xff88ff88ff88ff88,w0,w3],[w1,w2,w4,w59,w0,w3],[w1,w2,w4,w79,w0,w3],[w1,w2,w4,w7,w34,w0],[w1,w2,w4,w7,w0,w3,w76],[w1,w2,w4,w7,w0,w3,w22],[w1,w2,w4,w7,w0,w3,w23],[w1,w2,w4,w141,w0,w3],[w1,w2,w4,w14,w0,w3],[w1,w10,w4,w5,w0,w3,w22],[w12,w46,w4,w5,w0,w3],[w2,w46,w4,w5,w0,w3],[w2,w10,w4,w7,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1105) (nx := stop_x_7) (decHints stop_P 6323 [0xb3e210e2ae4df2e2,0xe32eb2b29b4c4df9,0xf9b0e21105220205,0x8e32e233229bfc3d,0x22116e26e32202e2,0xb275c4df722c53df,0x221104b222e5b292,0x2270d3df70e20201,0xe5d3e20e5b4e233,0x8b8b4e5d2201e232,0xb004b4b004b4b1e0,0xfe691e04b4b004b4,0x8fe61e29e01e1b05,0x4b4b004b4b1e01,0x62c1e04b4b004b4b,0x4b004b4b004b4b9e,0x763df9e04b4b004b,0xf04b18fe61e24e60,0xb04b0a32df4b405d,0x61b763df02c2c004,0xd1dfec3dfdc3df1e,0xfc3df67e1b5c2dfd,0x5f0d3df67e1b6a4f,0xde10e5112e1b7e68,0xe1901e11b1b1e15b,0xb00fe1d73df0e100,0xe1213dfee19e4b12,0x2ef40df5e11d3df6,0x2b2b23e1b91df4e1,0xdf20e14b4b22edb2,0xeb21b1b4b4b02a53,0xb73dfa3304b4b22e,0xe211e4b21e11e51a,0x1eeb7d3dfeb4b2b2,0xdb3e10e50e2b1e32,0xf1eeb1edb413df5e,0x14cf1316d3df5d3d,0xd91df0ebd15eeb1e,0xbee15b0e10e511bd,0x12b00fe3901e11b1,0xe32e106fe39e4b6e,0x2064df22e1be3116,0x4b4b1e2b6e914b4b,0x204b4b22e921b1b,0xe20e11e51aa73dfa,0xdd3df94b0e2b2e92,0x123e10e52e4b21e9,0x1513df212bd3df12,0xd3df2e9cd1af0ecd,0xcd8cf0ecd100fe9c,0x5de01f4df9e011e0,0x9b3df00edb0e0100,0xdf51e0102fe010e0,0xb7e01e16e04e1560,0x1fe1de02e17e0de2,0x6e10ce193e1ee00,0xe015e013e0de2b2e,0xedb0e01ce02f4df2,0xe02e14e2b6e0de90,0x13fe0de2b7e01e16,0xe04b1e0882df0e01,0x1e20050e01be0911,0xfd3df2e024247e0,0x41e3df242e00e3df,0x462df03fe02951df,0x2df0e0100fe014e0,0x14e2b6e0ee91e098,0xfe2b7e01e16e02e,0xe06e100e10091000,0xde11e0eb007e3df0,0xe14e3df10eeb0e10,0xf6e1713df07fe100,0x554e12e07e16e3d,0xe1de0de1ce05e14e,0xfe2b2e06e1002f,0x3df0e01b3e314fe0,0xdb00fe3be010e04e,0x6e000fe37e04e32e,0xf0e01b3e304fe033,0xfe301fe010e05e3d,0x4df10100fe37e009,0xf41392df1192dfdf,0xdf41144cc1dfde3d,0x1f11f114c41e89e3,0xf43df319010e1b11,0xdf2e1441f3df42e3,0xee3df8443e3110f3,0x33135e14e83e11e8,0xdf3292df3ef4df30,0xc1dfae3df43e3492,0xc6e34e8be3df884b,0xe32c01e31b1b1e34,0xe3fe3df7e3053df0,0xe11e8ce3df8400f,0xf3df20d82df01ee3,0x44e83f3df4114427,0x3e804c114c41e11b,0xf43e3f43df311b1b,0x42e31e91e144ff3d,0x4e81e13e9bf3df94,0xe3e82df3033135e1,0xf884dc1df4f3df43,0xe31b1b8e34e85f3d,0xe8053df00fe84c1,0xf8400fe3ef3df5e3,0xe1ee30e11e86f3d,0xf3df887e1f82df10,0xce35e81e1ae30e8a,0x24b2de36e1300fe1,0xdfcb4bcbff4dfcb0,0xdf20e91e25ecb092,0x2473df863df88dc3,0x40df1ecb3b3b6c6c,0xbe43df0ecb00ecbe,0xecb153df0ecb00ec,0xe9cb260ecb8d4df0,0xf2ecb5f2df3ecb20,0xbc22f3df1ecb813d,0xcf2825f3df3f3df2,0xb6c6c3b1ebc1e3b2,0xa1df7c7caf3df3b3,0x2e23e34b200e37c2,0xe31b6e34e8004df8,0x80e9c5e301fe84c4,0xdf00ecb00fe308fe,0x9dcb4bcb090df090,0xcb3f4dfcb0cbcb00,0xb088003b05a3df1e,0xf0ecb90ecb4e62e1,0x3b666e1bcbcb8e2d,0x2ecb6cbcb3b9d4df,0x4ecb0e0cbcb6c2df,0x3b67e1b60e3b661b,0xecb2e1b2e61e00e,0xdfcb4bcb205dfcb0,0xb8f4dfcb02ecb482,0xbcb562dfcb842dfc,0x1b088003b06a3dfc,0xdf0ecb90ecb4e62e,0x1bcb1e1b01ecb7e2,0xf3b661bcb1b9f2df,0xf0ecb6cbcb3bad4d,0xecb7c2df0ecbc04d,0x6acf1bcb5e1b0e00,0xb6cbcb3b114df3b6,0x1b2e61e00e3b67e1,0xdb582dfdb001002e,0xf4e010e03b3df02e,0xe016e0eb2e06f4d,0x3edb02e10db0e05,0x4df0dbdb19e4df11,0xeb2e01b4e010e060,0x9e0e6f51e05b17e0,0xb682dfdb02fe01e1,0xdbce08f4df5e01ed,0xf4df1103edb02e10,0x10e0704df0dbdb10,0x9af51e05b102fe0,0xe100e100fe01e19e,0x2e09e1002fe1de03,0x1b2e0a04df7e04e1,0x1281df11e05b11e0,0x2e13c3df8e1be01,0xe8c0eebb04dfebeb,0x12e8c9e18c04fe11,0x14e8c10eeb0e104e,0xdf8e1551e15eeb5e,0xc04dfebeb02e14c3,0x18c05fe11e8c0eeb,0xeeb0e104e12e8c9e,0x1e15eeb5e14e8c10,0xe13e59e03e51e055,0x9e52e0ee503e504,0xdf19e4df11550dfe,0xb014dfebeb5e1d05,0x106fe355108e30ee,0xe31e58e37e16e32e,0x5e1e05df12b1100f,0x8e30eeb114dfebeb,0x16e32e107fe35510,0x8e100fe31e58e37e,0x5d214df5d5d453df,0xe102e1bd3df2e14e,0xd7e15e5dbe12e5bb,0x102e1d04df106fe5,0x2df6f4df0cb10e5b,0xdf08a3df0182dfe7,0xe62e1b0ebeb00bb1,0xb6e2dfcbb04dfcb1,0xacf1b8f2df0e1b0c,0x67e1b6cb014df61b,0x12e1b7e6a7f214df,0xb0e7b119a3df2edb,0xb2e15511e1beb0e1,0xb1e17e1b1e11b2ee,0x23dfce50ffe2bbe1,0xe50553e2b01fe51,0x14df4e5560df6e2b,0x2df1e1559e2b7e53,0xf21e100e10551136,0xe060df614df060d,0xdf03fe13963df332,0x5510550e10ce1223,0xdf5e1514dfce1010,0x14b1e1551e15e060,0x814df923e14b101e,0x1a63df50f50f20e9,0x12e9ee1323df04fe,0x5b0e1be2df0e100e,0x714df4e1501df2e1,0x104e1551e15e95e1,0x8abf14dfab83e14b,0x2e4c4e11e4cd60df,0xc9e1423df4c04fe1,0x4c11010eab0e10e4,0x4c5e123f2e15b0e1,0x60df3e12e4ce14df,0x14b104e1551e15ed,0xc3320e9024df923e,0xe18e99e14c06fe14,0xf2e15b0e14c0e100,0xe93e12e4c4e1801d,0x24b20e12e2551e15,0x4dff0f224b114b20,0x1c63df4420ef0fa2,0x10211470df20e155,0x121ac2df11b24df1,0x1523df212304df12,0x4df45ef0f4b4b21e,0xe511592df2040432,0xe4724df41414111,0x1df1c24df14c02df,0x55824df15ef0f1b5,0x21e102200113a1df,0xf00734df02e2004b,0xf3df14e2b1e0470d,0xdf101211e2df0e1c,0xe12b1723df200504,0x2004b21e1f0f22b0,0xe04134df4000e7b,0x410111e511882df2,0x4d02df0e4534df40,0x2e01c51df1834df1,0x4a1df50634df1155,0xa3e3c2e300a0030,0x9f4dfbbf34df0e0a,0x3304b0a50df0bbbb,0xe03e3c330a030e3c,0xe83bc2df3b34df30,0x23df3cb13df2e3c1,0x1a324df124df1e38,0xdf00332dfa18e1df,0x1df5a330e4b3ea50,0xe3c0ea50df033590,0xdf2e03f5fd34df33,0x220222e3c30ea50,0x44df02e20e3c21e3,0x52f0bbbbaf4dfbb0,0x3c303201e24e2b4e,0x21212524df21e32e,0x3c000e7b200032df,0xe52f03350b52335e,0x26e52f2e02d9f236,0x5e21e0cf4df0ae,0xe24e2b7e00e12b2,0xe4f500944df17e0,0x10221e10092e24e,0xe0b50df00c44df1e,0x4b211f3f21102011,0x21cc2df11d44df11,0x923df200704df101,0xf42eb50df22e01e1,0x11722df20e04644d,0xf41eb50df10111e5,0xe14e02df0e4a44d,0xdf50b44df11552e0,0xe04b3df5e01005a1,0x2fedbce0ff4df5,0xfe010e0b50df01e1,0xb9e006f51e05b102,0x29214b224b100de2,0xf854dff3f2e21e10,0x1551d63df4420ef3,0xdf0e1df3df14b4b2,0x212904df121212e2,0x5af17e4df11b23df,0xef3f021e1b50df21,0x22df20404154df45,0x4df41414111e5116,0x3f0e14012df0e455,0x6a1df55654df15ef,0x5df7e01e04f8e01,0x304b02e04f01ee00,0xf6e03dc2df3d54df,0xe4df33c23df0c13d,0x10e0644df034af38,0x5b12e092e01b4e0,0xf0b54df4e053f51e,0xa9fe54df32e0c54d,0x72dfdb1e0100fe03,0x10e05b3df02edb7,0xb6e0eb2e0205df4e,0x6e02e104edb015e2,0x10e2b744df2e2b11,0x5b17e092e01b4e0,0xfe0de2b9e007f51e,0xe24b4bce0405df06,0x347f3ae4df337e01,0x102fe010e0844df0,0xdf239e077f51e05b,0x5df01fe01de02061,0xe10bd2e2b117e050,0xe2b560df2b2b7e02,0xffe010e0944df00c,0x8d1df6d1df6e010,0x12103c1e0705df4e,0xf00ec2df3264df32,0xe0644df4027fbe4d,0xa44df41e0be1df71,0xe0b54df6e0911e0,0x1e044f5005b1001b,0x4e01550e10e01e7b,0x32bf464df3fbf01,0xdf2e07d1df8e031e,0x3164df303cce0805,0xce4df336e036a2df,0xdf0e0544df0337f3,0x4f2e0c54dfae0ae1,0x2ff7f1e05b3000e0,0xf30fbf000e7b1e0b,0xdf5e2be0388f364d,0xb905dfeb201e27c3,0x21e1dbdb1e233ebe,0x22110e2d44df2212,0x4df1eeb0103e1f3f,0x64df3e50e12233d5,0x564dfebeb100e52,0xa05dfce010053e10,0x2e103c0e03e2b5e0,0x44df4e01e2b110e0,0x2b1e05b19e010e0b,0x1e18e00e2b3b1df,0xdf2b20e12e202bce,0x200e201e30e2bb05,0x2b4e1db5e321213e,0x2e500e11e55e31e,0x2b6e26e3223e12e3,0x1e216e20e2bc05df,0xe54df4e2b6e124f1,0x4df221e50e12232b,0xdf2b10100e1022f5,0xdf52b2b1104e1464,0x9f00cb0011055664,0xe06b3df3e0872df0,0x4b4b5e6be0fb1df0,0xe6c44df01fe61e2,0xf4f61e02d602fe09,0x605df0593df0cfe6,0x1ed1f0962dfd42df,0xb0990e0700d1f1e9,0xdf7cb8e3df1e62e1,0x892df792dfcb71a4,0x7e1bfc2df772f3df,0xb0e91e6a6f864df6,0xe11dfbd4df7665e1,0x63e1b92e1b66763f,0xf02e1b2e62e7eaf7,0xf42e04a3df40a62d,0xdf77de3df8e07b3d,0x11d2df774f3dfea2,0x704b771e0fe2df00,0xbaf72b770e07b7b7,0x774e09013e01b0e7,0xb1e7b4f795f312df,0x5005b11e099001b1,0x477447720e0a71df,0xf3df41a40df70704,0xef3df449b2df0e41,0xf0e715e43e2df1e4,0x50e1a40df0e76a4d,0x12df6e73316e8c15,0x4415514e71e6b34,0xe0500106e51e018e,0x40e50e10e01e7b0,0xe12df073e0d64df,0x11e055274df6e54e,0xb21be4df556e0990,0xf674df6b116b2b22,0x9b6b2b01fe3501e3,0x53e10ee3f9bfd4df,0x4ee3f0e13e50e11e,0x1130e1d7f11332e1,0x12e3553311d0f119,0x56b6b776b0e10e30,0xe50508d3df5d76b5,0x70e4df0e7333e576,0xe11e55b14110c0e,0x61df555b5b0e56e7,0xdf556e707e5b0e56,0xdff42df705df0693,0x4b7004be93df0b62,0xf700ca3dfaa3df00,0xe62e1b0990e0cb1d,0xb75a4df7cb9e3df1,0x3f3df2b2df7a2dfc,0xd1df7d74df75f3df,0x67e1b3d2df0d2dfe,0xf6e1b1e6c4f674df,0x6991b0f1df1bee1d,0x7f2fa21dfcd4df76,0x766512df1b9be1b6,0x1b667e7fc1f194df,0x3df47b052df7b4ce,0xf47b45d1df77b72a,0xe7bdb1df77b7da3d,0x9b1e1bd53df0e1b1,0x4df4ee3df47b6b6b,0xf43b2df47e1df46a,0xfd1df4e74df46f3d,0xc2e6b6e1b44d2df4,0x40e4df79b40e93e2,0x2df1b9be1b9b7caf,0x61df4494df79b461,0x62df1e02e1b8e9b8,0xdf05fe03a3df0e0c,0xf2e0308a2df77ae3,0xfa74df95f7e00f2d,0xe7b0e02c095f13,0x1e4df795f0312df0,0x1b1e077731df78f,0x1df1e05b37e02c2e,0xf77119fe0b71dfc7,0xe03f2df2e0309a2d,0xe7b0e02c01e17,0x5b300fe011e50e1,0xdf3de0381dfb5f1e,0xdf447743352df164,0xf78046b1df7072c3,0x31e8ca40df87b74d,0xf433fe3df0e36b6b,0x1e836b2df4c46b2d,0x77c74df774e32e8c,0xf738c412df4a40df,0xa40df04396f42e4d,0xf4a84df7335e8c3e,0x8c35ea40df33681d,0x741452df264df12e,0x990991015c3df447,0x15511e8c0e9d74df,0x7b2df41440f3df0e,0x774e32e8c12e94c4,0x911e511e977e74df,0x981df991314e8c6e,0xe0302fe02e8c17e9,0xf2e03e36e01e6b34,0x5355000e7b00843d,0xd12df2e0c64df035,0x3ce4df3105b0dfe0,0x6b1d1dfa74df6b0e,0x33ee3f9bf84df9b8,0xf9b808fe3a0f304e,0xe30e10ee3f9b294d,0x71f3a84df1e398f0,0x3084df8e3031bae3,0x2df364df330e5b4e,0xdf6b71e4df76b365,0x4e5d094df5d5d353,0x59d3dfad3df3553,0x2e4df730f73dfed5,0xb36e5d6b4b2df6b7,0xa84df5335b03f0e5,0xb394df77a43df535,0x55d5d79b9b4e4df9,0xe5dae5b73f0e5b35,0xf464df173f5b504f,0x92b6b72b76b1752d,0xdf95e5b0e9194df9,0xb73e4df7102e9cd3,0xe5b16e5d6b5b2df6,0x43df1e91315bc6f0,0xe95e4df9494df99c,0xe5dae5b05f1e5b14,0x5df0793df95b104f,0x3df0d62df952df80,0xb02c2c003d1df00a,0xb74dfbe3df1e62e1,0xf67e1bca2df5e1df,0xe1df2e1b6d6ff84d,0x94df61b512df1bf,0x7b893dfce1b6608f,0xdf7b1a3df7ba52df,0xe53df0e1b0e7b4d1,0x3df7b36f7b9b1e1b,0xa2df6e1dfc74dfce,0xbb6f294df9b7e1bd,0x9b1b612df1b0e2c9,0x1df18f4e4df394df,0x14b2e12e1b7e9b93,0xb694dfeb0b1e102e,0xe13f63df330b0ee,0xe107e5e23df07fe5,0x100e1a64df10eeb0,0x9e1074df7e120f4e,0x511fe2b551e15eeb,0x7e2b5e5f23df00fe,0x2b7e5174dfce5050,0x2e51e10ecd4e59e,0xe02a0df00794df0e,0x33df05fe50ecd11,0x64df5001b0e505e5,0x7e5274dfce500e5d,0x4e1550ecd1e52e0,0x94dfe70df22e1551,0x1e114fe30ee70df8,0xbfe32e1de301155,0x94df9902e34b31e9,0x4e31b7e39ce30e9c,0xe39e91b393e32edb,0xdf2e35b33100fe92,0x4b02e90a01de3771,0xe2ce94df3e2c004b,0xf74e150104b004b1,0xbe2dfae2df17aa4d,0x11e05e2c1e16e2c1,0x111e51100fe95e2c,0x3e110fe06e2c2e0,0x4df012e0ee2df2e,0x12e01b0901e12e0a,0x1e9d8f2e9018e0,0x1e05b1001e92e01b,0xf62df04fe0971df5,0x3df06fe08b3df0e0,0xdf2e0105d2df777f,0x1b01b2e2b7e01f2,0x92e01b8e2b8e012e,0xd71df51e05b17e0,0x7fe1de03e104fe,0xdf11e05b1ce0ae10,0x2df2e01de00e15b1,0xcb2e2ce03e90e007,0xe92e67e04f2df2e0,0x60cf61e02d12fe60,0x41e91fcf564df1de,0x3a4df99044b7074b,0x511e8cac3df8c0e9,0x4c43e8c113e93115,0x3df2e8c1e818b2df,0x5e8c1e1233df8cd1,0xbf3e912e8c2e7311,0x16e91b94a4df1e95,0x4df18c15e9111e51,0x2024b6e20e8c332a,0xdf875a4df72024b,0x3df3115518c332a4,0xdf4c24e2df1311ff,0x21e12e8c121219b2,0x112e8c2e73114e8c,0xdf20416bf13e4df,0x7111e5115e8c2ea4,0xdf6e12e8c115511e,0x79a4df70b02e16c3,0xfe11e8c1e1c90df8,0xe1012e8cbe18c05,0x5e8c2a4df8c9e11b,0x905df225111e71e1,0x992024b3e2172df2,0x73df77ec3df20e90,0xe9cb20e0b2773df0,0xdf3b2723b9e40df3,0x91e0b333df272c04,0xf9948f5e9d74df5e,0x3a4df99200e90a4d,0xa81df992699200e9,0xdf0b0b8b70b1e799,0xf6e177a1df8b79a4,0xeecac4dfecec653d,0x6f5e5b114b100e10,0xc5e10e5b05fe15b4,0x4df5b15b5b7e1ece,0x5b1beec5e15e5bf7,0x5b8a1df5b5b6e15e,0xb41140e3de4df31,0x302e34b1e8bc4df8,0x315b5b01fe3a2f5e,0x8a64df2e86e32edb,0xe81e32b4df5e312e,0xb319f8e31e5b102f,0xb4df3e2b2e510fe2,0xb3af7e5b2b2b12b8,0x2b4b1df2b13e2b05,0xfe2b5bc7f7e5b2b,0xa1df4e5b1e05e5b0,0x11e02e510fe05ba,0x2e01e33e0df2df2e,0x1e53e012e0d64df,0xdf7e5b01e5b103fe,0x84e1ee4df115bba1,0xe1e3f89bcc4df9b,0xf31be5b03fe34b10,0x84df3be15e3433d,0xe5bde3011b2e16e3,0x664df1359f336e11,0x99753df2e91e52df,0x74b9c3df0e9dc4df,0x115e5b0063df4b70,0xdf7111e9fd2df0e9,0x1003dfff2df179b4,0xb6af6e5bd04df5b1,0x31e914e5b11be5d5,0xb431df3e5b106fe9,0xf0e2b6e15b49f7e5,0xb0b2b0b92b2bec4d,0x15510110e50e12b2,0x84df01fe1633dfbe,0x10e51e1de900fe11,0xfc4df998e1055101,0x55101e11e54e30e9,0xffe95e32e10ffe3,0xf99853df6e101fe3,0x110e55e5b0e91d4d,0xecde10e5bde15510,0x1e10dfeec00fe15e,0xb2d4df2b2b4e52b5,0xebd2b2b330b0c2b2,0xdf5e56e10ebd0e50,0xfe5384df01fe5933,0x4df0e50ebdee0c00,0xc0b5e10e502e5ea,0x3df330b0e0c3d4df,0x2e14b111e511317,0x4df03fe1b33dfae1,0x51103fe0c02fe158,0x1e102e10b4df111e,0xf80b1e50e3fe4df3,0x34b0e51e34e85d4d,0xbe57e81b0efe302e,0xfe30efe2b330dfe8,0x2fe2b7e16e32e10a,0x3dfae50efe2bae30,0xfe5784df01fe5c3,0x502b2b0e502fe2b0,0x5bae50efe2b1e00e,0xfe2b7e56e5bce52e,0x2b4e12b1109e5b02,0x5e3eb2b2b6d4df2b,0xe10bfe35510110e5,0xfe31e58e37e16e32,0x2b7d4df0e2b6e500,0xcd2b2b0b2b0b0c2b,0xf5e56e10ecd0e50e,0xe5984df01fe5d33d,0xdf0e50ecdee0c00f,0x50efe00e502e54b4,0xdfe09e52e0ee50ae,0xeb8d4dfeb25e1550,0xe10dfe355108e30e,0xfe31e58e37e16e32,0xebeb4e10f4df1100,0x55108e30eebad4df,0x16e32e15e5b08fe3,0xfe000fe31e58e37e,0x9e52e09e50ae507,0xdf6e5560df550dfe,0xe0ccd4df0c0c953,0x5bce502e54b55e5b,0xde5b8e55e5dbe52e,0xe90edb10e504fe5d,0x33bc3df0e9dd4df3,0xfaedb0e1553273df,0xb84df2e91edbe33d,0x771df33ca4df1de9,0x3df1f52df764df13,0xf20f20f553df11ea,0xfbcc3df0e20fed4d,0xdf114d3df373dffb,0x4df10e20f2e1e73,0x1143df023dffbfbe,0x84df574df1e20f1e,0x20f1e1712df1fb1e,0x3f11fa4df1b4df5e,0xb0e6554b64b65fb2,0xe56e1b2e55e690e1,0x12e1b6e61e57e1b1,0xe1b90e1b3e914b7b,0x1b1e16e1b3e15511,0x4b7b4b2e1b19e97e,0xe1b0e7b4b7b4b7b,0x7a4dfcb1ecc1e1b9,0xfcb6e1bcb8d2dfcb,0xdf9b7e1b9bcb0c4d,0xb12e1b7e9b7bf1c4,0x90e1b0e7b114b2ed,0xe16e1b3e15511e1b,0x7b4bbe1b1e17e1b1,0xe1b0e7b994b7b4b,0x998f3df1ecc1e1b9,0x3c4df9b7e1bad2df,0x98bf99b7e1b9b7af,0x4b04b04b04bbe1b,0x3df1e61e090e1b0e,0xd2df0e1df8a4df9f,0xb657f4c4df67e1bb,0xb7e6b8f5c4df67e1,0xdfa05df0993df2e1,0xf00b3df0272df162,0xf2e1b2e62c2c00c5,0xd2df89f9a4dfaf3d,0xd67e1b0e2d61e1bc,0xdf1e01b2dce1b0e2,0x6e02e6c5e6de0472,0x7e0943df2e0cb2e6,0xffe092e6794df2e6,0xf05dfb05df622660,0xebeb61e262572df2,0xe6873df0e6fc3df2,0x3b1e2664b2664b21,0x3df266114df3b266,0x64df2e6cb0e2d644,0x62f84df674df2668,0x2dc8f0e2d6912df2,0xe692c0f292894df2,0xe690f2668c4df3b5,0xc4df3b2dccf0e2d0,0xf220ecb6691f266c,0x2260e2672df2c05d,0x3df0e60d3df29966,0xe9dd3df94b21e697,0xe2df2e9083df902,0xf266214df3b2663b,0xb22d33f0e2d6543d,0x7261e9d43df1e92c,0x64e960e90e7194df,0xd60992079c4df75e,0x7dc4df72d3cf0e2,0x3df0edb192d90992,0x1beb0e1b0e7b111b,0xb1e18e1b3e15511e,0xba93dfbe1b1e17e1,0x97b2b3df7b262df7,0xe1bf53df0e1b0e7b,0xd2df99bf3df1ecc1,0xb8affd4df9b7e1be,0xbf5e4df99b9e1b9,0x5df8e2bbe1b958f,0xfbe2b14e2b35e2bf,0xf6e2b5b1be2b8e4d,0x12df131ce4dfbe4d,0x2b1e12b56f0e2b1a,0x2ee4df12b0b1dfde,0x82df0edb2b1172f2,0x1d05df1104f9edb5,0xdf0e0104f4dfdbdb,0x5f4df11e0eb007f4,0xe04febeb100f6f50,0x2e04f11552e01e13,0x4faedb772df1edb1,0x4dfdbdb1e05df110,0xeb00305df0e010bf,0x17f50105df11e0,0x2e01e13e04febeb1,0xdf9d09f2e04f1155,0xe2dfcb905dfcb872,0xf6f2df003f4dfcb5,0x3df008f4dfcb7f2d,0x5dfb05df6743df64,0xdf6cf4df6e1fcbf0,0xf090099f99f669e1,0x5df6422df0e0005d,0xf66605df6aaf6650,0x66805df705dfde1d,0xc05df6c12dfb12df,0x1df66a05df7e64bf,0x62b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 434 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w44,w1,w2,w4,w5,w0,w3],[w16,w1,w2,w4,w5,w0,w3],[w11,w1,w2,w4,w5,w0,w3],[w15,w1,w2,w4,w5,w0],[w15,w1,w2,w4,w5,w0,w3],[w47,w1,w2,w4,w5,w0,w3],[w57,w1,w2,w4,w5,w0,w3],[w19,w1,w2,w4,w5,w0,w3],[w19,w1,w2,w5,w0,w3],[w9,w1,w2,w4,w5,w0,w3],[w13,w1,w2,w4,w5,w0,w3],[w8,w1,w2,w4,w5,w0,w3],[w8,w1,w4,w5,w0,w3],[w85,w1,w2,w4,w5,w0,w3],[w29,w1,w2,w4,w5,w0,w3],[w17,w1,w2,w4,w5,w0,w3],[w49,w1,w2,w4,w5,w0,w3],[w21,w1,w2,w4,w5,w0,w3],[w40,w1,w2,w4,w5,w0,w3],[w1,w35,w2,w4,w5,w0,w3],[w1,w12,w2,w4,w5,w0,w3],[w1,w12,w4,w5,w0,w3],[w1,w2,w10,w4,w5,w0,w3],[w1,w2,w6,w4,w5,w0,w3],[w1,w2,w6,w5,w0,w3],[w1,w2,w4,w70,w5,w0,w3],[w1,w2,w4,w32,w5,w0,w3],[w1,w2,w4,w5,w34,w0],[w1,w2,w4,w5,w0,w3,w76],[w1,w2,w4,w5,w0,w3,w22],[w1,w2,w4,w5,w0,w3,w23],[w1,w2,w4,w7,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 434) (nx := stop_x_8) (decHints stop_P 2503 [0xf5112df5db50e5b,0x2df5959580f5db51,0x162df1b34f2b95c3,0xc0f50e750df2b1b5,0xa1f2bb42df2b1e5b,0xe2b554b54b2b5dc,0x2b4b750df2b2b43f,0xdc2ba1f55b2b2b4b,0x91f50e750df2e5dc,0xedc5b31f21f5b5b,0xdf750df52bdc90f,0x561f55b5b9f72f75,0x5e750dfdc41f0edc,0xdbdb1dc51f0edc2b,0x3edb1f1df0edb69f,0x5b7eeb1b32df1919,0xdb1dcdb3a42df30e,0xb92f1112f0edb84f,0xf3322f0eebe9febe,0xb2e1dc90f0edc3b1,0x1eeb5b3edb74f5ed,0x2f1102f13146f36f,0x1f0edc15eebdc11a,0x1f55f1df180f5dcf,0xd1fbf1db10f1df18,0xb51b1955b5b1db1f,0x2df10e5b1d2f5911,0x3f1c2fb6f199194,0x60df9c4fa6f133f1,0x5bc6f0e160df57f1,0xdc41f0edc5b13f5b,0x160df1e2f118af11,0x1afa4f5b5bd6f10e,0x60df99dc117af15b,0x66f15b16af3af1e1,0x1552eec5b0e915b1,0xf5bd0fdc82f0edc1,0xdf5b60f5b67f5b71,0xb1b1b2c5bed5b7e0,0xe1ff6f06fdcdc5b5,0x1df37f77f53f2af,0x70df2c1b97f1b2c8,0x3f24fd4f07f1eac2,0xb2c3eac2c1b1b2c2,0x5b3c0f57eac2c1b1,0x5b5b3db0e5bb0f5b,0x390e5bd2f0e5ba0f,0xf35e5b0e1b395b5b,0x1df55e6f3501df17,0xdf0c1b54f1b0c90,0x5b51f5b75f4e5b27,0xf6e5b0c1b1b2e55b,0x1b50c5b5bf1f5b87,0xb82f5b411df6e5b5,0xb1edc32e270df6e5,0x312df991d1f991e5,0xe9262df4e91db0e9,0x42df90e2c9919d2,0xdf15b0e9f42df0e9,0xf0e9f7f2e914be11,0x51f4f2c2c4b0e9da,0xf2c2caaf10e93e15,0xe963f2e91e1b2f44,0x991137f55021df1d,0xb997e1df0e96f1df,0xf32df9911b9e90ed,0x1e9f52df052df1e9,0x21df3e90edb1dc5b,0x155315f3368f0e9a,0xbf1edb12e9db1e91,0xde9821df2e91edb1,0x1df991324f3388f1,0x2df0e95e1df0e98f,0xf991acae9db0e951,0x5f45f15b0e9152d,0x25f99baf2e9f2f91,0x196f115511eac0e9,0xe12eac11e908f1e9,0x5b12eac42fac7e91,0xf92eac17e966f991,0xf9a31df9caf9731d,0xf9ac42fac1e9931d,0x1dfa3f431df5b935,0xdf91b16f1b918f03,0xb61fb3f5b1eacd70,0x1df5b3eac91b1b95,0x70df91e1b5b02f14,0x1f14f0edb3eac0ed,0xb9951df55f4b99fc,0xe9d612df451df94,0x4b3e9d362df9d2bf,0xb812dfc9f1e3c83f,0x10f4b252dff5f5b4,0xdbc1f14fdbdbbdbd,0xb9bf4ba7f4bdb93f,0xb1e9db4f9deaf9d4,0xd4bd9f4be8f1e3c4,0xbdbb7fdbb51dfdbb,0x38f65f3c3c62f1ee,0xd3f1e9dbddba9fdb,0xd031df05f3c3c85f,0xd5e9dbdc2f061dfb,0xe1f501df3cc51dfb,0x6faf1df155f86f3c,0xeb19913d1df1c3f2,0xd8f7bf2ee40df11e,0xf15b1412df10e4c1,0xd1062df352dfc71d,0x71df1dc5b771df1f,0xdf948f1156f1b7f8,0xf0ee40dfd71dfe40,0xdb1155158f4c4c4b,0x671df1eeb99db991,0x1e91e16bf5bf4c4c,0x8f14c9a71df971df,0xe40df1e2f1a5f110,0xdf123f55b71df15e,0xf3bfcf1df383fa41,0x8bf1b1b32d1df301,0xb302df399af93d8f,0x5b31eeb30e1b3ebe,0xdf35b3a0f3452df3,0x8f65f491df5cf681,0x81df881df381df33,0xb391df1b8b5f44ff,0x91df31eacd50df81,0xdf7cfb81df3321f1,0x2c36bf5bf1bf3791,0xc9cfacdb33ed50df,0x74f3a91df35b32ea,0xbf33eac81b1b85b3,0x30ed50df2e83a4fa,0xf64fa81df28f2eac,0x1dfe4f6cfb8f781d,0xc9cfac2c1b1b2cc8,0x1df5b70f891df5ba,0xb2c0cfb2f691df98,0xcd50df2c1bc91df1,0xc5b31f991df5b1ea,0x1df5b3eac2c1b1b2,0xdf5b1e1b5b1afb9,0xb199fdb03eac0ed5,0xeeb19f1df19092ed,0xedbbf1dfdbdb01b7,0xedb15b0edb552df0,0xdf0e0108cfdb93f1,0x3e15011e0eb004a1,0x1dfdbdb381df5edb,0xa1dfebeb100edb5a,0x1e118f1002a1df1,0x2af303a1df11552e,0x12df1b1dfdb09903,0xf59fdbba1dfc3f07,0x2e260df090d1f49,0x7f1df01b01b019f,0x2b81f2b652df2b5b,0xf59f09bf0aa1df5b,0x6b1df099f7f99049,0xcf1e2b1e0260df00,0xcf0e260df948f99c,0x2b0cfb5f000b1df3,0xf0e92b2b92f5b1df,0xbbaf9093b1df2b1d,0x99c4fa6f7b1df92,0x1df04b1df1e2b1e,0xfdb01b1b00801df9,0x1df01f0912df0c1d,0x9091c1df19f0dbbb,0xe1b0906e1dfdb1df,0xdf2b5b0acc5f0900,0xb1df5b2bb0f2b752,0xf4f0cb1df0e8f0a,0x1b6c1df1b5c1df0e,0xeac0c5f0890df01b,0xf2c1dffb1df1e2b1,0x3eac01b1b2b58f15,0x1b2b2bb1f3c1df2b,0x3f4c1df2b3eac01b,0x2eac1e2b1e02b2b1,0xf19192edb19ddbdb,0xeb462df1eeb1bc1d,0xdbdb11bdbdb19d2e,0xdb852df0edbcc1df,0xb2edb1d1dfdb5b0e,0xd1dfeb4baa1df114,0x53ab1df334b0eeb0,0xedb681df5edb3e15,0x1ec1dfdc1df1eeb1,0xf15eeb1e1431df13,0xb4b0e9306f33fc1d,0x55f4bd12dfad1dfd,0xdf49f59fdb6a1df,0xfd1f2e1dfd1f9926,0x6d1df4b3ed1f562d,0x4bac1df9c1df1e3d,0xf4b952dffd1df5b,0xcf4bbd1df4bcdcd8,0x49f59f0e94e1df98,0x4b0ed1f3e1dfd1f9,0xe1df4bcb1df3d3d,0xf956f997d1dfcd4b,0x3d3decf8d1df0ed1,0xf89fcd981df881df,0xd1dfcd1df1e9cd12,0x9903f9cdf2f93d9d,0x6f3ded1dfcd4ed1f,0xdb4b1b1b03d53fe,0xf4bdb083f4b022df,0x8b1df094b906d1d,0x1b662df1bde1df09,0xacc5f00e370df01b,0xc0f4ba52df05b5b,0xe04b04b04b04b5b,0x1b1bfe1df1bee1df,0x4bc5f2eac0370df0,0x8fae1df9e1df04b0,0x5b3eac01b1b04bf6,0x1b1b05b22fbe1df,0x5bc6fce1df5b3eac,0xb13eac0e370df2e0,0xedbc7fdbc12dfdbd,0x8feb9ccf117d1df3,0xb1df339e1df0eebf,0xbe40df1edb11553f,0xbf91dfdbdb11b8ee,0xb15b0edbb52df0ed,0xedbb81df8edb0e9d,0x39002dfff1df1e91,0x2df15eeb1e196f1,0x12dfdbdb1307f331,0xb661dfdbf62dfdbf,0xfdb1cf2edb861dfd,0x3cf118d1dfdbdb62,0xeac0eeb502dfebeb,0xdf19192edb115511,0xeebb62df1eeb1081,0x2dfdbdb1acdb39d2,0x2dfdbdb15b0edbc5,0xb0edb671df0edba0,0x19cfacdb30e1b4ee,0xb5b0edbd02dfdbdb,0xc15eeb1e13eac1ee,0xfe62df602dfdb2ea,0xaaf4cfecfdbe7fd7,0x1bf02df1beb0b1df,0x2df5b1eac670dfeb,0xdfdb2cfdb5b91fb0,0xeb1b012df1bdbf71,0xdf5bac9cfac670df,0xceb1b1beb5bdbc02,0xb5bd6fe02df5b3ea,0x3eac0e670df5b1e1,0xbc1f14fdb1d1dfdb,0xe0e11df0bd1df2ed,0xe99f072df99fdbf0,0x14f1e2b00e04f001,0xdfdb422dfdbc1f9d,0xcf001cf1eebdb871,0x2df622df2b491df5,0xdfa12df2b84fdbd6,0x90c3f0998f92bb12,0x4f0e12df02e99f0,0xc5b122df2b01f00e,0xf0af4e0df2bfcf0d,0x22df0e99f05b2bf9,0x2ba3f45f00322df2,0xb1e02b2bb6f722df,0xf6f17f0522df1e2,0x1dfd3f222dfdc1df,0xfbbf6d1df4d1df1a,0xdf421df221df242d,0xdd1dfcd1df19f7a1,0x1df2b1df63f9ebf9,0xdf91bf22df1b93b,0x72fc22df5b1eac35,0x42dfcbfdbdf1df5b,0xf1dfd8fc8fdb78f6,0x1df9432df9002dff,0xb1b9a71df971df82,0x5b36f39f5b3eac91,0x2df1b032df1b991e,0xe90e350df91b1bc6,0xfe52dfe22df5b5b0,0x50df2c95b5bd2f94,0xb5b42fac93eac3e3,0x5b96af3af832df95,0x3eac0e350df91e1b,0x1df85f322dfec1df,0xffaf132df5d1df2a,0xc1b932df1b2c8a1d,0x32df5b1eac350df2,0x332dfef1df5bb9f5,0x2c1b1b2c0bfc21df,0x5b46f632df5b3eac,0xdf2c1ba32df1b2c,0x732df5bac42fac35,0x350df5b1e1b5b76f,0x1df90a7f013eac0e,0x2df0e9260df3e94e,0xdb3e15011e00e944,0x4cf11e9181df1e90,0x92e1691dff81df00,0xdf7e933f5e9ebf4e,0xdc5b0e901b0e9142,0xdf17e95af4af0e90,0xf422df1077f50342,0x2e98e1df2e91b51d,0xf0e9842df999b1df,0x5512c1df8c8cae1d,0x12e9e40df3e9db11,0x91df7cf8c8ca02df,0xf5e9432df4e92e17,0x11b0e9542df7e98a,0xdf17e947f9915b99,0xdffc1df1d4f55742,0x1df3a1dfc51df522,0xb1df021df342dfed,0xdf2c1b762df1b2c4,0x102df1eac1edc790,0xb2cb71df88f742df,0xb2c3eac1edc2c1b1,0xedc3eac1edc2c1b1,0xd9f05acdc5b1e1b1,0x9f0e0500e1df0,0x1f0edc2b1e0850df,0x50e850df2e52edca,0x91df191df00b02df,0xdf5db0fcf0db2e59,0xf850df850df50d91,0x5b3f500532dfc22d,0x9581f095d32df2e,0xf0edc2b8e850df2e,0xf01b0c42df0dc75,0x622df1a1fdc51b0b,0x9f5a1df1a9fd62df,0xf940dfeb5b1df118,0xbe1df0e940df962d,0x5dcf115533c1df33,0x2e17c1df110f5fcf,0x91df0e3d02df1eeb,0xdf1e5b1db0edc3a,0xf131632df39f1e94,0xf1dc7af0edc1141d,0x940df91fd191e32d,0x2df1dc87f0edc1de,0xbdb11b3a0f31b3d4,0x2e91061df722df1d,0xf0e9a62df997b1df,0x55b4c1df5b5bce1d,0x8c1df2e93f1df915,0xbe02df11e9a5f2e9,0xedc5bb91dfabf5b5,0x1df1e91db1dca2f0,0x95b3e9832df4e9e9,0xdc411df0edc105fe,0xf9dc11b2e9e42df9,0xfeaf072dfdbf0d1d,0x42df3e1df4a1dfb4,0x1df0e9d6b1dfdaf4,0x5c1df1b1bfe1dfee,0xf2d43f09f2d6c1df,0x71dfa21df842dff8,0xf281df1b1b402dfd,0x1df1b1bf02df502d,0x9f962df2dc91df39,0xf73f1b1b922df2de,0x25f1b1b932dff22d,0xb2d57fa62df2d16f,0xdf2d1b27f1b2d1e1,0x1b97f54f1b762]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 32 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w2,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 32) (nx := stop_x_9) (decHints stop_P 60 [0xf31f41f80f34f21f,0xf650df9d51fa0ff1,0xacac91f0e650df22,0xf72fdced92fdc61f,0xe650df9dd0f81f02,0xfc0facaca1fb9f0,0xdf9ddc10fb1fdc9,0x1facac67f43f0e65,0xf9ddcfd12fdcb0f7,0x70fac74fdc4e650d,0xac60f]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1229763807435489194
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 19) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128047__k13

theorem PEqualNP.Outside.V_meta_128047__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229763807435489194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229763807435489194 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128047__k13.upper, PEqualNP.Outside.V_meta_128047__k13.lower⟩

import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128051__k13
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
def w0 : Nat := 0xff00ff00ff00ff00
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xffffffff00000000
def w3 : Nat := 0xaaaaaaaaaaaaaaaa
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0xcccccccc00000000
def w7 : Nat := 0xcccc0000cccc0000
def w8 : Nat := 0xeeeeaaaaeeeeaaaa
def w9 : Nat := 0xffffffffaaaaaaaa
def w10 : Nat := 0x5555555500000000
def w11 : Nat := 0x3333ffff00000000
def w12 : Nat := 0xffffff00ffffff00
def w13 : Nat := 0xcccc0000cccc
def w14 : Nat := 0xff00ff00000000
def w15 : Nat := 0xcccccccc
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0xffffffffcccc0000
def w18 : Nat := 0xffccff00ffccff00
def w19 : Nat := 0xcccccccccccc0000
def w20 : Nat := 0xc0c0c0c0c0c0c0c0
def w21 : Nat := 0xcccc00000000
def w22 : Nat := 0xf0f0f0f000000000
def w23 : Nat := 0xffffffffeeeeaaaa
def w24 : Nat := 0x30303030f0f0f0f0
def w25 : Nat := 0xffccffccff00ff00
def w26 : Nat := 0xeeeeeeeeaaaaaaaa
def w27 : Nat := 0xffff00000000
def w28 : Nat := 0x4444444444444444
def w29 : Nat := 0xcccc8888cccc8888
def w30 : Nat := 0xffffffffff00ff00
def w31 : Nat := 0xffaaffaaffaaffaa
def w32 : Nat := 0xcc00cc00000000
def w33 : Nat := 0xffffffffffff0000
def w34 : Nat := 0xffffaaaaaaaaaaaa
def w35 : Nat := 0xf0a0f0a0f0a0f0a0
def w36 : Nat := 0x1111555500000000
def w37 : Nat := 0xeeeeaaaa
def w38 : Nat := 0x4444444400000000
def w39 : Nat := 0xf0f0f0f0
def w40 : Nat := 0x5050505050505050
def w41 : Nat := 0xcccccc00cccccc00
def w42 : Nat := 0xcccccccc88888888
def w43 : Nat := 0xccccc0c000000000
def w44 : Nat := 0xee00aa00ee00aa
def w45 : Nat := 0xfcfcf0f0fcfcf0f0
def w46 : Nat := 0xffff000000000000
def w47 : Nat := 0xfff0fff0fff0fff0
def w48 : Nat := 0xfffff0f0fffff0f0
def w49 : Nat := 0xc0c0c0c000000000
def w50 : Nat := 0xffffccccffff0000
def w51 : Nat := 0xcccccccccc00cc00
def w52 : Nat := 0xcccc888800000000
def w53 : Nat := 0xf0f0f0f0f000f000
def w54 : Nat := 0xff55ff55ff00ff00
def w55 : Nat := 0xccccc0c0cccc0000
def w56 : Nat := 0xf0f00000f0f0
def w57 : Nat := 0xcc00cc00cccccccc
def w58 : Nat := 0xccccc0c0ccccc0c0
def w59 : Nat := 0xe0e0a0a0e0e0a0a0
def w60 : Nat := 0x88888888cccccccc
def w61 : Nat := 0xff00ff00aa00aa
def w62 : Nat := 0xff00ff00fff0fff0
def w63 : Nat := 0xfffff0f000000000
def w64 : Nat := 0xb0b0b0b0f0f0f0f0
def w65 : Nat := 0xcccccccc00004444
def w66 : Nat := 0xf0f0f0f00000000
def w67 : Nat := 0xf0c0f0c0f000f000
def w68 : Nat := 0xdddd5555cccc0000
def w69 : Nat := 0xeeeeaaaa00000000
def w70 : Nat := 0xffe0ffa0ffe0ffa0
def w71 : Nat := 0xf000f000f000f0
def w72 : Nat := 0xffff0000
def w73 : Nat := 0xffffaaaa00000000
def w74 : Nat := 0xf0f0f0f0f000f00
def w75 : Nat := 0xffffaaaa
def w76 : Nat := 0xff00aa00ff00aa
def w77 : Nat := 0x3300ff00000000
def w78 : Nat := 0xff30ff30fff0fff0
def w79 : Nat := 0xfcfcf0f000000000
def w80 : Nat := 0xf000f000f000f00
def w81 : Nat := 0xcccc0000cccccccc
def w82 : Nat := 0xfffff0f0ffff0000
def w83 : Nat := 0xfcfcf0f0cccc0000
def w84 : Nat := 0xf0c0f0c0f000f00
def w85 : Nat := 0x5555555544440000
def w86 : Nat := 0x22222222eeeeaaaa
def w87 : Nat := 0xff000000ff0000
def w88 : Nat := 0xfcfcfcfcf0f0f0f0
def w89 : Nat := 0x2222aaaa2222aaaa
def w90 : Nat := 0xffff5555ffff0000
def w91 : Nat := 0x3333ffff2222aaaa
def w92 : Nat := 0xfffffffff0f0f0f0
def w93 : Nat := 0xff00000000
def w94 : Nat := 0xaaaaaaaaeeeeeeee
def w95 : Nat := 0xf0a0f0a0f0a0f0a
def w96 : Nat := 0x333333ff00000000
def w97 : Nat := 0xcccccc88cccccc88
def w98 : Nat := 0x33332222ffffaaaa
def w99 : Nat := 0xf000f000f000f000
def w100 : Nat := 0x555500000000
def w101 : Nat := 0xffff00ffffff0000
def w102 : Nat := 0x55005500000000
def w103 : Nat := 0xffffff0000000000
def w104 : Nat := 0xcccccccc0c0c0c0c
def w105 : Nat := 0xffaaffaa00000000
def w106 : Nat := 0xf0f0f0ff0f0f0f0
def w107 : Nat := 0xff44ff44ff00ff00
def w108 : Nat := 0xcc00cc00cc00cc
def w109 : Nat := 0xcc00cc00cc00cc00
def w110 : Nat := 0xfafafafafafafafa
def w111 : Nat := 0xffaaffaaaaaaaaaa
def w112 : Nat := 0xafafafafaaaaaaaa
def w113 : Nat := 0xc0c0c0c00000000
def w114 : Nat := 0xffff0000aaaa
def w115 : Nat := 0xcc88cc88cc88cc88
def w116 : Nat := 0xccff00ffcccc0000
def w117 : Nat := 0x33333030fffff0f0
def w118 : Nat := 0xff00ff00cc0000
def w119 : Nat := 0xff11ff5500000000
def w120 : Nat := 0xff000000ff00
def w121 : Nat := 0xff00ff0000000000
def w122 : Nat := 0xff00ffffff00ff00
def w123 : Nat := 0xaaaaffffaaaaaaaa
def w124 : Nat := 0xaaffaaffaaaaaaaa
def w125 : Nat := 0xff00ff00ffccffcc
def w126 : Nat := 0x33ff33ff00000000
def w127 : Nat := 0xffaa0000ffaa
def w128 : Nat := 0xcccccccccccc8888
def w129 : Nat := 0xcccc00cccccc0000
def w130 : Nat := 0xcc88cc8800000000
def w131 : Nat := 0xf4f4f4f4f0f0f0f0
def w132 : Nat := 0x3030f0f000000000
def w133 : Nat := 0xcc00cc00cc44cc44
def w134 : Nat := 0xff000000ff000000
def w135 : Nat := 0xf0f00000f0f00000
def w136 : Nat := 0xff00ff00ff0000
def w137 : Nat := 0x5555555555550000
def w138 : Nat := 0xffff0000ff00
def w139 : Nat := 0xffffff00ffff0000
def w140 : Nat := 0xf000f0f0f000f0f0
def w141 : Nat := 0xffff00ff00000000
def w142 : Nat := 0xffffffaaffffffaa
def w143 : Nat := 0xc0c0c0c0cccccccc
def w144 : Nat := 0xffff0000fffff0f0
def w145 : Nat := 0xff00ff000f000f00
def w146 : Nat := 0xc0c00000c0c0
def w147 : Nat := 0xfff0ff00fff0ff00
def w148 : Nat := 0xffffffff0f000f00
def w149 : Nat := 0x444400004444
def w150 : Nat := 0x3030f0f03030f0f0
def w151 : Nat := 0xcccccccccccccc00
def w152 : Nat := 0xc0ccccccccc
def w153 : Nat := 0xfffff0f033333030
def w154 : Nat := 0xff00ffccff00ff00
def w155 : Nat := 0xffcc0000ff00
def w156 : Nat := 0xffff3030fffff0f0
def w157 : Nat := 0xf0f0b0b0f0f0b0b0
def w158 : Nat := 0xbbbbffffaaaaaaaa
def w159 : Nat := 0x1f1f5f5f00000000
def w160 : Nat := 0x8888888888888888
def w161 : Nat := 0x5555000055550000
def w162 : Nat := 0xaaaaaaaaffffaaaa
def w163 : Nat := 0x5555555555005500
def w164 : Nat := 0xff0000ffff0000
def w165 : Nat := 0xc0c0c0ccccccccc
def w166 : Nat := 0x5050505000000000
def w167 : Nat := 0xffff0f0f00000000
def w168 : Nat := 0xcccc0c0ccccc0c0c
def w169 : Nat := 0xf00ff000f00ff00
def w170 : Nat := 0xaaaa0000ffff0000
def w171 : Nat := 0xa0a0a0a0f0f0f0f0
def w172 : Nat := 0xf0f0f0f0a0a0a0a0
def w173 : Nat := 0x4444444444440000
def w174 : Nat := 0xeeeeeeeeeeeeaaaa
def w175 : Nat := 0xf0a0f0a0f0f0f0f0
def w176 : Nat := 0xcc88cc88cccccccc
def w177 : Nat := 0x3333ffff3300ff00
def w178 : Nat := 0xcccc0000fcfcf0f0
def w179 : Nat := 0xffffc0c0ffff0000
def w180 : Nat := 0xee00ee00aa00aa
def w181 : Nat := 0xffffbbbb00000000
def w182 : Nat := 0xffeeffaaffeeffaa
def w183 : Nat := 0xcc44cc44cc00cc00
def w184 : Nat := 0xffa0ffa0fff0fff0
def w185 : Nat := 0xee00aa00eeeeaaaa
def w186 : Nat := 0x333333ff222222aa
def w187 : Nat := 0x3300ffcc3300ff00
def w188 : Nat := 0xfcfc3030fcfcf0f0
def w189 : Nat := 0x3c3c3c3cf0f0f0f0
def w190 : Nat := 0xff00ff00ee00aa
def w191 : Nat := 0x33337777eeeeaaaa

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1446803456761533460
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s1_s_0
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [0x1e0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2025524839466146844
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s2_s_0
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [0x1e0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 265716432525853616
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(1229782938247303441,3,[2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s3_s_0
  · exact s3_s_1
  · exact s3_s_2
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[4,5,7,8,9],[0,1,2,3,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 3 3 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,2,0,3,5,4,6]]
def s3_d_3 : List (List Nat) := [[w71,w80,w3,w4],[0x3330333033303330,w3,w1,w0],[w3,w1,0xfcccfcccfcccfccc,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w71,w3,w4,w1,w0],[w80,w3,w4,w1,w0],[w3,w4,w99,w1,w0],[w3,w4,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 14 [0x52012410310301]) s3_cfg (s3_l_3) s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 4 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 4) (nx := s3_x_4) (decHints s3_P 10 [0x53647e22e08e2]) s3_cfg (s3_l_4) s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 8680820740569200760
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x2e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1302123111085380114
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,4],[0,2,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6365935209750747224
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x1e0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 6314143023749945248
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3472328296227680304,3,[0,3],false) := mkSlice (w := 4) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(3472328296227680304,3,[0,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[5,7,8,9,10,12,14],[0,1,2,3,4,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2]]
def s7_d_5 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 7 [0x1e028e0de1]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 5208492444341520456
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s8_s_0
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6],[0,1,2,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [0x1e0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4936020509293823104
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[7,10,14],[0,1,2,3,4,5,6,8,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 13 - 1) 3 13 (Nat.pow 2 13) (mkRep 13 3) (Nat.pow 2 39 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x7e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 13452457355164826288
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,7,9,11,12,13,15],[0,1,2,3,6,8,10,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 4994362245544643072
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,13,15),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,4,[0,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(18446462603027742720,4,[0,1,2,3],true),(217020518514230019,4,[0,3,4],false),(3674993371882992384,4,[0,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
  · exact s11_s_2
  · exact s11_s_3
  · exact s11_s_4
  · exact s11_s_5
  · exact s11_s_6
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(2,[]),(0,[]),(0,[(0,0,1)]),(1,[]),(3,[]),(4,[]),(5,[]),(0,[(2,2,3)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(3,[(2,2,3)]),(1,[(2,2,3)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[9,11,15,16,17,18,19,22,24,26,30],[0,1,2,3,4,5,6,7,8,10,12,13,14,20,21,23,25,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 13 13 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,5,7,6,8,12,11,3,1,9,10,2,14,4,15,13]]
def s11_d_6 : List (List Nat) := [[w120,w3,w4,w1,w0,w5],[w3,w20,w1,w0,w5],[w3,w4,w1,w134,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 42 [0x440e0321131e01e4,0xfe800fe700336650,0x12122ea03e91e001,0x31e033]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 3 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w3,w4,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 3) (nx := s11_x_6) (decHints s11_P 18 [0x29e2b1b000fe0b,0x4b03b12121]) s11_cfg (s11_l_6) s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 16493559407081481444
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 18322048756327185988
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,6,9,10,11,12,13,14,15],[0,1,3,4,5,7,8])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 13310591802206107832
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 13454709189338774200
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,7,9,11,12,13,15],[0,1,2,6,8,10,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 4485090715960753726
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1e0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 230250044286174002
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s17_s_0
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,4,5,8,9],[0,2,3,6,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0x7e0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 2170205185142300190
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x2e0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1880844493789993498
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s19_s_0
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x1e0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 142428511502205434
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s20_s_0
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,8],[0,2,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x8e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 8825501086245354106
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1e0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 574780672900204538
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(1229782938247303441,3,[2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[1,0,2,3]]
def s22_d_5 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 13 [0x32e21e03e11e05e1,0x1e0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 1 = s22_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 543254994464933770
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(0,0,1)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,4,2,5,1,3,6]]
def s23_d_3 : List (List Nat) := [[0xaa00aa00aa00aa,w160,w1,w0],[w160,w3,0xf8f8f8f8f8f8f8f8,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[0xaa00aa00aa00aa,w3,w4,w1,w0],[w160,w3,w1,w0],[0xaa00aa00aa00aa00,w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 8 [0x120e53001]) s23_cfg (s23_l_3) s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 14 [0x45e021261e41e030,0x1e]) s23_cfg (s23_l_4) s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 2198516449922954
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s24_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
  · exact s24_s_4
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(3,[]),(1,[]),(2,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,7,8,9,10,11,14,15,16,17,18],[0,2,4,5,6,12,13,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 5 5 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3,4]]
def s24_d_7 : List (List Nat) := [[w3,w4,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 18 [0x31e01e21e11e07e1,0x1e05e2434]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
def s24_x_7 := toC16 s24_d_7
theorem s24_n_7 : 1 = s24_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 4029094295736301546
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s25_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s25_B s21_B s21_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,8,9,10,12,13],[0,2,4,11,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 6 [0x1e27e1be0]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 4195730024608447034
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_2 : List (List Nat) := [[w3,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_2 : LevelN true s26_T 2 s26_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 1) rfl rfl (by decide +kernel)
def s26_x_2 := toC16 s26_d_2
theorem s26_n_2 : 1 = s26_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 3 := lowSearch s26_B s26_l_2 (by decide +kernel)

def s27_T : Nat := 3521868648054534368
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s27_s_0
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,6,7,12,13],[0,1,2,3,4,8,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x7e0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 14952178915014135680
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[7,8,9,10,11,14,15],[0,1,2,3,4,5,6,12,13])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w3,w4,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 14973571013249126272
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,2,3,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[7,8,9,10,11,14,15,18,19,22,23,24,25,26,27,30,31],[0,1,2,3,4,5,6,12,13,16,17,20,21,28,29])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 3 3 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[1,2,0,3,4]]
def s29_d_4 : List (List Nat) := [[w13,w3,w4,w1,w0],[w3,w4,w1,w0,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w3,w4,w1,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (decHints s29_P 11 [0x2430e2011010]) s29_cfg (s29_l_4) s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def stop_T : Nat := 3473173063425499306
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,9,13),(3,1,9),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4919131752989213764,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4,5],true) := mkSlice (w := 3) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (5787213827046133840,6,[1,3,4,5],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914689804861440,4,[1,2,3,4],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (57421771435671756,6,[0,2,4,5],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545447116,6,[0,2,3,5],false) := mkSlice (w := 2) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (67555025218437360,6,[0,1,4,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374686483949813760,5,[0,1,2,5],false) := mkSlice (w := 24) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (289360691352306692,4,[3,4,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4629771061636907072,4,[3,4,5],false) := mkSlice (w := 6) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (19140590478557252,3,[4,5],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (150117696964744,3,[2,3,5],true) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1407396358717445,4,[1,4,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (22518341739479120,4,[1,4,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (5764695485306654720,4,[1,4,5],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (361695345157406720,4,[1,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6124895494649937920,4,[1,2,5],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (187647121162240,3,[1,2,3],true) := mkSlice (w := 33) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3377751260921868,4,[0,4,5],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (54044020174749888,4,[0,4,5],false) := mkSlice (w := 6) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (211930866303168,4,[0,3,5],false) := mkSlice (w := 6) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (876173328588,4,[0,2,5],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4222124651642880,4,[0,1,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1030792151280,4,[0,1,5],false) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (67553994426286080,4,[0,1,5],false) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (263882790727680,3,[0,1,5],false) := mkSlice (w := 12) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (17293822573129236480,4,[0,1,5],false) := mkSlice (w := 28) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,8,[1,2,3,4,5],false),(14757395258967641292,8,[0,2,3,4,5],false),(18446744069414584320,6,[0,1,2,3,4],true),(4919131752989213764,6,[2,3,4,5],false),(9838263505978427528,4,[2,3,4,5],true),(5787213827046133840,6,[1,3,4,5],false),(6148914689804861440,4,[1,2,3,4],true),(57421771435671756,6,[0,2,4,5],false),(225176545447116,6,[0,2,3,5],false),(67555025218437360,6,[0,1,4,5],false),(18374686483949813760,5,[0,1,2,5],false),(289360691352306692,4,[3,4,5],false),(4629771061636907072,4,[3,4,5],false),(19140590478557252,3,[4,5],false),(150117696964744,3,[2,3,5],true),(1407396358717445,4,[1,4,5],false),(22518341739479120,4,[1,4,5],false),(5764695485306654720,4,[1,4,5],false),(361695345157406720,4,[1,3,5],false),(6124895494649937920,4,[1,2,5],false),(187647121162240,3,[1,2,3],true),(3377751260921868,4,[0,4,5],false),(54044020174749888,4,[0,4,5],false),(211930866303168,4,[0,3,5],false),(876173328588,4,[0,2,5],false),(4222124651642880,4,[0,1,5],false),(1030792151280,4,[0,1,5],false),(67553994426286080,4,[0,1,5],false),(263882790727680,3,[0,1,5],false),(17293822573129236480,4,[0,1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(11,[]),(20,[]),(18,[]),(8,[]),(26,[]),(17,[]),(25,[]),(23,[]),(12,[]),(21,[]),(10,[]),(3,[]),(7,[]),(9,[]),(19,[]),(16,[]),(5,[]),(2,[]),(29,[]),(24,[]),(22,[]),(4,[]),(14,[]),(15,[]),(28,[]),(27,[]),(7,[(1,0,3)]),(26,[(0,1,2)]),(7,[(2,3,0)]),(6,[]),(15,[(0,0,1)]),(0,[]),(25,[(1,0,2)]),(1,[]),(13,[]),(3,[(0,2,3)]),(0,[(0,3,4)]),(8,[(0,0,3)]),(8,[(2,0,3)]),(17,[(0,0,1)]),(3,[(2,3,2)]),(2,[(1,3,4)]),(0,[(2,3,4)]),(0,[(0,1,2)]),(3,[(2,2,3)]),(3,[(1,2,3)]),(27,[(1,0,2)]),(3,[(1,1,2)]),(3,[(2,3,1)]),(2,[(2,1,4)]),(21,[(1,0,1)]),(3,[(0,1,3)]),(1,[(1,0,2),(2,5,4)]),(1,[(1,0,2),(0,4,5)]),(8,[(1,2,3),(0,1,4)]),(8,[(2,1,3),(1,2,4)]),(15,[(2,0,1)]),(7,[(0,0,3)]),(0,[(0,0,4),(2,3,5)]),(5,[(0,2,3)]),(3,[(2,3,2),(2,2,3)]),(27,[(1,0,1)]),(1,[(1,0,3),(0,1,5)]),(8,[(0,0,1),(2,0,3)]),(8,[(0,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,7,13,15,17,18,19,21,22,23,29,30,31,32,33,34,35,36,37,38,44,45,48,49,52,53,60,61],[0,2,4,6,8,9,10,11,12,14,16,20,24,25,26,27,28,39,40,41,42,43,46,47,50,51,54,55,56,57,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 65 65 (Nat.pow 2 34 - 1) 30 34 (Nat.pow 2 34) (mkRep 34 30) (Nat.pow 2 1020 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,3,8,4,10,7,9,11,5,12,17,6,14,19],[21,15,13,22,16,20,24,26,29,28,18,25,23,35,40,27],[38,41,31,30,33,32,36,71,45,69,74,107,70,75,37,95],[80,66,67,77,82,65,68,78,93,127,146,195,76,79,144,49],[105,147,174,73,81,154,89,94,97,103,134,143,204,401,72,233],[168,88,92,91,96,99,166,104,167,132,148,158,169,170,199,205],[43,297,100,180,207,115,119,126,131,128,226,133,140,159,161,165],[177,224,206,192,345,230,84,87,86,173,83,85,109,98,102,101],[110,113,111,136,138,152,153,179,190,191,162,182,201,202,189,171],[227,228,178,194,90,225,39,315,286,486,397,474,419,44,231,234],[145,186,106,160,114,116,117,118,120,125,172,129,139,151,163,164],[197,198,210,221,235,203,208,218,193,209,223,265,289,334,403,34],[255,271,287,299,302,366,426,473,398,46,42,48,241,156,215,142],[108,112,122,141,130,175,211,219,135,150,157,181,196,200,213,217],[222,188,184,214,242,381,264,267,333,445,266,245,263,274,314,386],[285,288,292,295,504,348,324,349,496,367,547,476,50,239,216,124],[123,176,137,149,155,212,220,236,183,238,240]]
def stop_d_3 : List (List Nat) := [[w21,w191,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w37,w11,w4,w1,w70],[w21,w36,w86,w1,w0],[w21,w52,w1,w0,w23],[w44,w6,w1,w18,w23],[w36,w43,w8,w1,w0],[w24,w43,w8,w0,w2],[w24,w8,w79,w0,w2],[w186,w29,w1,w0,w2],[w191,w7,w6,w1,w0],[w191,w6,w1,w0,w5],[w11,w6,w8,w67,w0],[w11,w6,w8,w1,w78],[w11,w6,w8,w1,w70],[w7,w6,w1,w70,w23],[w43,w8,w1,w0,w23],[0xccccc0c000004040,w8,w1,w0,w2],[w6,w1,w70,w5,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 5 [0xadad4cadad]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 17 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w37,w44,w11,w4,w1,w0],[w37,w44,w4,w1,w18,w2],[w37,w11,w3,w20,w1,w0],[w37,w11,w20,w8,w1,w0],[w37,w11,w4,w59,w1,w0],[w37,w7,w4,w1,w70,w2],[w37,w58,w8,w1,w0,w2],[w37,w4,w1,w70,w5,w2],[w75,w96,w3,w4,w1,w0],[0xcc00000000,w3,w6,w1,w0,w17],[0xcc00000000,w6,w8,w1,w0,w2],[0xcccccc0000,w3,w19,w1,w0,w2],[w93,w6,w8,w1,w0,w2],[0xc0c000000000,w11,w8,w1,w0,w2],[0xc0c0cccc0000,w3,w55,w1,w0,w2],[w21,w36,w6,w8,w1,w0],[w21,w86,w8,w1,w0,w2],[w21,w10,w6,w8,w1,w0],[w21,w85,w3,w6,w1,w0],[w21,w3,w6,w68,w1,w0],[w21,w52,w8,w1,w0,w2],[w21,w29,w6,w1,w0,w9],[w21,w29,w26,w1,w0,w2],[w21,w6,w8,w1,w0,w9],[w21,w6,w8,w1,w0,w23],[0xcccc00004444,w65,w8,w1,w0,w2],[w155,w3,w6,w1,w0,w17],[w155,w6,w8,w1,w0,w2],[w27,w29,w6,w1,w0,w9],[w77,w11,w6,w8,w1,w0],[w77,w3,w6,w1,w0,w17],[w77,w6,w8,w1,w0,w2],[w32,w84,w3,w7,w6,w2],[w32,w11,w6,w8,w1,w0],[w44,w11,w6,w8,w1,w0],[w44,w7,w6,w1,w0,w9],[w44,w7,w6,w1,w0,w23],[w44,w6,w8,w1,w18,w2],[w44,w6,w1,w0,w5,w23],[w44,w4,w1,w18,w2,w23],[w76,w7,w6,w1,w0,w9],[w14,w84,w3,w7,w6,w2],[w14,w11,w6,w8,w1,w0],[w118,w3,w6,w1,w18,w17],[w84,w3,w57,w6,w5,w2],[w106,w3,0xc0c0c0c00c0c0c0c,w7,w0,w2],[w36,w86,w7,w6,w1,w0],[w36,w86,w6,w1,w0,w5],[w36,w58,w8,w1,w0,w2],[w36,w6,w8,w1,w45,w0],[w36,w6,w8,w1,w0,w18],[w36,w6,w8,w1,w0,w48],[w36,w6,w8,w1,w0,w12],[w36,w4,w8,w1,w79,w0],[w36,w4,w8,w1,w0,w63],[w159,w7,w6,w8,w1,w0],[w159,w6,w8,w1,w0,w5],[w86,w11,w3,w6,w1,w0],[w86,w11,w6,w8,w1,w0],[w86,w10,w7,w6,w1,w0],[w24,w11,w6,w8,w1,w0],[w24,w11,w8,w1,w0,w2],[w24,w3,w7,w43,w0,w2],[w24,w3,w7,w79,w0,w2],[w24,w6,w8,w45,w0,w2],[w24,w6,w8,w0,w48,w2],[w24,w8,w45,w0,w2],[w132,w11,w6,w8,w1,w0],[w187,w3,w6,w1,w0,w17],[w187,w6,w8,w1,w0,w2],[w98,w3,w41,w1,w0,w2],[w96,w3,w129,w1,w0,w2],[w96,w3,w29,w1,w0,w2],[w96,w3,w19,w1,w0,w2],[w186,w4,w1,w0,w16,w2],[w11,w3,w7,w6,w67,w0],[w11,w3,w7,w6,w1,w78],[w11,w3,w129,w6,w1,w0],[w11,w3,w55,w6,w1,w0],[w11,w3,w55,w1,w0,w2],[w11,w3,w6,w116,w1,w0],[w11,w3,w6,w1,w83,w0],[w11,w49,w6,w8,w1,w0],[w11,w49,w8,w1,w0,w2],[w11,w20,w69,w8,w1,w0],[w11,w52,w6,w8,w1,w0],[w11,w6,w59,w8,w1,w0],[w11,w6,w8,w22,w1,w0],[w11,w6,w8,w1,w0,w25],[w11,w65,w8,w1,w0],[w11,w4,w8,w1,w70,w2],[w11,w8,0xf0f03030f0f0f0f0,w1,w0,w2],[w91,w3,w6,w19,w1,w0],[w91,w20,w8,w1,w0,w2],[w91,w6,w8,w1,w0],[w189,w3,w7,w6,w0,w2],[w10,w6,w8,w1,w0,w18],[w10,w6,w8,w1,w0,w12],[w85,w3,w6,w1,w0,w18],[w85,w3,w6,w1,w0,w12],[w3,w7,w6,w67,w0,w17],[w3,w7,w6,w1,w0,w119],[w3,w7,w6,w1,w78,w17],[w3,w41,w65,w1,w0,w2],[w3,w6,w68,w1,w0,w18],[w3,w6,w68,w1,w0,w12],[w3,w6,w67,w0,w5,w17],[w3,w6,w1,w188,w0,w17],[w3,w6,w1,w0,w154,w17],[w3,w6,w1,w0,w18,w23],[w3,w6,w1,w0,w156,w17],[w3,w6,w1,w78,w5,w17],[w3,w6,w1,w18,w25,w17],[w3,w6,w1,w25,w12,w17],[w64,w7,w6,w0,w9],[w20,w68,w8,w1,w0,w2],[w130,w7,w6,w1,w0,w9],[w7,w52,w6,w1,w0,w9],[w7,w52,w6,w1,w0,w23],[w7,w6,w59,w1,w0,w23],[w7,w6,w8,w67,w0,w2],[w7,w6,w8,w1,w0,w119],[w7,w6,w8,w1,w78,w2],[w7,w6,w8,w1,w70,w2],[w7,w6,w35,w0,w9],[w7,w6,w1,w0,w107,w9],[w7,w6,w1,w0,w54,w9],[w7,w4,w1,w70,w2,w23],[w52,w6,w1,w0,w5,w23],[w29,w41,w1,w0,w2,w9],[w29,w6,w1,w0,w12,w9],[w43,w6,w8,w1,w0,w2],[w43,w8,w1,w79,w0,w2],[w43,w8,w1,w0,w63,w2],[w43,w8,w1,w0,w2],[w55,w6,w8,w1,w0,w2],[w55,w8,w1,w83,w0,w2],[w55,w8,w1,w0,w2],[w55,w1,w0,w34,w2],[w58,w69,w8,w1,w0,w2],[w58,w8,w1,w0,w2,w23],[w41,w6,w1,w0,w16,w9],[w6,w68,w8,w1,w0],[w6,w59,w8,w45,w0,w2],[w6,w59,w1,w0,w5,w23],[w6,w8,w67,w0,w5,w2],[w6,w8,w1,w188,w0,w2],[w6,w8,w1,w79,w0,w2],[w6,w8,w1,w83,w0,w2],[w6,w8,w1,w45,w0,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 17) (nx := stop_x_4) (decHints stop_P 151 [0x4b85d1ad1adf30df,0xd1216d26d3c3c374,0xf0ebd85c7d12c2c7,0x6dfc6d3c80f1cf1c,0x30e03cec1ec10eec,0xc1dab434b10fdcdc,0xc41e1411d4b1d4bc,0x44010f2d31f4cc8,0x4ad8d172d04b8d3c,0x7d3c09f1100111e7,0x8d10fdc2dcddc80f,0x1f7dfccd1e100cd1,0xf441d1e4cc1d403,0x7271441444c4cec2,0x90f04b3b5414120f,0xdc20f4144ccdb]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w6,w8,w1,w0,w154,w2],[w6,w8,w1,w0,w119,w5],[w6,w8,w1,w0,w18,w9],[w6,w8,w1,w0,w18,w23],[w6,w8,w1,w0,w156,w2],[w6,w8,w1,w0,w179,w2],[w6,w8,w1,w0,w63,w2],[w6,w8,w1,w0,w82,w2],[w6,w8,w1,w0,w48,w23],[w6,w8,w1,w0,w12,w9],[w6,w8,w1,w0,w12,w23],[w6,w8,w1,w78,w5,w2],[w6,w8,w1,w18,w25,w2],[w6,w8,w1,w25,w12,w2],[w6,w8,w1,w70,w5,w2],[w65,w8,w1,w45,w0,w2],[w65,w8,w1,w0,w18,w2],[w65,w8,w1,w0,w48,w2],[w65,w8,w1,w0,w12,w2],[w104,w8,w45,w0,w2],[w42,w8,w1,w0,w18,w2],[w42,w8,w1,w0,w12,w2],[w4,w59,w8,w79,w0,w2],[w4,w8,w1,w79,w0,w23],[w4,w8,w1,0xfcfcf0f010105050,w0,w2],[w4,w8,w1,w0,w63,w23],[w4,w8,w1,w0,0xfffff0f011115050,w2],[w4,w1,w70,w5,w2,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 17) (nx := stop_x_4) (decHints stop_P 26 [0xf1e7dc20f0e4bd4,0xbb420f50445d5d19,0x90f5d3b420f05d]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ stop_d_5_1)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 stop_l_5_1)
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 178 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0xcccc8888,w13,w3,w29,w1,w0,w2],[0xccccc0c0,w117,w3,w1,w0,w5,w2],[0xccccc0c0,w3,w43,w1,w0,w5,w2],[w15,w76,w4,w1,w0,w5,w9],[w15,w84,w3,w6,w0,w5,w2],[w15,w117,w3,w1,w0,w5,w2],[w15,w3,w43,w1,w0,w5,w2],[w15,w3,w55,w1,w0,w5,w2],[w15,w3,w6,w67,w0,w5,w2],[w15,w3,w6,w1,w78,w5,w2],[w15,w4,w35,w0,w5,w9],[w15,w4,w1,w0,w16,w12,w9],[w37,w44,w7,w4,w1,w0,w2],[w37,w44,w4,w1,w0,w5,w2],[w37,w11,w3,w4,w1,w0],[w37,w11,w4,w8,w1,w0],[w37,w3,w20,w7,w1,w0,w2],[w37,w3,w4,w1,w0,w18,w2],[w37,w20,w7,w8,w1,w0,w2],[w37,w7,w4,w59,w1,w0,w2],[w37,w4,w59,w1,w0,w5,w2],[w37,w4,w8,w1,w45,w0,w2],[w37,w4,w8,w1,w0,w18,w2],[w37,w4,w8,w1,w0,w48,w2],[w37,w4,w8,w1,w0,w12,w2],[w39,w4,w8,w45,w0,w2],[w75,w11,w3,w4,w1,w0],[w75,w3,w41,w4,w1,w0,w2],[0xcc00000000,w3,w7,w6,w1,w0,w2],[w93,w3,w7,w6,w1,w0,w2],[w93,w4,w8,w1,w0,w2],[0xffffff0000,w3,w4,w1,w0,w2],[w152,w3,w43,w1,w0,w5,w2],[w152,w3,w6,w1,w0,w5,w2],[0xc0c000000000,w11,w3,w7,w1,w0,w2],[w21,w98,w3,w4,w1,w0,w2],[w21,w11,w3,w19,w1,w0,w2],[w21,w11,w8,w1,w0,w2],[w21,w28,w6,w1,w0,w5,w9],[w21,w10,w3,w7,w6,w1,w0],[w21,w3,w7,w6,w1,w0,w9],[w21,w3,w29,w6,w1,w0,w2],[w21,w3,w6,w19,w1,w0,w2],[w21,w3,w6,w8,w1,w0,w2],[w21,w3,w6,w1,w0,w17],[w21,w6,w4,w1,w0,w16,w9],[w21,w6,w8,w1,w0,w2],[w21,w4,w26,w1,w0,w16,w2],[w13,w106,w3,w4,w0,w2],[w13,w3,w52,w29,w1,w0,w2],[w13,w29,w1,w0,w2,w9],[w13,w4,w35,w0,w2,w9],[w13,w4,w157,w0,w2,w9],[w13,w4,w1,w0,w105,w2,w9],[w13,w4,w1,w0,w73,w2,w9],[w13,w4,w1,w0,w181,w2,w9],[0xcccccccc0000,w3,w19,w1,w0,w2],[w127,w4,w8,w1,w0,w2],[w155,w3,w7,w6,w1,w0,w2],[w27,w98,w3,w4,w1,w0,w2],[w27,w3,w29,w6,w1,w0,w2],[w27,w29,w4,w1,w0,w2,w9],[w27,w6,w4,w1,w0,w16,w9],[w27,w6,w8,w1,w0,w2],[w114,w4,w8,w1,w0,w2],[w138,w4,w8,w1,w0,w2],[w77,w11,w3,w7,w6,w1,w0],[w77,w11,w4,w8,w1,w0,w2],[w77,w3,w7,w6,w1,w0,w2],[w77,w3,w4,w1,w0,w2,w17],[w77,w4,w8,w1,w0,w2],[w32,w84,w3,w6,w4,w5,w2],[w32,w89,w7,w6,w1,w0,w2],[w32,w11,w3,w7,w6,w1,w0],[w32,w28,w6,w1,w0,w5,w9],[w32,w10,w3,w7,w6,w1,w0],[w32,w3,w7,w6,w1,w0,w9],[w32,w3,w7,w6,w1,w0,w17],[w32,w3,w7,w6,w1,w25,w2],[w32,w3,w7,w6,w1,w47,w2],[w32,w3,w6,w1,w0,w5,w17],[w32,w7,w6,w8,w1,w0,w2],[w32,w6,w8,w1,w0,w5,w2],[0xcc00cc00880088,w3,w7,w42,w1,w0,w2],[0xcc00cc00cc0000,w3,w7,w6,w1,w0,w2],[w44,w11,w4,w8,w1,w0,w2],[w44,w3,w7,w6,w1,w0,w2],[w44,w7,w6,w8,w1,w0,w2],[w44,w7,w4,w1,w0,w2,w9],[w44,w7,w4,w1,w0,w2,w23],[w44,w6,w8,w1,w0,w5,w2],[w44,w4,w8,w1,w18,w2],[w44,w4,w1,w0,w5,w2,w23],[w180,w3,w7,w6,w1,w0,w2],[w76,w3,w7,w6,w1,w0,w2],[w76,w7,w4,w1,w0,w2,w9],[w76,w6,w4,w1,w0,w5,w9],[w76,w4,w26,w1,w0,w5,w2],[0xff00cc00ff0000,w3,w7,w6,w1,w0,w2],[w14,w84,w3,w6,w4,w5,w2],[w14,w74,w3,w7,w4,w2],[w14,w89,w7,w6,w1,w0,w2],[w14,w11,w3,w7,w6,w1,w0],[w14,w11,w4,w8,w1,w0,w2],[w14,w28,w6,w1,w0,w5,w9],[w14,w10,w3,w7,w6,w1,w0],[w14,w3,w7,w6,w1,w0,w9],[w14,w3,w7,w6,w1,w0,w17],[w14,w3,w7,w6,w1,w25,w2],[w14,w3,w7,w6,w1,w47,w2],[w14,w3,w7,w42,w1,w0,w2],[w14,w7,w6,w8,w1,w0,w2],[w14,w6,w8,w1,w0,w5,w2],[w61,w28,w6,w1,w0,w5,w9],[w61,w3,w7,w6,w1,w0,w2],[w61,w3,w7,w6,w1,w0,w9],[w61,w3,w7,w42,w1,w0,w2],[w118,w3,w7,w6,w1,w0,w2],[w118,w3,w7,w6,w1,w0,w17],[w118,w3,w4,w1,w18,w2,w17],[w190,w3,w7,w4,w1,w2],[w190,w7,w4,w8,w1,w2],[w190,w4,w8,w1,w5,w2],[w136,w3,w7,w6,w1,w0,w2],[0xff00ff00ff00aa,w3,w7,w4,w1,w2],[w113,w24,w3,w7,w6,w0,w2],[0xc0c0c0cc0c0c0c0,w106,w3,w4,w0,w5,w2],[w165,w3,w6,w88,w0,w5,w2],[0xe0e0a0aeeeeaaaa,w7,w4,w8,w1,w0,w2],[0xe0e0a0aeeeeaaaa,w4,w8,w1,w0,w5,w2],[w95,w3,w7,w6,w0,w2],[w84,w3,w7,w6,w0,w25,w2],[w84,w3,w7,w6,w0,w2],[w66,w24,w3,w7,w6,w0,w2],[w66,w24,w3,w7,w0,w2],[w74,w3,w7,w6,w0,w2],[w74,w3,w7,w51,w0,w2],[w106,w3,0xc0c0c0c00c0c0c0c,w4,w0,w5,w2],[w106,w3,w7,w4,w0,w2],[w36,w3,w20,w7,w1,w0,w2],[w36,w3,w7,w6,w1,w0],[w36,w20,w7,w8,w1,w0,w2],[w36,w7,w6,w8,w1,w0],[w36,w6,w8,w1,w0,w5],[w36,w4,w8,w1,w45,w0,w2],[w36,w4,w8,w1,w0,w18,w2],[w36,w4,w8,w1,w0,w48,w2],[w36,w4,w8,w1,w0,w12,w2],[w159,w7,w4,w8,w1,w0,w2],[w159,w4,w8,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 178) (nx := stop_x_5) (decHints stop_P 631 [0x1170e214115b1313,0xad6d3b5211002e10,0xdf5c5c1e05c4e05,0xc30df7dc30df00c3,0xd5c5c3e0a0f5c2e0,0x37d1143ad00ec5cb,0xfec26f41bdcc3114,0xa3f1db31f41df30d,0x36f326fcc2cf101,0x19f18e0df16d53b0,0x6f1e15241f226fcc,0x52e03e50e140014,0xc22d4b80f51f5c0e,0x200e2114b26c28df,0x411224b4b224b8d5,0x329fcd1e30cd730f,0xd2b3f10012c3e00e,0x3f33140f61f2c019,0x311330040f2d3f2c,0xfce3f0040f9d61f2,0x3f2c033f3f40f0e3,0xf0e32d39f449100d,0x3f2c5db0f3390f04,0x2e8b25b5b3d1300c,0x11003e100111e5b3,0x1e600223b3e13b3b,0xf0221e00e41e0233,0xc200dd331081f271,0xd040e0330dd03dd2,0x22021e020033008,0x4d56f002e51e020e,0xd691fc0f004b5c0f,0xe50044114b264d84,0x4f801ebb4b4b91f1,0x24f049f804bd0f81,0x330df011001330df,0xfc0881d0f814bfc0,0x4b2d024f4b2d04b,0xf00ada1f3b3b0180,0x1f34f66f01072fb1,0xcf44fc1f572f44fa,0xe4be0f3cf0101cf1,0x1e54b34f55001e71,0xcf1cfe0f3b56dc1f,0x76f14f860e50f811,0xe3b0d056f0e06ae5,0x8176f14d001010d0,0xd1e0118d00d91f08,0xe03efb00659f59f4,0xbbbb00ebb2e3b0,0xebb003b03b0bbbb,0x86f000e21e00ebb0,0xe05e71120e1ab0e1,0xb3e7445e7d0f0e13,0x4ab1176f0eabd0fa,0x7e70e12e4c10e411,0x4f0e0ae4c00445e0,0xe0113e010e054f15,0x3392f0064f82f3c0,0xa2f096f005d0e0,0x5d069f2e03374f,0xf64f14140b6f0a6f,0x12a2f53b53bc6f96,0xc0b6f52b2fa6f64f,0x970df244d6f43]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w86,w3,w7,w6,w1,w0,w2],[w86,w7,w6,w8,w1,w0,w2],[w86,w6,w8,w1,w0,w5,w2],[w89,w7,w6,w1,w0,w25,w2],[w89,w7,w51,w1,w0,w2],[0x303030303030f0f0,w3,w7,w1,w0,w2,w17],[w24,w11,w3,w7,w6,w1,w0],[w24,w11,w3,w7,w1,w0,w2],[w24,w3,w143,w6,w0,w5,w2],[w24,w3,w7,w6,w1,w0,w17],[w24,w3,w7,w6,w45,w0,w2],[w24,w3,w7,w6,w0,w48,w2],[w24,w3,w7,w1,w0,w2,w17],[w24,w3,w7,w45,w0,w2],[w24,w3,w43,w58,w0,w5,w2],[w24,w3,w43,w4,w0,w5,w2],[w24,w3,w58,w6,w0,w5,w2],[w24,w3,w6,w1,w0,w5,w17],[w24,w7,w6,w8,w1,w0,w2],[w24,w7,w8,w1,w0,w2],[w24,w6,w8,w1,w0,w5,w2],[0x30303030fcfcf0f0,w3,w7,w6,w1,w0,w2],[0x30303030fcfcf0f0,w3,w7,w1,w0,w2],[w132,w11,w3,w7,w6,w1,w0],[w132,w11,w4,w8,w1,w0,w2],[w187,w3,w7,w6,w1,w0,w2],[0x33223322ffaaffaa,w3,w7,w6,w1,w0,w2],[0x3322ffaa3322ffaa,w4,w8,w1,w0,w2],[w98,w3,w7,w6,w1,w0,w2],[w98,w3,w4,w1,w0,w12,w2],[w117,w3,w7,w6,w1,w0,w2],[w117,w3,w7,w1,w0,w2],[0x33333322ffffffaa,w3,w4,w1,w0,w5,w2],[w96,w3,w4,w1,w0,0xffff33ffffff0000,w2],[w96,w3,w4,w1,w0,w16,w2],[w96,w3,w4,w1,w0,w2,w33],[w186,w3,w4,w1,w0,w5,w2],[0x3333cccc33330000,w3,w6,w1,w0,w50,w2],[w11,w3,w49,w7,w6,w1,w0],[w11,w3,w49,w7,w1,w0,w2],[w11,w3,w20,w8,w1,w0,w2],[w11,w3,w20,w1,w0,w2,w17],[w11,w3,w7,w6,w22,w1,w0],[w11,w3,w7,w6,w1,w0,w25],[w11,w3,w7,0xf0f03030f0f0f0f0,w1,w0,w2],[w11,w3,w6,w19,w1,w0],[w11,w3,w6,w19,w1,w0,w2],[w11,w3,w6,w8,w1,w0],[w11,w3,w6,w1,w0,w17],[w11,w3,w19,w1,w0,w2],[w11,w3,w4,w116,w1,w0,w2],[w11,w3,w4,w1,w83,w0,w2],[w11,w3,w4,w1,w0,w101,w2],[w11,w3,w4,w1,w0,w82,w2],[w11,w20,w8,w1,w0,w2],[w11,w6,w8,w1,w0],[w11,w6,w8,w1,w0,w2],[w11,w4,w59,w8,w1,w0,w2],[w11,w4,w69,w8,w1,w0],[w11,w4,w8,w22,w1,w0,w2],[w91,w3,w20,w7,w1,w0,w2],[w91,w3,w7,w6,w1,w0],[w91,w4,w8,w1,w0,w2],[w91,w4,w1,w0,w16,w2],[w177,w4,w8,w1,w0,w2],[0x3333ffff33330000,w3,w19,w1,w0,w2],[0x3377337700000000,w3,w7,w1,w0,w2],[w189,w3,w6,w4,w0,w5,w2],[w189,w3,w4,w0,w5,w2],[w38,w7,w6,w1,w0,w9],[w28,w6,w1,w0,w25,w5,w9],[w28,w6,w1,w0,w5,w50,w9],[w28,w6,w1,w0,w5,w12,w9],[w40,w7,w6,w1,w0,w9],[w10,w3,w57,w6,w1,w0,w5],[w10,w3,w7,w6,w19,w1,w0],[w10,w3,w7,w6,w1,w0,w54],[w10,w3,w7,w6,w1,w0,w18],[w10,w3,w7,w6,w1,w0,w25],[w10,w3,w7,w6,w1,w0,w50],[w10,w3,w7,w6,w1,w0,w12],[w10,w3,w41,w6,w1,w0,w5],[w10,w3,w6,w19,w1,w0,w5],[w10,w20,w7,w8,w1,w0,w2],[w10,w20,w7,w1,w0,w2,w9],[w10,w7,w6,w8,w1,w0],[w10,w7,w6,w26,w1,w0],[w10,w7,w6,w1,w0,w9],[w10,w6,w8,w1,w0,w5],[w10,w4,w8,w1,w0,w18,w2],[w10,w4,w8,w1,w0,w12,w2],[w85,w3,w20,w7,w1,w0,w2],[w85,w3,w7,w6,w1,w0],[w85,w3,w6,w1,w0,w5],[w85,w3,w4,w1,w0,w18,w2],[w85,w3,w4,w1,w0,w12,w2],[w60,w3,w64,w6,w0,w5,w2],[w60,w3,w41,w1,w0,w5,w2],[w60,w3,w6,w131,w0,w5,w2],[w60,w6,w26,w1,w0,w5,w2],[w60,w6,w1,w0,w5,w9],[0xaa55aa55ff00ff00,w3,w4,w1,w5,w2],[0xaaaa5555ffff0000,w3,w4,w1,w0,w2],[w3,w64,w7,w6,w0,w2],[w3,w64,w4,w0,w107,w5,w2],[w3,w158,w20,w7,w1,w0,w2],[w3,w158,w7,w6,w1,w0],[w3,w49,w7,w6,w1,w0,w17],[w3,w49,w7,w6,w88,w0,w2],[w3,w49,w7,w1,w0,w2,w17],[w3,w49,w6,w1,w0,w5,w17],[w3,0xc0c0c0c0c0c00000,w7,w1,w0,w2,w17],[w3,w20,w7,w68,w1,w0,w2],[w3,w20,w7,w69,w1,w0,w2],[w3,w20,w7,w1,w0,w2,w23],[w3,w133,w6,w1,w0,w5,w2],[w3,w133,w6,w1,w0,w5,w9],[w3,w133,w42,w1,w0,w5,w2],[w3,w57,w6,w1,w0,w5,w9],[w3,w57,w6,w1,w25,w5,w2],[w3,w57,w6,w1,w47,w5,w2],[w3,w57,w42,w1,w0,w5,w2],[w3,w130,w7,w6,w1,w0,w2],[w3,w176,w7,w1,w0,w2],[w3,w176,w6,w1,w0,w5,w2],[w3,w7,w129,w6,w1,w0,w2],[w3,w7,w52,w6,w1,w0,w2],[w3,w7,w43,w6,w1,w0,w2],[w3,w7,w43,w1,w79,w0,w2],[w3,w7,w43,w1,w0,w63,w2],[w3,w7,w43,w1,w0,w2],[w3,w7,w55,w6,w1,w0,w2],[w3,w7,w55,w1,w83,w0,w2],[w3,w7,w55,w1,w0,w2],[w3,w7,w97,w1,w0,w2],[w3,w7,w6,w19,w1,w0,w9],[w3,w7,w6,w116,w1,w0,w2],[w3,w7,w6,w68,w1,w0],[w3,w7,w6,w35,w0,w2],[w3,w7,w6,w67,w0,w25,w2],[w3,w7,w6,w67,w0,w5,w2],[w3,w7,w6,w67,w0,w2],[w3,w7,w6,w22,w1,w0,w17],[w3,w7,w6,w22,w88,w0,w2],[w3,w7,w6,0xf0f0f0f0c0c00000,w1,w0,w17],[w3,w7,w6,w53,w0,w2],[w3,w7,w6,w1,w188,w0,w2],[w3,w7,w6,w1,w79,w0,w2],[w3,w7,w6,w1,w83,w0,w2],[w3,w7,w6,w1,w0,w154,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 178) (nx := stop_x_5) (decHints stop_P 746 [0xf300979f4cf1010,0x9f90f300974f5cf9,0x9f710e31e13e0416,0xbc2f41331e6f14b8,0x7f4b74bd1f0f6fa,0x14170e3ed99f4bed,0xf881e177d2f70e14,0xf4bedab0edab34e2,0xdf0b9f74ba9f4b6c,0xe711e6f07f74bbb0,0x4c77d2f771132e10,0x4bf2f711771c2f0e,0x44773e199f74bc9f,0xe1f73cd4e1ffd77,0xe43e8b003f6f0f,0x773e1d9f551e0550,0xf7cf184f1007744,0x60f440117f194f88,0xd44130ff1f41001f,0x713fb4f0fda4f017,0x3e02e35e029f7131,0x4b0703c0e03c03c,0x31e04d03379f003c,0x30f156f133001e63,0xe5111e7cd30f11fd,0xe355bd8cf7f1f333,0xc0f04b070e1f1e01,0x6f7760f5cf00e9f0,0x7027f4b24fb4f4be,0x1e31e4c0a1f04b0,0x3c2ff1f0091f040e,0xd004b700a4f1e03,0x9cf27f040df413c0,0x3d8cf3d3d3e0ec5,0x41411a4f3f1f440e,0x3c0023f0014e002f,0x3e8b00f9f3c003c0,0xb5b02f5b5b003b04,0x203e5b111e023f05,0x8b0e01e6004e52e0,0x6f8c8c1e08c8c11e,0x4fc4f100110e0118,0xe01040e10010e0d,0xf100e300e12e01e4,0xf4f22f4133f12fe4,0x2f0014382f003312,0x3f44009d2e033009,0xe10e0115e04cf003,0xdb4e033112e0e4f0,0xb53b30f4f44009d0,0xe0331e0f4f2333f3,0x330e037ff3f0dc0,0x47f37f047ff3f0db,0xb03b01195b1205b1,0x1e100c4f0112e05,0x3c03c1e04140e11e,0x71486f7710e03c00,0x1bb841413182f41e,0x5b0af8c00114f010,0xf25b5bbb600113e0,0x401af5b05f080249,0x4167f441e2f57fed,0xed1e711447732f74,0x701f272afabab0e7,0xe725f70e115f11e,0xe0611e730f7660e1,0xf10f9f0122000e22,0xdcdc0e092f0e056,0xe033012f00b3f1e,0x7f483e13e035f011,0x220e19b0df245f27,0x15e011e82213f43f,0x2facf42f6f2b9f1e,0x39f0e71fd3af0e4e,0x410e3f2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w3,w7,w6,w1,w0,w107,w2],[w3,w7,w6,w1,w0,w54,w2],[w3,w7,w6,w1,w0,w18,w9],[w3,w7,w6,w1,w0,w25,w9],[w3,w7,w6,w1,w0,w25,w17],[w3,w7,w6,w1,w0,0xffccffccffccff00,w2],[w3,w7,w6,w1,w0,0xffff00ccffff0000,w2],[w3,w7,w6,w1,w0,w101,w2],[w3,w7,w6,w1,w0,w156,w2],[w3,w7,w6,w1,w0,w179,w2],[w3,w7,w6,w1,w0,w50,w9],[w3,w7,w6,w1,w0,w63,w2],[w3,w7,w6,w1,w0,w82,w2],[w3,w7,w6,w1,w0,w12,w9],[w3,w7,w6,w1,w0,0xffffffccffffff00,w2],[w3,w7,w6,w1,w0,w23],[w3,w7,w6,w1,w62,w2],[w3,w7,w6,w1,w78,w5,w2],[w3,w7,w6,w1,w78,w2],[w3,w7,w6,w1,w18,w25,w2],[w3,w7,w6,w1,w25,w12,w2],[w3,w7,w6,w131,w0,w2],[w3,w7,0xcccccccc00000c0c,w1,w0,w2],[w3,w7,w65,w1,w0,w2],[w3,w7,0xcccccccc00440044,w1,w0,w2],[w3,w7,w104,w45,w0,w2],[w3,w7,w42,w1,w0,w18,w2],[w3,w7,w42,w1,w0,w12,w2],[w3,w7,w51,w151,w1,w0,w2],[w3,w7,w51,w53,w0,w2],[w3,w7,w51,w1,w18,w2],[w3,w7,0xcccccccccc88cc88,w1,w0,w2],[w3,w7,w128,w1,w0,w2],[w3,w7,w151,w1,w0,w2],[w3,w7,w4,w185,w1,w0,w2],[w3,w7,w4,w1,w0,w119,w2],[w3,w81,w6,w1,w0,w50,w2],[w3,w81,w19,w1,w0,w2],[w3,w129,w6,w1,w0,w5,w2],[w3,w29,w41,w1,w0,w2],[w3,w29,w6,w1,w0,w12,w2],[w3,w29,w65,w1,w0,w5,w2],[w3,0xcccc8888cccccccc,w6,w1,w0,w5,w2],[w3,w43,w55,w1,w0,w5,w2],[w3,w43,w1,w0,w5,w153,w2],[w3,w55,w6,w1,w0,w5,w2],[w3,w55,w1,w0,w46,w2],[w3,w55,w1,w0,w5,w2,w17],[w3,0xcccccc00cccc0000,w19,w1,w0,w2],[w3,w41,w6,w1,w0,w5,w9],[w3,w41,w6,w1,w0,w16,w2],[w3,w41,w6,w1,w0,w50,w2],[w3,w41,w6,w1,w0,w2,w33],[w3,w41,w6,w1,w25,w5,w2],[w3,w41,w42,w1,w0,w5,w2],[w3,w41,w19,w1,w0,w2],[w3,0xcccccc00cccccccc,w6,w1,w0,w5,w2],[w3,0xcccccc8800000000,w97,w1,w0,w5,w2],[w3,0xcccccc8800000000,w4,w1,w0,w5,w2],[w3,w97,w6,w1,w0,w5,w2],[w3,w6,w19,w1,w0,w18,w2],[w3,w6,w19,w1,w0,w12,w2],[w3,w6,w116,w1,w0,w5,w2],[w3,w6,w68,w1,w0,w5],[w3,w6,w8,w1,w0,w18,w2],[w3,w6,w8,w1,w0,w12,w2],[w3,w6,w1,w83,w0,w5,w2],[w3,w6,w1,w0,w18,w2,w17],[w3,w6,w1,w0,w18,w17],[w3,w6,w1,w0,w25,w5,w17],[w3,w6,w1,w0,w5,w153,w2],[w3,w6,w1,w0,w12,w17],[w3,w65,w4,w1,w0,w12,w2],[w3,w19,w1,w0,w18,w2,w17],[w3,w19,w1,w0,w103,w2],[w3,w4,w68,w1,w0,w18,w2],[w3,w4,w68,w1,w0,w12,w2],[w3,w4,w1,w0,w18,w2,w23],[w94,w4,w1,w0,w16,w12,w2],[0xaeaeaeaeaaaaaaaa,w7,w6,w1,w0,w2],[w112,w7,w6,w1,w0,w2],[w64,w6,w4,w26,w0,w5,w2],[w64,w6,w4,w0,w5,w2,w9],[w64,w6,w4,w0,w5,w9],[w64,w4,w26,w0,w5,w2],[w64,w4,w0,w5,w2,w9],[w49,w7,w6,w8,w1,w0,w2],[w49,w7,w8,w1,w0,w2],[w49,w6,w8,w1,w0,w5,w2],[w20,w7,w69,w8,w1,w0,w2],[w20,w7,w8,w1,w0,w2,w9],[w20,w7,w8,w1,w0,w2,w23],[w183,w4,w1,w0,w5,w2,w9],[w130,w6,w4,w1,w0,w5,w9],[w130,w4,w26,w1,w0,w5,w2],[w115,w7,w8,w1,w0,w2],[w115,w7,w1,w0,w2,w9],[w7,w52,w6,w8,w1,w0,w2],[w7,w97,w8,w1,w0,w2],[w7,w6,w59,w8,w1,w0,w2],[w7,w6,w8,w22,w1,w0,w2],[w7,w6,w8,w1,w0,w25,w2],[w7,w6,w8,w1,w0,w9],[w7,w6,w8,w1,w0,w23],[w7,w6,w1,w0,w31,w9],[w7,w6,w1,w0,w16,w9],[w7,w65,w8,w1,w0,w2],[w7,w104,w8,w1,w0,w2],[w7,w42,w8,w1,w0,w2],[w7,w51,w8,w1,w0,w2],[w7,w128,w8,w1,w0,w2],[w7,w4,w59,w1,w0,w2,w23],[w7,w4,w185,w8,w1,w0,w2],[w7,w4,w8,w35,w0,w2],[w7,w4,w8,0xf0e0f0a0f0e0f0a0,w0,w2],[w7,w4,w8,0xf0f0f0f0e0e0a0a0,w0,w2],[w7,w4,w8,w53,w0,w2],[w7,w4,w8,w1,w0,w119,w2],[w7,w4,w8,w1,w62,w2],[w7,w4,w8,w1,w70,w2],[w7,w4,w35,w0,w2,w9],[w7,w4,w1,w0,w54,w2,w9],[w178,w4,w8,w1,w0,w2],[w52,w6,w4,w1,w0,w5,w9],[w52,w6,w8,w1,w0,w5,w2],[w52,w4,w26,w1,w0,w5,w2],[w52,w4,w1,w0,w5,w2,w9],[w29,w6,w26,w1,w0,w5,w2],[w29,w6,w1,w0,w5,w2,w9],[w29,w6,w1,w0,w5,w9],[w29,w4,w1,w0,w12,w2,w9],[w58,w8,w1,w0,w2],[w41,w4,w1,w0,w16,w2,w9],[w97,w8,w1,w0,w5,w2],[w97,w1,w0,w5,w2,w9],[w6,w4,w26,w35,w0,w5,w2],[w6,w4,w35,w0,w5,w2,w9],[w6,w4,w35,w0,w5,w9],[w6,w4,w1,w0,w107,w5,w9],[w6,w4,w1,w0,w54,w5,w9],[w6,w4,w1,w0,w105,w5,w9],[w6,w4,w1,w0,w5,w73,w9],[w6,w4,w1,w0,w16,w12,w9],[w6,w59,w8,w1,w0,w5,w2],[w6,w8,w22,w1,w0,w5,w2],[w6,w8,w1,w45,w0,w2],[w6,w8,w1,w0,w18,w2],[w6,w8,w1,w0,w25,w5,w2],[w6,w8,w1,w0,w5,w9],[w6,w8,w1,w0,w5,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 178) (nx := stop_x_5) (decHints stop_P 874 [0x170f104af1e4fd4f,0x41743f03f053f410,0xf014bcf42a9f2c9f,0x6c1063f345af4487,0xdcdc00dc0dc0041,0x1ae05c0e070f40f0,0x1bb0df26cf2f2f1e,0xf1e82289fd1f220e,0x775f665f7753f655,0x5e01e15e01e45e07,0xe046f001e13e01e1,0xe0202ccf697f4410,0xe01e13e060e01e13,0x10e20e01e1000e60,0x2e00e601b1f01101,0xf4b0e285f4b4b332,0xb04b6c1200f3227c,0x4171715b5b1005b5,0xe7a7f722710e017,0xe24b4b2775e2b20f,0x2288662294f4b331,0x7388d9f173f073f0,0x111e294f4b1e600,0x615b5b2005b005b2,0x3824b2b63824b2b,0x22f00b3f005edb0e,0x63f170f133f4af10,0xb4d4b030116c1f4f,0xfc4b4b53f37f70f4,0x4d4b59f4b1e74b4b,0x7f6c181f775f745f,0xe74b4bfc4b4b75f4,0xb62b62b351f6c4b1,0x2f012f5e2b10f0e4,0x1e15e030e2b70f02,0x110e01104e15e0,0xafbe100e1c4f00e1,0x17725f71160f7402,0x4c4cf1f0e4c2e40e,0x148cf1311f740bcf,0x2f4142f41302f34,0xe0a0af09f0bb541,0x440e00e4b1e011,0xf12e0442e00e8c11,0xebb1e2dcf5be9f04,0xb7f09bbbb1e01102,0x7afd6f04b6af127f,0xf055f0e1a4f03af,0x61f079b0dfb4ff,0x1005f23f2e04af44,0xaf00b0f2e072f01e,0xc0dcf23f0e0c7f08,0xaf7e044f007af05,0x110035f0144110e0,0xe050f01e1005f5e0,0x2e036f0a3f0095f2,0x46f100e14e011a0f,0xe8b2e01100e4c11,0xe3b2e0110e097f44,0xdf1e2001104ebb0,0x11003b3bd30dfd3,0x1bb483f7af5bdc0,0x111e01100e5111e2,0x111e01100e5111e2,0x11001cf1cf111e2,0x1100e5111e21cf0e,0x3b111e2566f0dc00,0xb3b111e20011003b,0xf16afbbbb559cf53,0x5f00e10010511d83,0x2e10e0e4f1e11e03,0xf5b1005f3c0e03e5,0x8b129c3f3c2d7f04,0xf4411d3f2e8bdd,0x2fae4300f85f0e8b,0xfcc42f11f1e55e43,0x2073f85f17fbe564,0xe25b5b21e02e23e0,0x135f00e12e011011,0xf1e0e4fd4f1100e,0xdf0094b5e0df73f0,0x407f4105afe7f970,0xb7f1e432f41afd2f,0x4b4b0096f8af994,0x55f8c8c4cacf4c40,0x14b34f0e4b2d4b4b,0x91f4b003e7a2fc7f,0x161f071f765f777f,0xd7f0e063f441e01,0xe0f00e7f05cb0f0,0x2e0a5f0e0f7f3e]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w6,w8,w1,w0,w48,w2],[w6,w8,w1,w0,w12,w2],[w65,w8,w1,w0,w5,w2],[w104,w8,w1,w0,w5,w2],[w42,w8,w1,w0,w5,w2],[w51,w8,w1,w0,w5,w2],[w128,w8,w1,w0,w5,w2],[w4,w68,w8,w1,w0,w2],[w4,w59,w8,w45,w0,w2],[w4,w59,w1,w0,w5,w2,w23],[w4,w185,w8,w1,w0,w5,w2],[w4,w69,w8,w1,w45,w0,w2],[w4,w69,w8,w1,w0,w18,w2],[w4,w69,w8,w1,w0,w48,w2],[w4,w69,w8,w1,w0,w12,w2],[w4,w8,w35,w0,w5,w2],[w4,w8,0xf0e0f0a0f0e0f0a0,w0,w5,w2],[w4,w8,0xf0f0f0f0e0e0a0a0,w0,w5,w2],[w4,w8,w53,w0,w5,w2],[w4,w8,w1,w79,w0,w2],[w4,w8,w1,w83,w0,w2],[w4,w8,w1,w45,w0,w2,w23],[w4,w8,w1,w0,w122,w2],[w4,w8,w1,w0,w119,w5,w2],[w4,w8,w1,w0,0xff33ffffff00ff00,w2],[w4,w8,w1,w0,w18,w2,w9],[w4,w8,w1,w0,w18,w2,w23],[w4,w8,w1,w0,w144,w2],[w4,w8,w1,w0,w90,w2],[w4,w8,w1,w0,w63,w2],[w4,w8,w1,w0,w82,w2],[w4,w8,w1,w0,w48,w2,w23],[w4,w8,w1,w0,w12,w2,w9],[w4,w8,w1,w0,w12,w2,w23],[w4,w8,w1,w62,w5,w2],[w4,w8,w1,w18,w2,w30],[w4,w8,w1,w70,w5,w2],[w4,w26,w35,w0,w5,w2],[w4,w26,w1,w0,w107,w5,w2],[w4,w26,w1,w0,w54,w5,w2],[w4,w26,w1,w0,w16,w12,w2],[w4,w35,w0,w5,w34,w2],[w4,w175,w0,w5,w2,w9],[w4,0xf0b0f0b0f0b0f0b0,w0,w5,w2,w9],[w4,w157,w0,w5,w2,w9],[w4,0xf0f0f0a0f0a0f0a0,w0,w5,w34,w2],[w4,0xf0f0f0a0f0f0f0a0,w0,w5,w2,w9],[w4,w53,w0,w5,w34,w2],[w4,w1,0xff00aa00aaaaaaaa,w0,w5,w34,w2],[w4,w1,w0,w5,0xffffffaa00000000,w9],[w4,w1,w0,w90,w34,w2],[w4,w1,w0,w34,w82,w2],[w4,w1,w0,w16,w103,w2,w9],[w4,w1,w0,w16,0xffffff00aaaaaa00,w2,w9],[w4,w1,w62,w5,w34,w2],[w4,w1,w54,w111,w5,w2],[w4,w1,w184,w5,w2,w9],[w4,w1,0xfff0ffa0ffa0ffa0,w5,w34,w2],[w4,w1,0xfff0ffa0fff0ffa0,w5,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 178) (nx := stop_x_5) (decHints stop_P 400 [0x991e432f41af99f4,0xf4c87f3e4ca6ff7f,0xa5f10e4b2d4b4b65,0xe095f08d4b3e7b6f,0x110e041f08e0df3,0xf441e05b1e02111e,0x2ebb1e03b1e0cc,0x5b82f21e00e21e02,0x3b3b441e092f05b,0xe1000e4b7f44111e,0xe7f5de0df5500550,0xc0011f01bb4db9af,0x152c2c11f15002c2,0xe0110e021e13e00e,0x1cf0e0110e021e13,0x11e0110e020e11cf,0x4432f57f0e40e021,0xf26f2c4de0df4acf,0xe501e5000e4c6fec,0x13af1125f15f0e14,0xaf42f1e51772e171,0x41ecf41dc1d30df8,0x2e01e53e04b4bbb5,0x1e56e04b550253cf,0xc7f3b5397f4af2e0,0x3b53b551cfc1f33b,0x21e0201e5111e011,0x7f4432f67f40e00e,0x9e5b2ffcf26f2c48,0x4e51e15af2225f21,0xf3b541dc12f7f42f,0xa5f253ccf63f21fc,0x111e011253b55232,0xebb2e04b00550e02,0xdf110e01e501e53,0x3ebb131f9af0e15e,0xe0206fe12e203e12,0xb5b2002205e12e21,0x270e2a7f27201e25,0x250ea2e1a3b3b020,0xea2e10e3b2]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ stop_d_6_3)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 stop_l_6_3)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 509 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xcccc,w3,w81,w4,w1,w0,w2],[0x44444444,w3,w4,w1,w0,w5,w12,w2],[0xcccc8888,w3,w29,w4,w1,w0,w5,w2],[0xccccc0c0,w3,w58,w1,w0,w5,w2],[w15,w93,w3,w4,w1,w0,w5,w2],[w15,w21,w3,w6,w1,w0,w5,w2],[w15,w56,w3,w6,w1,w0,w5,w2],[w15,0xff000000ffcc,w3,w4,w1,w0,w5,w2],[w15,w32,w3,w6,w1,w0,w5,w2],[w15,w71,w3,w6,w1,w0,w5,w2],[w15,w76,w3,w4,w1,w0,w5,w2],[w15,w14,w10,w3,w4,w1,w0,w5],[w15,w14,w3,w4,w1,w47,w5,w2],[w15,w113,w3,w6,w1,w0,w5,w2],[w15,w95,w3,w4,w0,w5,w2],[w15,w24,w3,w6,w1,w0,w5,w2],[w15,w40,w4,w1,w0,w5,w9],[w15,w10,w3,w6,w1,w0,w5],[w15,w10,w3,w4,w1,w0,w125,w5],[w15,w10,w3,w4,w1,w0,w5,w12],[w15,w3,w49,w6,w1,w0,w5,w2],[w15,w3,w58,w1,w0,w5,w2],[w15,w3,w6,w1,w88,w0,w5,w2],[w15,w3,w6,w1,w0,w25,w5,w2],[w15,w3,w6,w1,w0,w47,w5,w2],[w15,w3,w6,w1,w0,w5,w50,w2],[w15,w3,w6,w1,w0,w5,w48,w2],[w15,w3,w6,w1,w0,w5,w12,w2],[w15,w3,w4,w35,w0,w5,w2],[w15,w3,w4,w1,w0,w5,w101,w2],[w15,w3,w4,w1,w0,w5,w63,w2],[w15,w3,w4,w1,w0,w5,w153,w2],[w15,w3,w4,w1,w0,w5,w82,w2],[w15,w3,w4,w1,w0,w5,0xfffff0f0ffff3030,w2],[w15,w3,w4,w1,w0,w5,w12,w9],[w15,w3,w4,w1,w0,w5,0xffffff00ffffffcc,w2],[w15,w3,w4,w1,w0,w16,w12,w2],[w15,w3,w4,w1,w125,w47,w5,w2],[w15,w112,w4,w1,w0,w5,w2],[w15,w4,w1,w0,w31,w5,w9],[w15,w4,w1,w0,w5,w16,w9],[w37,w3,w7,w4,w1,w0,w2],[w37,w7,w4,w8,w1,w0,w2],[w37,w4,w8,w1,w0,w5,w2],[w39,w13,w66,w3,w4,w0,w2],[w39,w66,w3,w7,w4,w0,w2],[w39,w3,w7,w6,w1,w0,w2],[w39,w3,w7,w4,w45,w0,w2],[w39,w7,w4,w8,w1,w0,w2],[w39,w4,w8,w1,w0,w5,w2],[w39,w4,w1,w0,w5,w34,w2],[0xfcfcf0f0,w3,w7,w4,w1,w0,w2],[0xffaaffaa,w13,w3,w4,w1,w0,w2],[0xffaaffaa,w3,w7,w4,w1,w0,w2],[w72,w93,w3,w4,w1,w0,w2],[w72,w10,w3,w4,w1,w0,w12,w2],[w72,w3,w4,w35,w0,w5,w2],[w72,w3,w4,w1,w0,w122,w2],[w75,w13,w3,w4,w1,w0,w2],[w75,w87,w3,w4,w1,w0,w2],[w75,w3,w7,w4,w1,w0,w2],[w75,w3,w29,w4,w1,w0,w5,w2],[w75,w3,w4,w1,w0,w12,w2],[w75,w4,w1,w0,w5,w16,w9],[0xfffff0f0,w13,w3,w4,w1,w0,w2],[0xfffff0f0,w3,w7,w4,w1,w0,w2],[0xcc00000000,w3,w6,w4,w1,w0,w5,w2],[w93,w3,w7,w4,w1,w0,w2],[w93,w3,w6,w4,w1,w0,w5,w2],[w152,w3,w4,w1,w0,w5,w63,w2],[w152,w3,w4,w1,w0,w5,w2],[0x444400000000,w3,w6,w4,w1,w0,w5,w2],[w149,w13,w4,w1,w0,w2,w9],[w149,w4,w1,w0,w5,w2,w9],[0x4444cccccccc,w3,w4,w1,w0,w5,w2],[0x505000005050,w4,w1,w0,w5,w2,w9],[0x505050505050,w4,w1,w0,w5,w34,w2],[w100,w170,w3,w4,w1,w0,w2],[w100,w3,w7,w4,w1,w0,w2],[w100,w3,w6,w4,w1,w0,w5,w2],[w100,w4,w1,w0,w5,w34,w2],[w100,w4,w1,w0,w5,w2,w9],[w146,w3,w7,w1,w0,w2],[w146,w3,w58,w1,w0,w2],[w21,w11,w3,w7,w1,w0,w2],[w21,w38,w3,w4,w1,w0,w5,w2],[w21,w28,w3,w6,w1,w0,w5,w2],[w21,w10,w3,w6,w4,w1,w0,w5],[w21,w3,w7,w6,w1,w0,w2],[w21,w3,w7,w1,w0,w2],[w21,w3,w81,w6,w1,w0,w5,w2],[w21,w3,w6,w4,w1,w0,w5,w9],[w21,w3,w6,w4,w1,w0,w16,w2],[w21,w3,w6,w4,w1,w0,w50,w2],[w21,w3,w6,w4,w1,w0,w2,w33],[w21,w3,w19,w4,w1,w0,w2],[w21,w3,w19,w1,w0,w2],[w21,w3,w4,w26,w1,w0,w5,w2],[w13,w95,w3,w4,w0,w2],[w13,w74,w3,w4,w0,w2],[w13,w40,w4,w1,w0,w2,w9],[w13,w10,w3,w7,w1,w0,w2],[w13,w10,w4,w1,w0,w2,w9],[w13,w3,w7,w1,w0,w2,w9],[w13,w3,w81,w1,w0,w2],[w13,w3,w168,w1,w0,w2],[w13,w3,w29,w1,w0,w2],[w13,w3,w58,w1,w0,w2],[w13,w3,w41,w1,w0,w2],[w13,w3,w19,w1,w0,w2],[w13,w3,w4,w35,w0,w2],[w13,w3,w4,w157,w0,w2],[w13,w3,w4,w22,w0,w2,w92],[w13,w3,w4,w53,w0,w2],[w13,w3,w4,w1,w0,w105,w2],[w13,w3,w4,w1,w0,w73,w2],[w13,w3,w4,w1,w0,w181,w2],[w13,w3,w4,w1,w0,w63,w2],[w13,w3,w4,w1,w0,0xfffff3f300000000,w2],[w13,w3,w4,w1,w0,w2,0xffffffff00000c0c],[w13,w3,w4,w1,w0,w2,0xffffffff00004444],[w13,w3,w4,w1,w62,w2],[w13,w3,w4,0xf0f0f4f4f0f0f4f4,w0,w2],[w13,w112,w4,w1,w0,w2],[w13,w4,w1,w0,w31,w2,w9],[w13,w4,w1,w0,w16,w2,w9],[0xeeee0000aaaa,w3,w6,w4,w1,w0,w5,w2],[w56,w80,w3,w4,w12,w2],[w56,w10,w4,w1,w0,w5,w2,w9],[w56,w3,w7,w6,w1,w0,w2],[w120,w10,w4,w1,w0,w5,w2,w9],[w127,w3,w7,w4,w1,w0,w2],[w127,w3,w6,w4,w1,w0,w5,w2],[w127,w4,w1,w0,w5,w2,w9],[w155,w3,w6,w4,w1,w0,w5,w2],[w27,0xffffffff0000,w3,w4,w1,w0,w2],[w27,w10,w3,w6,w4,w1,w0,w5],[w27,w60,w3,w4,w1,w0,w5,w2],[w27,w3,w162,w4,w1,w0,w2],[w27,w3,w7,w6,w1,w0,w2],[w27,w3,w29,w4,w1,w0,w2],[w27,w3,w6,w4,w1,w0,w5,w9],[w27,w3,w6,w4,w1,w0,w16,w2],[w27,w3,w6,w4,w1,w0,w50,w2],[w27,w3,w42,w4,w1,w0,w5,w2],[w27,w3,w19,w4,w1,w0,w2],[w27,w3,w19,w1,w0,w2],[w27,w3,w4,0xccccffffcccc0000,w1,w0,w2],[w27,w3,w4,w8,w1,w0,w2],[w27,w4,w8,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 1803 [0xe6033291df3011e0,0xc135220230022000,0xb005b02c2c691df2,0x1eab2e47d0e41ad5,0xb1eab0e47d3e43e7,0x20e4b00e71e324b4,0xbd5662b2b010e84b,0xeab05e4190118801,0xbfc101004e44e02,0x16e013e044e12e0,0xab2e4cc9e490331e,0xeab0e4cc3e43e31e,0xdf011e31ec80f611,0x12e04b0331dcc3b1,0x10e02d5e00e802e,0x1df4cc42e4b21e10,0x72731f2e721cc23b,0x524b1010f2731f2e,0x110f526c6c2bb1df,0x10046e06eab4e088,0x43e5b1e00e5b0110,0x7e094e011002d014,0x10f114401002e9,0x11e0112e0336e0bd,0x601441481df5c00e,0xe26f000e26f1e086,0xf20f01e5c9d5c001,0x3e5c00992e05c90,0xbb01440e07d1df5c,0xf0d3f05c5c0e05bb,0x5cf3f5c5c5d2e0c3,0x3313e08d00b3f00,0x3b01440e0502df5c,0xe5c003009900553b,0x61f5e0cd0004f001,0xc0e164f410e0b0f0,0xe14a7f4110e412e0,0x1e1448e011e08e51,0x4e19e00b0e8aaf8,0xe141681df12e080,0x440e10e095f001e5,0x70e07e1df0e082e0,0xe11e018d1df113e,0x5f100e14e53e1df5,0x50011e01100e5119,0x1e01602df11330e1,0xdf002e5522df50e1,0x52e11e02e70e0e12,0x932df51e2733003e,0x17e05001e24e05e5,0x5e51e4381df400e,0xf5e3b0e50e02e70e,0xdf3b08efb1e430d,0x430df00e17e02e83,0x1e8c0e06e8c581df,0x291f2560e08c8c60,0x21e5004b220e4b2,0x21e07ebb8b8b112e,0x20e02b03e4b5e03e,0x1e5c4e20e5c11e02,0x240f40f0e608e2b,0xb03e2b5c1e02b2b0,0xc00e11e011ae02e2,0xe2b6601441481df5,0x2281f1e00e62e00,0x2c691df2c2c11010,0xdf6c0e25b005b02c,0x1f2e26c2e2b6c5b1,0x4e05b06c6c000e27,0xb5e21e07eac5b5b2,0xe17e0661e200bea,0xe05e51e4381df40,0x4b5a1df1e50e02e7,0x2e4b2e2dd4b2b2b6,0x6c20e54d525202e2,0xf2e4b224bc0f226c,0xf1c0f52b2b65a1d,0x5e76eabd0f10014d,0x1df2cabab424f3e4,0xf921105b202c1479,0xbd6f2e3bb6f1e2a2,0x8b0e3b220035b0e3,0x22df11e5b03e932e,0xe23e932e04e3bf,0x9e05566014412c9e,0x172e04e3b1e1002c,0x3e08eac73301ea3e,0xd31df00115001e2,0x12e05b000e3b5b0e,0xe23e05e2b5b5b1,0xb20791df2c2c110e,0xdf6eac5b5b330e05,0x5b003e5b1e0ac532,0xb5b2030e02e3b15b,0x59e18e71e1ce7005,0x3fe402fe75e104fe,0x1fbaf344f0e3ae80,0x7023e00e3301dfa,0x114e034f2e0602b,0xf32310010322710,0xd1001c1f2015b31e,0xddc61df814410e30,0x2023374f359f0e38,0xf33020d20c1f50f0,0x62b2772340f14f40,0x24e39e233e20e4b6,0xe321f19e2b5e3de,0xf54fe0f2c05b102,0x2f254f3269f31005,0x3000d0e321f376f7,0xe6291df320e30d1e,0xf30d5e2b335e230,0x602fe239e633e234,0x19e2b340f40f0d1e,0xe417fe732069f2c0,0x2eabde419fe71e6d,0x40e142eac2e12216,0xe12e21e3b40e11e,0x8b3e02e3b00e26e0,0xe10e21e94e3b14e,0x1e202200303e200,0x601afe23e3b1e24e,0xe81afe29e2b1e00e,0x2f7e24e307fe204f,0x5bad5b96f1e64e2a,0x3fe407fe7ae29e2b,0x204fe51cfe2ae2b0,0xe602fe236e26e38e,0x22e122e19e2b1e31,0x600fe14e2a6f04fe,0x6f00fe2ae822e11e,0x41001e600fe14e2b,0x22e122e11e864f41,0x11e6001e6de10afe,0xe3b1930df930df8,0xfb1e330df3b3bc6f,0x2c22b2f1e27e3dbe,0xd6f1e29e3d7e2b1e,0x2e70e29e2b3e2c22,0x9e44e70e2de2b7e4,0x5e600fe45e7de2b,0xf40f2e25c5c3e60,0xe122e19e2b8e26f4,0x9fe71e6de10afe22,0xe409fe71e60afe40,0x441e922001eab0af,0x5b81e13b3ba6f3b1,0xe3b881e5bc6f1e,0x2a2f2932e8b6eac0,0x3bb2f3b3b2111e92,0x310e0111e2335b0e,0xe4b02fea11fe8002,0x14e4c1770e135e1a,0xdb83e13e7110e700,0xe06ebb100224e020,0xe2002e2b2e079f3,0xe20110208b21e020,0xb0e00e28b8b21e01,0x1e33e05cf4b202e4,0xe5b13e30e06e2b,0x31e02015b1201033,0x36e0330021e02203,0x2f2e0c0f0814013e,0x1b1b0e00e1b2e0e,0xe2b31e2114e23322,0x622000e2c2f06e32,0xed000e5b13e6f6,0xe6f4cf0ed0201033,0xe011231b3321f330,0x291df33e22e30020,0xe1b5e2b005e230e6,0xe602fe239e636e21,0x2203e309e2b1e1b1,0x331e013e04e20e0,0x202e24e32202011e,0xe0103e31e0222e0,0xd2912df0200e7229,0x7021e3e2fce3004,0x550021e52e03b05,0x3b0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w27,w4,w1,w0,w16,w2,w9],[w114,w3,w7,w4,w1,w0,w2],[w114,w3,w6,w4,w1,w0,w5,w2],[w114,w4,w1,w0,w16,w2,w9],[w138,w3,w7,w4,w1,w0,w2],[w138,w3,w6,w4,w1,w0,w5,w2],[0xffffffff0000,w3,w4,w1,w0,w2],[w77,w11,w3,w7,w4,w1,w0,w2],[w77,w11,w3,w4,w1,w0,w5,w2],[w77,w3,w7,w4,w1,w0,w2],[0x44004400000000,w3,w6,w4,w1,w0,w5,w2],[0x44004400440044,w4,w1,w0,w5,w2,w9],[0x440044cccccccc,w3,w4,w1,w0,w5,w2],[0x50005000500050,w4,w1,w0,w5,w2,w9],[w102,0xaa00aa00ff00ff00,w3,w4,w1,w5,w2],[w102,w3,w7,w4,w1,w0,w2],[w102,w3,w6,w4,w1,w0,w5,w2],[w102,w4,w1,w0,w111,w5,w2],[w102,w4,w1,w0,w5,w2,w9],[w32,w38,w3,w4,w1,w0,w5,w2],[w32,w28,w3,w6,w1,w0,w5,w2],[w32,w10,w3,w6,w4,w1,w0,w5],[w32,w3,w57,w6,w1,w0,w5,w2],[w32,w3,w7,w6,w1,w0,w5,w2],[w32,w3,w7,w6,w1,w0,w2],[w32,w3,w6,w4,w1,w0,w5,w9],[w32,w3,w6,w4,w1,w25,w5,w2],[w32,w3,w6,w4,w1,w47,w5,w2],[w32,w3,w4,w26,w1,w0,w5,w2],[0xcc00cc00880088,w3,w42,w4,w1,w0,w5,w2],[w108,w10,w4,w1,w0,w5,w2,w9],[w44,w3,w7,w4,w8,w1,w0,w2],[w44,w3,w7,w4,w1,w0,w2],[w44,w7,w4,w8,w1,w0,w2],[w44,w4,w8,w1,w0,w5,w2],[w180,w3,w6,w4,w1,w0,w5,w2],[w180,w3,w4,w26,w1,w0,w5,w2],[w71,w10,w4,w1,w0,w5,w2,w9],[w71,w3,w7,w6,w1,w0,w2],[w87,w3,w19,w1,w0,w2],[w87,w4,w1,w0,w16,w2,w9],[0xff000055ff0000,w3,w4,w1,w0,w2,w9],[w164,w10,w3,w4,w1,w0,w2],[w164,w3,w4,w1,w0,w2,w9],[0xff00aa00aa00aa,w4,w1,w0,w5,w34,w2],[w76,w3,w7,w4,w1,w0,w2],[w76,w3,w6,w4,w1,w0,w5,w2],[w76,w4,w1,w0,w5,w2,w9],[0xff00cc00ff0000,w3,w6,w4,w1,w0,w5,w2],[w14,0xff00ffff00ff00,w3,w4,w1,w5,w2],[w14,w80,w3,w4,w22,w5],[w14,w80,w3,w4,w22,w5,w2],[w14,w74,w3,w4,w5,w2],[w14,w89,w7,w4,w1,w0,w2],[w14,w11,w3,w7,w4,w1,w0,w2],[w14,w11,w3,w4,w1,w0,w5,w2],[w14,w38,w3,w4,w1,w0,w5,w2],[w14,w28,w3,w6,w1,w0,w5,w2],[w14,w28,w4,w1,w0,w5,w2,w9],[w14,w10,w3,w7,w4,w1,w0,w2],[w14,w10,w3,w6,w4,w1,w0,w5],[w14,w60,w3,w4,w1,w0,w5,w2],[w14,w3,w94,w4,w1,w0,w5,w2],[w14,w3,w20,w7,w1,w0,w2],[w14,w3,w57,w6,w1,w0,w5,w2],[w14,w3,w7,w6,w1,w0,w5,w2],[w14,w3,w7,w6,w1,w0,w2],[w14,w3,w7,w4,w8,w1,w0,w2],[w14,w3,w7,w4,w1,w0,w2,w9],[w14,w3,w7,w4,w1,w0,w2,w17],[w14,w3,w7,w4,w1,w47,w2],[w14,w3,w7,w4,w1,w2,w30],[w14,w3,w6,w4,w1,w0,w5,w9],[w14,w3,w6,w4,w1,w25,w5,w2],[w14,w3,w6,w4,w1,w47,w5,w2],[w14,w3,w42,w4,w1,w0,w5,w2],[w14,w3,w4,w26,w1,w0,w5,w2],[w14,w3,w4,w1,w5,w148],[w14,w7,w4,w8,w1,w0,w2],[w14,w4,w8,w1,w0,w5,w2],[w14,w4,w1,w0,w5,w34,w2],[w61,w28,w4,w1,w0,w5,w2,w9],[w61,w3,w109,w4,w1,w5,w2],[w61,w3,w109,w4,w1,w5,w2,w9],[w61,w3,w7,w4,w1,w0,w2],[w61,w3,w7,w4,w1,w0,w2,w9],[w61,w3,w6,w4,w1,w0,w5,w2],[w61,w3,w6,w4,w1,w0,w5,w9],[w61,w3,w42,w4,w1,w0,w5,w2],[w61,w4,w1,w31,w5,w2,w9],[w118,w3,w7,w4,w1,w0,w2],[w118,w3,w7,w4,w1,w0,w2,w17],[w136,w3,w7,w4,w1,w0,w2],[w136,w3,w6,w4,w1,w0,w5,w2],[0xff00ff00ff00aa,w3,w4,w1,w5,w2],[0xff00ffff00ff00,w3,w4,w1,w5,w2],[w113,w24,w3,w6,w4,w0,w5,w2],[w113,w24,w3,w4,w0,w5,w2],[w113,w3,w7,w6,w1,w0,w2],[w165,w3,w6,w1,w0,w5,w2],[w169,w10,w3,w4,w1,w5,w2],[w169,w3,w4,w1,w5,w2,w9],[w95,w3,w7,w4,w0,w2],[w95,w3,w6,w4,w0,w5,w2],[w95,w4,w0,w31,w5,w2,w9],[w84,w3,w6,w4,w0,w25,w5,w2],[w84,w3,w6,w4,w0,w5,w2],[w66,w24,w3,w6,w4,w0,w5,w2],[w66,w24,w3,w4,w0,w5,w2],[w66,w3,w7,w6,w1,w0,w2],[w74,w3,w7,w4,w0,w2],[w74,w3,w7,w4,w0,w2,w30],[w74,w3,w6,w4,w0,w5,w2],[w74,w3,w51,w4,w0,w5,w2],[w106,w3,w4,w22,w0,w5,w2],[w106,w3,w4,w0,w5,w2],[0x1010505010105050,w7,w4,w8,w1,w0,w2],[0x1010505010105050,w4,w8,w1,w0,w5,w2],[w36,w3,w7,w4,w1,w0,w2],[w36,w3,w4,w1,w0,w5,w2],[w36,w7,w4,w8,w1,w0,w2],[w36,w4,w8,w1,w0,w5,w2],[0x1155115500000000,w126,w3,w4,w1,w0,w5,w2],[0x1155115500000000,w3,w4,w1,w0,w5,w2],[w89,w20,w7,w1,w0,w2],[w89,w7,w6,w1,w0,w2],[w89,w7,w4,w1,w0,w2,w30],[w24,w3,w7,w6,w1,w0,w5,w2],[w24,w3,w7,w6,w1,w0,w2],[w24,w3,w7,w1,w0,w2],[w24,w3,w6,w4,w0,w5,w48,w2],[w132,w11,w3,w7,w4,w1,w0,w2],[w132,w11,w3,w4,w1,w0,w5,w2],[w150,w3,w20,w7,w0,w2],[w150,w3,w7,w6,w1,w0,w2],[0x33223322ffaaffaa,w3,w6,w4,w1,w0,w5,w2],[0x3322ffaa3322ffaa,w3,w7,w4,w1,w0,w2],[w98,w3,w6,w4,w1,w0,w5,w2],[w98,w3,w4,w1,w0,w5,w16,w2],[w98,w3,w4,w1,w0,w5,w2],[w117,w3,w6,w4,w1,w0,w5,w2],[w117,w3,w4,w1,w0,w5,w2],[w96,w3,w4,w1,w0,w5,w2],[0x3333777700000000,w3,w4,w1,w0,w5,w2],[w11,w3,w20,w7,w1,w0,w2],[w11,w3,w7,w6,w1,w0],[w11,w3,w7,w6,w1,w0,w2],[w11,w3,w7,w4,w22,w1,w0,w2],[w11,w3,w4,w8,w1,w0,w2],[w11,w3,w4,w22,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 2231 [0xd0c2fbc2e01ea002,0xe2b010022ae0300e,0x220020e007f2e06,0xa0020e0210e01120,0x226e07e5b2e01e,0xe60e099f3e06ebb1,0x3e0202e4b0022000,0x1e32e060507023e3,0x2e2b9e32e0202e2,0x4b6f0f508f82e1b0,0x50caf8d2fe1f00,0x3ebb12e4b6100156,0xe5f0f60e5d9f53b5,0x51df6b00564b03f0,0x5b005ba0530df143,0xecb7e011e22df11e,0xdfae0be6b1e0442,0x3b52f1e16b6b0053,0x31df6b05e152e04e,0xe15e03b0aa3e0c,0x100e45b5b251df5b,0xb600bbbb63e06601,0xa014351df16b110b,0xa08800e52e5b005b,0x3ea0e5b5e0aa32df,0x1e3b0d22df11e5b0,0x1101ea0e5b080e0,0x117fa81001868a10,0x828f113fa18f15b8,0xdd371df0038f0b68,0xf01001656f660f80,0x1f1440e80dd451d,0x613f89f7cffd1e0b,0xe0b01f0e894f49f6,0x30dfdaf5b10b30f1,0x1f0e828f889f17f3,0x868a88f41df884f0,0x5b6c41df86b0130f,0x3b8101001aa0f1f,0x3ebb1ce4b03b3b0,0xbb4f6002e5091df0,0xe564b4b27f0e51e3,0x3ebb14e4b113b1,0x529f1e51e3b2e1df,0xe54ba4f55e9f0e,0xbb3e4bbb58da0f50,0xdf003b013b3b235e,0xe54b9cf3b5a12,0x3b1e53bcdf9f3b55,0x681a41df881163b5,0x4c5e10e080102fcb,0xe4c0012eab1ab10e,0x6e385e11e4c22110,0xe2bde3b2b1e38e2b,0xb9b0eac09e2b1e35,0x5e0aa3e8b3e02009,0xb3e8b0e04e6b7e8b,0x8b0e07e6bae8b7e6,0xe6b3e8b0e04e6b9e,0xac003b58ebb1e4b7,0xb19e4baa02ebb3b5,0xb86f00552b0062e2,0xb664b4b23f0e51e3,0xca23f33f2f4f2b62,0x3fac86facaaca4ea,0xe4b0eaaca0eacbd3,0xb882ea0037f2b61,0xffea0b0b4e7b6efb,0xe82ea7e805fe1c0,0x5e86ea1b07e83e0c,0xa03fe7b00fe65efb,0x15e1b1e643f09e,0xb553b53ebb15e4b1,0x1e504ebb4bb1f553,0xe5d1f51f0086508f,0x8a1001108005caf1,0xf86b1012fa100186,0x5b122f8610011012,0x15b168122fa18f0e,0x6e54e8c168100110,0xbab2e82e50ebb0e8,0x618bbbb0e80b2e8a,0xf471df00ba1df1e,0xdf0100161b653f0c,0x14411e0b003ff51,0x622f45fb1f6cf880,0xe0be3f88d1ff6f6,0x10010800e80b70f,0x1683bf81df003b3b,0xf5f0f08a9f45f8c0,0xebb0e8553b3b86f6,0x803e870f2e82e514,0xe0bbbb60e02e8008,0xf0e5b10043f3ebb1,0xf8828f8645f12fda,0x68a8f41df8847fe3,0xf051df16b11670f8,0xb00fea6b11601a9,0x6e1b2ea7e0bdea2e,0xbb1e4b5d9f53b1e5,0x1e4b3ebb1dd1df00,0x4b6cf5551f52eb5f,0xf003b1e4b05ebb4b,0x4d3b3b235ebbd02d,0xb4b4b53f3b553b3b,0x4b3b507ebb3b3b53,0xe5332df008ebb1e,0x5fcb01003ebb3b3b,0x8cbcb1e07ea1e5b7,0xcb111ebb010010e0,0x6602ebb8113ebb1,0xb6cbc4fcbcbbbbb0,0xcb0af82f08010bbb,0x6b61a41df8811600,0x75fb41df5b5b1c4f,0xb6c41df2ecb82f5b,0x15ea6e5b2ea0af6,0x1e5003ebb15e4b10,0xe0564b05f0e51e6,0x1004b6dcf7af8f0f,0x24e52e2b15e4b100,0x4b00564b6af1e50e,0x35f016fea6af561e,0xba00a9e21e1b1e2,0xea5e0b06601e7b1e,0xf1e05e7bbe0b4e02,0xd4fab41f7f11a11d,0x884410e41b11df14,0xb1df4411eab2e122,0x14eab111e7090e4c,0xab0e7d4f3e744771,0xf1e101100102e1ab,0xe10e02e6b082e183,0xe16e6b000e18e04,0x72e07705e24e16e0,0x1e700fce76e410fe,0xe71eab0000fe41e5,0xf52f1ea101e700f5,0x6ab10e0556e0ae48,0xb4ec00fe484f1af8,0x7f6e7556ab84f1ea,0xe147fab0e7ec1e75,0xe411467fab4f7f0,0x232f210e57e2b0e1,0xe33e790e4eaf4412,0x7447712eab000e10,0x2eab7732f767f3e,0xe72afee76e412fe7,0x64e0104e543f2e51,0x3eab0015f0ab4e06,0xb0000fe40043f660,0x1b401e72af5e71ea,0x4eab0e6004fea1b,0x15e7b1b1b006615f,0x11e4f100145e2b8e,0x2fe9b02201e7b25f,0x1b164f21a7f01e80,0x1002e143e05e7b1e,0x1100e52e12e00e51,0x511002e1005012e0,0x2e012e030e04001e,0xb115e02110e05501,0xf5b4e086601445b5,0x2112e042f05b5b11,0x2e012e0886601442,0x5b110a02df000e5b,0x8b0e05bbbb01441e,0xf08b8b77f8be7f0e,0xb114e092f05b5b73,0xf00553b3b01441e5,0x5b5b0e030e0f12d,0xe0acf0b9f5e0b7f,0x5e6b6110e06b06b1,0xe53e16b6b0e5b6e0,0xae5de71e19e73e16,0x41102fe300fe9390,0x42e4b7cfc7f4b114,0x4e0b1f004b400141,0xc9f04b00554e4b,0x3b3b05e5100e5101,0x571df4b4be71df00,0x722728e0df297f01,0x14101961df3e1f2f,0xb0b0e8f71df81e,0x1a5f27276e141f30,0x6e81d4f1e187f63f,0x6f113ee10c3e167f,0x71e80e165f01fe14,0x1e832f8e85af755f,0xaf436ff2f2a3f4b4,0xecf2cf001273a1ff,0x18e5be1770c01df4,0x2e1be500fe15e53e,0x70014e4c11770e13,0xf01773e19e4c110e,0xbb1100220e04e519,0xe01e5009af3e06e,0xf5c11005500550e6,0x5b02c01013f0df72,0x66814411b1001001,0x1000e5c1ea30df55,0xc4f0df5c5c5b5b00,0x10bf1d1024cf5c5,0xf71e46e7beab6d10,0x11210011d0e76f0d,0xdf4e58f0df5e522,0x5af0df550e4b559f,0x681442210012e5b1,0x5b002c5b12e8b886,0x1f111f041df12e3c,0xe52e7001df2e711a,0xf331e5d01df558f3,0x5577001df1e7ef0d,0x1bf0042f0141df00,0xd2f04b070ecf4e3,0x1e3e01df3601df0e,0x3c04b0703c03c03c,0xdf0df8e3401df300,0xb94f201df4b87f77,0x13e34e04c4c74b4,0x4e068f2e003f0814,0x1bf2e0baf501df,0x101df335afef0df3,0xe70112d1f004b700,0xf3ef0df0faf2bf10,0x1e00e32e0100101d,0x50703c5e33b0401,0x1df03358f332e03c,0xf110e70120f3e060,0xc01d]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w11,w3,w4,w1,w0,w16,w2],[w11,w3,w4,w1,w0,w2,w17],[w11,w3,w4,w1,w0,w2,w33],[w11,w4,w8,w1,w0,w2],[w91,w3,w7,w4,w1,w0,w2],[w91,w3,w4,w1,w0,w5,w2],[w177,w3,w7,w4,w1,w0,w2],[w177,w3,w4,w1,w0,w5,w2],[0x3333ffff33330000,w3,w4,w1,w0,w2,w33],[0x3377337700000000,w3,w4,w1,w0,w5,w2],[w126,w10,w3,w4,w1,w0,w5,w2],[w126,w3,0xbbffbbffaaaaaaaa,w4,w1,w0,w5,w2],[w126,w3,w4,w1,w0,w5,w2,w9],[0x33ff33ff22aa22aa,w3,w4,w1,w0,w5,w2],[0x33ff33ff22aa22aa,w3,w4,w1,w0,w5,w2,w9],[0x3f3f3f3f00000000,w3,w7,w1,w0,w2],[0x4040404040404040,w4,w1,w0,w5,w2,w9],[0x4400440044444444,w3,w57,w4,w1,w0,w5,w2],[0x4400440044444444,w3,w4,w1,w0,w5,w2],[0x4444000044444444,w3,w4,w1,w0,w5,w2],[w38,w60,w3,w6,w1,w0,w5,w2],[w38,w60,w3,w1,w0,w5,w2],[w38,w3,w64,w6,w4,w0,w5,w2],[w38,w3,w64,w4,w0,w5,w2],[w38,w3,w7,w6,w1,w0,w2],[w38,w3,w6,w4,w131,w0,w5,w2],[w38,w3,w4,w1,w0,w107,w5,w2],[w38,w3,w4,w1,w0,w54,w5,w2],[w38,w3,w4,w1,w0,w25,w5,w2],[w38,w3,w4,w1,w0,w5,w50,w2],[w38,w3,w4,w1,w0,w5,w12,w2],[w38,w3,w4,w131,w0,w5,w2],[w38,w6,w4,w26,w1,w0,w5,w2],[w38,w6,w4,w1,w0,w5,w2,w9],[w38,w6,w4,w1,w0,w5,w9],[w38,w4,w26,w1,w0,w5,w2],[w38,w4,w1,w0,w5,w2,w9],[0x4444444444004400,w3,w51,w4,w1,w0,w5,w2],[0x4444444444004400,w3,w4,w1,w0,w5,w2],[w173,w3,w19,w4,w1,w0,w5,w2],[w173,w3,w19,w1,w0,w5,w2],[w173,w3,w4,w1,w0,w5,w2],[w28,w3,w6,w1,w0,w25,w5,w2],[w28,w3,w6,w1,w0,w5,w50,w2],[w28,w3,w6,w1,w0,w5,w12,w2],[w28,w3,w51,w1,w0,w5,w2],[w28,w3,w19,w1,w0,w5,w2],[w28,w123,w4,w1,w0,w5,w2],[w28,w124,w4,w1,w0,w5,w2],[w28,w6,w26,w1,w0,w5,w2],[w28,w6,w1,w0,w5,w2,w9],[w28,w6,w1,w0,w5,w9],[w28,w42,w1,w0,w5,w2,w9],[w28,w4,w1,w0,w5,w12,w2,w9],[w166,w4,w1,w0,w5,w2,w9],[w40,w3,w7,w6,w1,w0,w2],[w40,w7,w4,w8,w1,w0,w2],[w40,w7,w4,w1,w0,w2,w9],[w40,w6,w4,w26,w1,w0,w5,w2],[w40,w6,w4,w1,w0,w5,w2,w9],[w40,w6,w4,w1,w0,w5,w9],[w40,w4,w8,w1,w0,w5,w2],[w40,w4,w26,w1,w0,w5,w2],[w40,w4,w172,w0,w5,w2,w9],[w40,w4,w1,w0,w5,w34,w2],[0x5500550000000000,w3,w4,w1,w54,w5,w2],[0x5544554455005500,w3,w6,w4,w1,w0,w5,w2],[0x5555000000000000,w3,w4,w1,w0,w90,w2],[0x5555005500000000,w3,w4,w1,w0,w5,w2],[0x5555444455550000,w3,w6,w4,w1,w0,w5,w2],[w10,0x5f005f000f000f00,w3,w4,w1,w5,w2],[w10,w60,w3,w6,w1,w0,w5],[w10,w170,w3,w4,w1,w0,w12,w2],[w10,w3,0xaaff0000ffff0000,w4,w1,w0,w2],[w10,w3,w64,w4,w0,w5,w2],[w10,w3,w20,w7,w1,w0,w2],[w10,w3,w57,w4,w1,w0,w5,w2],[w10,w3,w183,w4,w1,w0,w5,w2],[w10,w3,w7,w6,w1,w0],[w10,w3,w7,w6,w1,w0,w5],[w10,w3,w7,w6,w1,w0,w2],[w10,w3,w7,w4,w1,w0,w54,w2],[w10,w3,w7,w4,w1,w0,w18,w2],[w10,w3,w7,w4,w1,w0,w12,w2],[w10,w3,w41,w4,w1,w0,w5,w2],[w10,w3,w6,w4,w1,w0,w54,w5],[w10,w3,w6,w4,w1,w0,w25,w5],[w10,w3,w6,w4,w1,w0,w5,w50],[w10,w3,w6,w4,w1,w0,w5,w12],[w10,w3,w6,w4,w1,w0,w5,w30],[w10,w3,w6,w4,w1,w0,w5,w33],[w10,w3,w51,w4,w1,w0,w5,w2],[w10,w3,w19,w4,w1,w0,w5,w2],[w10,w3,w19,w1,w0,w5,w2],[w10,w3,w4,w140,w0,w5,w2],[w10,w3,w4,w175,w0,w5,w2],[w10,w3,w4,w53,w0,w5,w2],[w10,w3,w4,w1,w145,w5,w2],[w10,w3,w4,w1,w0,w5,w141,w2],[w10,w3,w4,w1,w0,w5,w167,w2],[w10,w3,w4,w1,w0,w5,w103,w2],[w10,w3,w4,w1,w0,0xffff5500ffff0000,w2],[w10,w3,w4,w1,w0,w139,w2],[w10,w3,w4,w1,w62,w5,w2],[w10,w3,w4,w1,w184,w5,w2],[w10,w3,w4,w1,w147,w5,w2],[w10,w123,w4,w1,w0,w5,w2],[w10,w124,w4,w1,w0,w5,w2],[w10,w20,w4,w1,w0,w5,w2,w9],[w10,w109,w4,w1,w0,w5,w2,w9],[w10,w7,w4,w8,w1,w0,w2],[w10,w7,w4,w1,w0,w2,w9],[w10,w6,w4,w26,w1,w0,w5],[w10,w6,w4,w26,w1,w0,w5,w2],[w10,w6,w4,w1,w0,w5,w9],[w10,w4,w8,w1,w0,w5,w2],[w10,w4,w26,w1,w0,w5,w2],[w10,w4,w99,w1,w0,w5,w2,w9],[w10,w4,w1,0xfafafafaaaaaaaaa,w0,w5,w2],[w10,w4,w1,w0,w111,w5,w2],[w10,w4,w1,w0,w5,w34,w2],[w10,w4,w1,w0,w5,w12,w2,w9],[0x5555555500005050,w3,w4,w1,w0,w5,w2],[0x5555555500005500,w3,w4,w1,w0,w5,w2],[0x5555555500550000,w3,w4,w1,w0,w5,w2],[0x5555555544004400,w3,w4,w1,w0,w5,w2],[w85,w3,w7,w4,w1,w0,w2],[w85,w3,w4,w1,w0,w5,w2],[0x5555555550500000,w3,w4,w1,w0,w5,w2],[w163,w3,w7,w4,w1,w0,w2],[w163,w3,w6,w4,w1,w0,w5,w2],[w137,w3,w7,w4,w1,w0,w2],[w137,w3,w6,w4,w1,w0,w5,w2],[w137,w3,w4,w1,w0,w46,w2],[0x5555ff550000ff00,w3,w4,w1,w0,w5,w2],[w60,w3,w6,w1,w0,w5,w2],[w60,w3,w4,w1,w0,w5,w12,w2],[w60,w4,w1,w0,w5,w2,w9],[w171,w4,w1,w0,w5,w2,w9],[w3,w94,w6,w1,w0,w5,w2],[w3,w94,w4,w1,w0,w125,w5,w2],[w3,w94,w4,w1,w0,w5,w12,w2],[w3,w162,w4,w1,w0,w12,w2],[w3,0xaaaaaaaaffffffaa,w4,w1,w0,w5,w2],[w3,0xaaaaeeeeaaaaaaaa,w6,w4,w1,w0,w5,w2],[w3,w123,w7,w4,w1,w0,w2],[w3,w123,w6,w4,w1,w0,w5,w2],[w3,0xaaeeaaeeaaaaaaaa,w6,w4,w1,w0,w5,w2],[w3,w124,w7,w4,w1,w0,w2],[w3,w124,w6,w4,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 1937 [0x3e311e00ea0221e0,0xe3081f1e01e300,0x33001df0011e0f0f,0xe61e0baf03001bf0,0xe0baf00e30011e01,0xcf90e0103e334f31,0xe1fb12df0500e702,0x7e3d01df4e300d9f,0x11df2e3e01df68f,0x111df00e9f05070,0x55052bf1e505d0,0x1100224e010051f,0x511df4e06081401,0x8b003c3c000e3c0,0x411df08b8b311df0,0x8140101121e011e0,0xc000e3c1e014e060,0xe8b2e0611df03c3,0x3e06ebb1100226e0,0x55000e60e0711df,0x1e60e04e5defb3e,0xf0300220011e03e6,0x10012e5b11e0811d,0xb5b1e6b02205e6b6,0x6b1e8b911df8b8b6,0x6b01106b1001106b,0x2205e6b61161001,0xcb0eac09f09f2e6b,0x1106fe78016b6b1e,0x1e1ceab6e79e46e7,0xa11e02e42e04eac,0xaa003b6e06ea0e0a,0x22e05e3b2e20e0,0x11731df931df3bf1,0x4eb1df5e00e15b90,0xdf0e05b104731df4,0x80f31df0104101c1,0x4bf40114e01e15e0,0x80d61df0e31df104,0xe0c11df0992e00e1,0x5b4011931df2e13,0xdf800f31dfa922df,0xd27416b8a81caa22,0xe0522032b2b62a03,0xf145e055aa00e140,0xfdb19011eb1df13b,0x5b5b110e00e1fb1d,0x1df0c1df10e5bc5f,0x1df09110012e8b7f,0xdf10e01e9000e9c1,0xb00e93e0922df1c1,0xe93e0aa2c1df11e5,0x3b8e06ea1e0a0a14,0x3b2e20e020202021,0x3e020020e024e05e,0xe020026e05e3b2e2,0x32d5f102415bfa0,0xe0a4e03ea0e078f1,0x20e024e05e3b6e25,0x12e01e62e24e0211,0xe14e04ea3e0200e,0x40010afe9aa003b0,0x106fe93e012f00cb,0x5f0cb17f5bfcb144,0x101414141e10e0fd,0x5f00cb0cb78f0400,0xe178f30e2ce91e07,0x4144e03e143e0aa1,0x1102e13e01e810e,0xce740e01e13e06bf,0xe52e12e00e50e1,0x40e12e05012e011,0xe06bf00e1001046e,0x1100e410eb5f0013,0x413e40e10e00e414,0xe16bf00e100411,0xe04001e50e18e741,0x11e0a012e012e030,0xe13e02e42e10e021,0x3300ea00ae12ea00,0x1e22e031e09eac7,0x1dfa0a32df000ea0,0xa01881a3b3b2e0c3,0x665b0532df0e05b,0xb110e020e0d31df0,0x3310e21e09ebb5b5,0xb1e6b028b8b20e01,0xedb4e6b3e25e1dbd,0x9c5f5b5b116b2e10,0xb5b336e0295b003e,0xdf000e5b1e07e6b5,0x17e00e1c04e102c1,0x1f741df32e188f3e,0x8ca21df3e8c1e131,0x1441e148c8c88f8c,0x19c1df18f1101041,0x1df00998f0db1eeb,0x14412e90042f006,0xc21df00eb0321df,0x21df08e9d21df1e9,0xeb07bf01440c1f02,0xeb13f521dfeb1441,0x300ca1df1e0414eb,0xf2e90e0f21df3e03,0x400c1f621df1e062,0x411335e0eb8bf001,0xf00e92e080a8f014,0xf00eb4002e15e098,0x1df321df800e5f22,0xbf031df56655638b,0x131df522039b1df7,0x32831df350db08bf,0x321dfa9bf821df21,0x2f621df241521dfa,0x410a1821df8bf216,0x10edb881162f033,0xe10db330db3310,0x3b1e2db331e062f2,0xe02062f21e02207e,0xe11e08e3b4e15,0x1e08e3b4e10d22df,0x1e08e3b4e10e02e1,0xe00e6b04e10e00e1,0xe2a00201e11e0114,0x210101552102e101,0x8e04e6b5b5b880e0,0xb1eeb6c6c225b5b2,0x221eeb226c4e25e6,0xe11e08e3b4e10e0,0x8e3b5e1b32dfdbdb,0x3b4e10e0a2e10edb,0xb5b011e00e11e08e,0xe05b5b25e02e3b25,0xe5b7e01ea5b5b011,0xe010db88f0e1aa0,0x44136e5b1e0a02df,0xf440e90e05bbbb01,0xf099a21df0e0031d,0x2e0e5f1196e0c21d,0x8f08b8b88f0e8b01,0x90011003e5b3e09,0xe0113bf1099d21df,0xbf15bc5f5b5b4e90,0xe998f0911002e8b9,0x3b3b0144137e5b00,0xf0993e0f12df0055,0xe0131df445e0f21d,0xe93e0a22df113e93,0xaa10e011002e1aa4,0xb5b5b881e01e12e0,0xe0880aa32dfa01e6,0x1e00e6b0e5b4e012,0x553b3b02775b5b33,0x5b0e016e0532df00,0xe09e3b7e71e213e,0x4e6b5b5b111e021,0xe2b5b5b111e0228e,0x5e6ba110e02b4e08,0x4422114e00e5b8e0,0x531df5b6e086601,0x31df05b5b231df0e,0x5566014422112e03,0xf00431df05b5b7e0,0xe05e0c4e13e0631d,0x4e06eb5f115e0214,0x11881008c8c60e06,0x20202e2115e01ba0,0x13310022000e66e0,0x222e028b8b20100,0xbb1eeb1e21e68b5e,0x4e91eebdbdb1e29e,0xfdb0e93bf9901100,0xdf52252311dbdbc5,0xb6e922aa11001831,0x32dfa2e13edbc5fd,0xb1c1c4e10e91e2ab,0x1b1b1e090e02ed,0x1016800e11e00e3,0x221e3020523bb1df,0x2e533223e5336c6c,0x222e09e51e4b1e02,0x22e0310e01125b00,0x20100223e0220220,0xb002000e23e0202e,0xa5b00a0010e01125,0xe09f2e0810e011,0xe06eb5f1e5b3e060,0xb00acb3b008c8c61,0x10e011a5]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w3,0xafafffffaaaaaaaa,w4,w1,w0,w5,w2],[w3,w64,w6,w4,w0,w5,w2],[w3,w64,w4,w0,w5,w2],[w3,w158,w7,w4,w1,w0,w2],[w3,w158,w4,w1,w0,w5,w2],[w3,0xbbffbbffaaaaaaaa,w4,w1,w0,w5,w2],[w3,w49,w7,w6,w1,w0,w5,w2],[w3,w49,w7,w6,w1,w0,w2],[w3,w49,w7,w1,w0,w2],[w3,w49,w6,w4,w88,w0,w5,w2],[w3,w49,w4,w88,w0,w5,w2],[w3,w20,w7,w8,w1,w0,w2],[w3,w20,w7,w1,w0,w2,w9],[w3,w20,w7,w1,w0,w2,w17],[w3,w20,w7,w1,w0,w2,w30],[w3,w20,w7,w45,w0,w2],[w3,w143,w7,w1,w0,w2],[w3,w143,w6,w1,w0,w5,w2],[w3,0xc8c8c8c8c8c8c8c8,w7,w1,w0,w2],[w3,w133,w4,w1,w0,w5,w2],[w3,w133,w4,w1,w0,w5,w2,w9],[w3,w57,w6,w1,w0,w5,w2],[w3,w57,w4,0xeeaaeeaaeeeeeeee,w1,w0,w5,w2],[w3,w57,w4,w1,w0,w5,w2,w9],[w3,w57,w4,w1,w47,w5,w2],[w3,w183,w4,w1,w0,w5,w2],[w3,w130,w6,w4,w1,w0,w5,w2],[w3,w115,w7,w1,w0,w5,w2],[w3,w115,w7,w1,w0,w2],[w3,w176,w4,w1,w0,w5,w2],[w3,0xccc0ccc0ccc0ccc0,w7,w1,w0,w2],[w3,w7,w178,w4,w1,w0,w2],[w3,w7,w58,w1,w0,w2],[w3,w7,w6,w19,w1,w0,w2],[w3,w7,w6,w8,w1,w0,w2],[w3,w7,w6,w26,w1,w0,w2],[w3,w7,w6,w22,w1,w0,w5,w2],[w3,w7,w6,w22,w1,w0,w2],[w3,w7,w6,w1,w110,w0,w2],[w3,w7,w6,w1,w45,w0,w2],[w3,w7,w6,w1,w88,w0,w2],[w3,w7,w6,w1,w0,w31,w2],[w3,w7,w6,w1,w0,w18,w2],[w3,w7,w6,w1,w0,w25,w5,w2],[w3,w7,w6,w1,w0,w25,w2],[w3,w7,w6,w1,w0,w47,w2],[w3,w7,w6,w1,w0,w5,w9],[w3,w7,w6,w1,w0,w16,w2],[w3,w7,w6,w1,w0,w50,w2],[w3,w7,w6,w1,w0,w48,w2],[w3,w7,w6,w1,w0,w12,w2],[w3,w7,w6,w1,w0,w2,w9],[w3,w7,w6,w1,w0,w2,w17],[w3,w7,w6,w1,w0,w2,w92],[w3,w7,w6,w1,w0,w2,w30],[w3,w7,w6,w1,w0,w2,w33],[w3,w7,w6,w1,w0,w9],[w3,w7,w6,w1,w0,w17],[w3,w7,w104,w1,w0,w5,w2],[w3,w7,w104,w1,w0,w2],[w3,w7,w42,w1,w0,w5,w2],[w3,w7,w42,w1,w0,w2],[w3,w7,w42,w1,w0,w2,w9],[w3,w7,0xccccccccc0c0c0c0,w1,w0,w2],[w3,w7,w51,w1,w0,w5,w2],[w3,w7,w51,w1,w0,w2],[w3,w7,w51,w1,w0,w2,w30],[w3,w7,w19,w1,w0,w2],[w3,w7,w19,w1,w0,w2,w17],[w3,w7,w19,w1,w0,w2,w33],[w3,w7,w4,w116,w1,w0,w2],[w3,w7,w4,w68,w1,w0,w2],[w3,w7,w4,w69,w1,w0,w2],[w3,w7,w4,w35,w0,w5,w2],[w3,w7,w4,w35,w0,w2],[w3,w7,w4,w22,w1,w0,w2,w17],[w3,w7,w4,w22,w0,w2,w92],[w3,w7,w4,0xf0f0f0f0c0c00000,w1,w0,w2,w17],[w3,w7,w4,w53,w0,w5,w2],[w3,w7,w4,w53,w0,w2],[w3,w7,w4,w53,w0,w2,w30],[w3,w7,w4,w1,w79,w0,w2],[w3,w7,w4,w1,w83,w0,w2],[w3,w7,w4,w1,w0,w122,w2],[w3,w7,w4,w1,w0,0xff33ffffff00ff00,w2],[w3,w7,w4,w1,w0,w54,w2],[w3,w7,w4,w1,w0,w105,w2],[w3,w7,w4,w1,w0,w18,w2,w9],[w3,w7,w4,w1,w0,w182,w2],[w3,w7,w4,w1,w0,w144,w2],[w3,w7,w4,w1,w0,w101,w2],[w3,w7,w4,w1,w0,w90,w2],[w3,w7,w4,w1,w0,w73,w2],[w3,w7,w4,w1,w0,w63,w2],[w3,w7,w4,w1,w0,w82,w2],[w3,w7,w4,w1,w0,w12,w2,w9],[w3,w7,w4,w1,w0,w142,w2],[w3,w7,w4,w1,w0,w2,w23],[w3,w7,w4,w1,w0,w2,0xffffffffffaaffaa],[w3,w7,w4,w1,w0,w2,0xffffffffffccff00],[w3,w7,w4,w1,w0,w2,0xffffffffffffaaaa],[w3,w7,w4,w1,w0,w2,0xffffffffffffff00],[w3,w7,w4,w1,w62,w5,w2],[w3,w7,w4,w1,w62,w2],[w3,w7,w4,w1,w18,w2,w30],[w3,0xcccc0000cccc00cc,w4,w1,w0,w5,w2],[w3,0xcccc0000cccc4444,w4,w1,w0,w5,w2],[w3,0xcccc0000ccccc0c0,w4,w1,w0,w5,w2],[w3,w81,w6,w1,w0,w5,w2],[w3,w81,w4,w1,w0,w16,w2],[w3,w81,w4,w1,w0,w2,w33],[w3,w178,w4,w1,w0,w5,w2],[w3,0xcccc0044cccc0044,w4,w1,w0,w5,w2],[w3,w129,w4,w1,w0,w5,w2],[w3,w168,w6,w1,w0,w5,w2],[w3,0xcccc4444cccc0000,w4,w1,w0,w5,w2],[w3,w52,w29,w4,w1,w0,w5,w2],[w3,w52,w6,w4,w1,w0,w5,w2],[w3,w52,w4,w1,w0,w5,w73,w2],[w3,w52,w4,w1,w0,w5,w16,w2],[w3,w52,w4,w1,w0,w5,w2],[w3,w29,w6,w1,w0,w5,w16,w2],[w3,w29,w6,w1,w0,w5,w2],[w3,w29,w4,w1,w0,w5,w73,w2],[w3,w29,w4,w1,w0,w12,w2],[w3,0xcccc8888cccccccc,w4,w1,w0,w5,w2],[w3,w43,w58,w1,w0,w5,w2],[w3,w43,w6,w4,w1,w0,w5,w2],[w3,w43,w4,w1,w0,w5,w63,w2],[w3,w43,w4,w1,w0,w5,w2],[w3,w55,w4,w1,w0,w5,w2],[w3,w55,w1,w0,w5,w2],[w3,w58,w6,w1,w0,w5,w2],[w3,w41,w6,w1,w0,w5,w2],[w3,w41,w4,w1,w0,w5,w2,w9],[w3,w41,w4,w1,w0,w16,w2],[w3,w41,w4,w1,w0,w2,w33],[w3,0xcccccc00cccccccc,w4,w1,w0,w5,w2],[w3,w97,w4,w1,w0,w5,w2],[w3,w97,w1,w0,w5,w2],[w3,w6,w19,w1,w0,w5,w50,w2],[w3,w6,w19,w1,w0,w5,w2],[w3,w6,w4,w35,w0,w5,w2],[w3,w6,w4,w67,w0,w25,w5,w2],[w3,w6,w4,w67,w0,w5,w2],[w3,w6,w4,w22,w88,w0,w5,w2],[w3,w6,w4,w53,w0,w5,w2],[w3,w6,w4,w1,w0,w154,w5,w2],[w3,w6,w4,w1,w0,w122,w5,w2],[w3,w6,w4,w1,w0,w107,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 3135 [0xe0c5e101e201e100,0xe11c1dfeb1df5e15,0x5e10c1dffb1df4,0xe31df00e102201e8,0xe12c1df01fe101e1,0xe3c1e09e2b11f,0x101100223e03c3c,0xb041df5b3e060814,0xe3c1e0141df05b5,0x8140101121e03c00,0xe09f000e5b7e060,0x5e6b1e5b1e06b00,0xf5c1df6b6b0e5b6e,0xf2401671df00a91d,0xc1df1e172272541d,0xe14101a51df5e13,0xdf241df2727441e8,0xdf3e1ae8341dfdf0,0x83e79e1abfee14c1,0x4be8ef0df7bbf70e,0x1341df14a11df83f,0x1883e7aab11df42e,0x21df17c1df18e56e,0x8f0e513e46e1441a,0xf941df841df5e55,0xe17c1df115511f9,0x1e1488f8c88f2e8c,0x3941df310e42e144,0x3e8c444e8c1311df,0xe3231df1941df133,0x54e71641df77bbf1,0xbe5001df5001df2e,0x2e8abab1e81eb5f1,0xebb2e52e89e50eab,0x6fe506fe4be7880,0xe5de711ae79e4be7,0xaf7f1e402e704e4a,0xe77e1be7abab1e7a,0xbea1e503fe71e1c,0xba41df2ecb118022,0xfb41df6b18810aac,0xb18fdaf00cbc41d,0xf2e0b28f1e0b002e,0x30df11010a0bf41d,0x5ea8051dfdaf80e3,0x1010e8f41df1e822,0x102208ea9c1df0,0xf6bbc1df8ebeb661,0x7e0151df5b00ac1d,0xcebb0e02e60112e6,0xdfae9cc1df3e90e0,0xfe8ccbf5b00e9dc1,0x8c1e05e8c911df00,0xdf02208ea5b3eabe,0x6251df01eeb0e530,0x9e4be7aa5b351df6,0x7e1df00ae8de7ee8,0x51e20e11e00e16e0,0xe41e3dbf344100ae,0x3ae52e793f09fe7e,0xdfe51df010102023,0x1df0d320d1e30221,0x3401df501df1e39a,0x4410e4b662b27723,0xe04e388cf271df81,0x90909090e0909091,0xc21df0e03d1df1e0,0xda1df440059f0e0,0x9f00551df601df2e,0xf1e027f081402e13,0x990e042f0e0c71d,0xe0d21df01e90090e,0x91e002f081404e15,0x1b0fa1df2df1df2e,0xd1df01971df120e1,0xdf10b61df1224e11,0x11e430e1101df561,0x88141e85e1661df,0x2e15e04e10e08810,0xf1df342e0105e100,0x65f7a5f9e73e433e,0xf7ccf7793f7651df,0x1eab00eab1e7de0d,0xe75e47740aba61df,0xb0e42e10e7341df7,0xe010032eab661dfa,0x5d1df2e09900990,0x9f008c0151df117e,0x161df0144118c01,0xda1df1e01100f040,0xfebf010133ff1df3,0x1df8e4c69a1df37b,0x81df1e4c1b1df0b,0x1e74cdd271df4c4c,0xdf03f004b002e4c1,0x7361df62b1df6002,0x5cfb71df00b181df,0x1df0101c7f2d1df0,0xb081df66521df07,0xf171dffcf0271df0,0xe0b01f0b0b88201d,0xf414461df261df12,0xbe3f0b01f0b57f1a,0xf1e89e75e4771e0,0x400870fbe8440e83,0xe90090900102df00,0xb1b00e9006d1df00,0xf771df001b1b1e01,0xba71df00140e1050,0xe06d1df0e0995e0c,0x13f0df00551df115,0x331e023f0084000e,0xe3621df771df0101,0x4133002233cf0df0,0x41e337f8b71df841,0x2f5e73e433302df3,0xbf7793f7651df7f,0x71df5eab776f0df7,0x402df3ea1df40ab8,0xf28bfa71df010133,0xc4b1df6c380e32b8,0x1df4b4b181df2236,0xf006e4c0e4bddb7,0x98f03e90090900c,0xcb40014005e19e,0xf40fce0c4f00845f,0xbbf001bf03e30b1d,0x1700561df2e355f,0x5f008f6f004b40,0x113eab0e05e102fe,0x861df07e800fe0,0x2ee00b00e0b2af04,0xe06af00840012e32,0x9c11df4e903d1df1,0xf2e95d1df996bf2e,0x144050f0e51df098,0xc71df00cb0ebf0,0x71dfcb1441411df,0xb40014141e1cb89f,0xc0dc0dc3e382f00c,0x71df0e0dc04b070d,0x314f1e30331df00c,0x1df1bf2e31b1df3e,0x9f171df4b63f7724,0xc761df4c4c72e4b4,0x2df00dcf004b704,0x1000e11e00e14e06,0x2e02200e11e0203e,0xf12206fe18d1df11,0xe11e00e800e1681d,0x702df001e89e138,0x1e8b0112e00e1b4e,0xcb881df00141e02,0x5f5b000fe90c8f4e,0x781df0144128b5bf,0x5bcb1144111e0cb0,0x400141413e95bf1f,0xe90090900a9f00cb,0xcb40015e9116e01,0x8fe7ae4be7000af0,0x4e0802df00deab30,0xb1e02e60112e04e6,0x3b0c9f006f2e05eb,0x81df1e06eb5f03b0,0x81df2ebb0660d8f9,0xabab881e00bbbbbb,0xabab008ae0b0e8,0x81df03e80088be06,0x60e0bb15fbbbb00a,0x202e202023e3006,0xaf3e30e62e31e22e,0x3e32b662b227722b,0xf4e06002b7002e2b,0x1dfbaf4e06b1df40,0x2b70025e3bcf64,0x2811df1e00e66e06,0x10155005e2b2e32,0x1df551e4b08f53e6,0xa02df1e0be54bf5,0xb8b1df0e8b1e014e,0xb8b741df121008b8,0x6601440e0061df08,0x41df8e3d5e036e08,0xf3e06081401003d8,0x8e80e03e100212d,0x2203e10e0202e11e,0x1dfee1ed1df112e0,0x1e500e10e21e15e,0x1e8be1161df8e10e,0xe0712561df7bbf7,0x8a7f01011e011001,0x412761df3641df1e,0x4e59e200512df2e0,0x200e11e0202e10e0,0x2fe11e1df112e02,0x8e10e01e500e10e2,0x664e01e89e1861df,0xa81df0800882e0,0xf74006600e8403e8,0x51df8e73e477612d,0x3e7a61df2e793f7,0x7712df716e501e50,0x155faf0e53e21e17,0xb61df2e1abfb51df,0x912df005e51773e1,0x1002e2b004e4b4e0,0xdf6e01e5001010e0,0x2b55004e4b4e0b12,0x50010100101002b0,0x5f010100ebb4e01e,0xa8f1eeb4ebb1e3be,0x10016eb004661eb,0x2e8c1e065e082e,0xc12df0ae8c00101,0x3781dfebf3ab1df1,0xb550060e05e56005,0xe50011e5bcbf5b5,0xe12df4e01e50010,0x51e0203e1002e14e,0xbbcaf0ebb663e2ae,0xbe54b471df1210e,0x21e00e66e0f12df0,0x36e04e2b1e02102,0x1001e2c224e3d5e,0x7022df740e600840,0x793f851df8e73e47,0x2df71de57871df2e,0xc01df71e85e27712,0x71df0e122abf20e7,0xf6c6c10fbfae5119,0xe020053881dfa71d,0xe5bcbf5b5b220024,0x664220011e20011,0xe0dcdc00dc5b5b3e,0x941df2e0ab1df5b1,0x5b5b00c71df05b5b,0x4040010111e5bf5f,0xf1e09b0df0600808,0xb00bbbb2e8b01eb5,0x10111e5bc81df5b5,0x550066e06640400,0x10110100d8f04b0,0x221e00e65e01e50,0x10111e5bf5f5b5b0,0x35f660086642200,0xd8f04b00220026e,0xe066422001011010,0xe03e89e200522df2,0x2200e11e0202e11,0xe202fe13e1df112e,0xaf8e11e00e800e10,0xe0622df001e89e1a,0xb00553e00e8060,0x501e53ebb00b81df,0x24e05e4b9e20e01e,0xe23e00e6000e2002,0x200225e01000e607,0x27e78e89e21e00e,0x1f223e04e36e010e,0xe01e313e0330222,0x33221e0100660e2,0xdf0300224e30e64e,0x7e78e8be11e0291,0x1006e2b0e01e24e,0x200e2000e200225e,0xb221e4b0e25e4b7e,0x24b60e24b38f23e4,0x171101e1301104e1,0xe03e22e03e81e31,0xe200225e01006e2b,0x3005b3d130e02000,0xae1df396f5b5b2c1,0x551df5b008e1df2c,0xb010e05b2c2c3d20,0xe2c13d3d015c18b8,0x1441002c2cbe1df2,0x2c2c5b5b01155668,0x2e310e20105b5b00,0xdfde1df2e9ce1df0,0x5b2e900e1b299ee1,0xf332b2b115b1b1b0,0xf33591df44112376,0xb0102c2c05b130e6,0x1df0e25e32130025,0x26c6c212e4b2e2fe,0x91df22491df23662,0xe25b4e24b331e235,0xb0e2c0e21e3c1e64,0xb791df21e8b66225,0x245e0df3e47d7e45,0x77d1e793f5e71eab,0xa3f4cc4424f21eab,0xf4851df4124651df,0xb4a3f3e4d0f7e4d0,0xabcc0e793f5e71ea,0xf22e85e78e8de2ab,0x1131f1a91df2e2ab,0x6abf2e609fe272e8,0x2b77c91df891df1e,0xce41e2bb91df09fe,0x36f2e40441130440,0x2001eab3e31eab24,0x21dfe91df3f91df2,0x4b880e320e1b28,0x1df0e4c2a1df0e4c,0xa1df1e81e70e4c0a,0xdf00511f1df21031,0x132316fe91df2bf0,0x54ea1f1df2e31e25,0xdf231e59f0df511e,0xf23ea3f91df22491,0x1e5af0df5333e271,0x1df2331a1df660e2,0xe4b00fea1e53e24a,0x21e4b1ea1e4b0e21,0xb5e24b0e24b5a1df,0x7a1df0e21e4b8ea5,0x4bcbf4b4b5ea5b00,0xfe24b008a1df220e,0xcbf2e64e23f1df02,0xfe2b5b006a1df1e6,0xb0e02020d1e32308,0x662b27721b1b62f1,0xe30d3e3230d1e32b,0xf4f1df111b33b8f3,0xf1df5f1df4e1822d,0x102201e81e100116,0x80e101e1161df00e,0xe180f5e14261df86,0x1df0e1bb22bb1e82,0x41180f1e1461df36,0xe1005e1661df83f1,0x61df00e102201e81,0x4b21e4b62b101e18,0x410021e4b41c61df,0x616eb7f1dfa922df,0xd61df86]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w3,w6,w4,w1,w0,w54,w5,w2],[w3,w6,w4,w1,w0,w105,w5,w2],[w3,w6,w4,w1,w0,w25,w5,w9],[w3,w6,w4,w1,w0,0xffeeffeeffaaffaa,w5,w2],[w3,w6,w4,w1,w0,w5,w144,w2],[w3,w6,w4,w1,w0,w5,0xffff00ccffff0000,w2],[w3,w6,w4,w1,w0,w5,w101,w2],[w3,w6,w4,w1,w0,w5,w156,w2],[w3,w6,w4,w1,w0,w5,0xffff4444ffff0000,w2],[w3,w6,w4,w1,w0,w5,w90,w2],[w3,w6,w4,w1,w0,w5,w73,w2],[w3,w6,w4,w1,w0,w5,w179,w2],[w3,w6,w4,w1,w0,w5,w50,w9],[w3,w6,w4,w1,w0,w5,0xffffeeeeffffaaaa,w2],[w3,w6,w4,w1,w0,w5,w63,w2],[w3,w6,w4,w1,w0,w5,w82,w2],[w3,w6,w4,w1,w0,w5,w12,w9],[w3,w6,w4,w1,w0,w5,w142,w2],[w3,w6,w4,w1,w0,w5,0xffffffccffffff00,w2],[w3,w6,w4,w1,w0,w16,w12,w2],[w3,w6,w4,w1,w0,w50,w12,w2],[w3,w6,w4,w1,w0,w12,w2,w33],[w3,w6,w4,w1,w62,w5,w2],[w3,w6,w4,w1,w78,w5,w2],[w3,w6,w4,w1,w25,w5,w12,w2],[w3,w6,w4,w131,w0,w5,w2],[w3,w6,w8,w1,w0,w5,w2],[w3,w6,w1,w0,w5,w17],[w3,0xcccccccc00000c0c,w4,w1,w0,w5,w2],[w3,w65,w4,w1,w0,w5,w16,w2],[w3,w65,w4,w1,w0,w5,w2],[w3,0xcccccccc00440044,w4,w1,w0,w5,w2],[w3,0xcccccccc44440000,w1,w0,w5,w2],[w3,w42,w4,w1,w0,w5,w12,w2],[w3,w51,w4,0xeeeeeeeeeeaaeeaa,w1,w0,w5,w2],[w3,w51,w4,w53,w0,w5,w2],[w3,0xcccccccccc88cc88,w4,w1,w0,w5,w2],[w3,w19,w4,w174,w1,w0,w5,w2],[w3,w19,w4,w1,w0,w12,w2],[w3,w19,w174,w1,w0,w5,w2],[w3,w19,w1,w0,w46,w2],[w3,w19,w1,w0,w5,w2],[w3,w19,w1,w0,w12,w2],[w3,0xcccccccccccc0c0c,w1,w0,w5,w2],[w3,w128,w4,w1,w0,w5,w2],[w3,w128,w1,w0,w5,w2],[w3,w151,w4,w1,w0,w5,w2],[w3,w151,w1,w0,w5,w2],[w3,w4,w116,w1,w0,w5,w2],[w3,w4,0xdd55dd55cc00cc00,w1,w0,w5,w2],[w3,w4,w68,w1,w0,w5,w2],[w3,w4,0xeeaaeeaaeeeeeeee,w1,w0,w5,w2],[w3,w4,w69,w1,w0,w5,w2],[w3,w4,w8,w1,w0,w18,w2],[w3,w4,w8,w1,w0,w12,w2],[w3,w4,0xeeeeaaaaeeeeeeee,w1,w0,w5,w2],[w3,w4,0xeeeeeeaaeeeeeeaa,w1,w0,w5,w2],[w3,w4,w26,w1,w0,w25,w5,w2],[w3,w4,w26,w1,w0,w5,w50,w2],[w3,w4,w26,w1,w0,w5,w12,w2],[w3,w4,0xeeeeeeeeeeaaeeaa,w1,w0,w5,w2],[w3,w4,w174,w1,w0,w5,w2],[w3,w4,0xf000f0f0f000f000,w0,w5,w2],[w3,w4,w140,w0,w5,w2,w9],[w3,w4,w35,w0,w46,w5,w2],[w3,w4,w175,w0,w5,w2],[w3,w4,0xf0b0f0b0f0b0f0b0,w0,w5,w2],[w3,w4,w67,w0,w5,w2],[w3,w4,w157,w0,w5,w2],[w3,w4,0xf0f0f0a0f0f0f0a0,w0,w5,w2],[w3,w4,w22,w145,w5,w2],[w3,w4,w22,w0,w5,w148],[w3,w4,w53,w0,w46,w5,w2],[w3,w4,w53,w0,w5,w2],[w3,w4,0xf0f0f0f0f030f030,w0,w5,w2],[w3,w4,0xf0f0f0f0f0a0f0a0,w0,w5,w2],[w3,w4,0xf0f0f0f0f0f0a0a0,w0,w5,w2],[w3,w4,0xf0f0f0f0f0f0f000,w0,w5,w2],[w3,w4,w1,w83,w0,w5,w2],[w3,w4,w1,w121,w54,w5,w2],[w3,w4,w1,w0,0xffaaffffaaaaaaaa,w5,w2],[w3,w4,w1,w0,0xffbbffbb00000000,w5,w2],[w3,w4,w1,w0,w18,w2,w17],[w3,w4,w1,w0,w46,w101,w2],[w3,w4,w1,w0,w46,w90,w2],[w3,w4,w1,w0,w46,w82,w2],[w3,w4,w1,w0,w5,0xffff005500000000,w2],[w3,w4,w1,w0,w5,w141,0xffffaaffaaaaaaaa,w2],[w3,w4,w1,w0,w5,w141,w2,w9],[w3,w4,w1,w0,w5,0xffff00ffaaaa00aa,w2],[w3,w4,w1,w0,w5,0xffff00ffaaaa00aa,w2,w9],[w3,w4,w1,w0,w5,w167,w2,w9],[w3,w4,w1,w0,w5,0xffff0f0faaaa0a0a,w2,w9],[w3,w4,w1,w0,w5,0xffffaaaa33332222,w2],[w3,w4,w1,w0,w5,0xffffaaffaaaaaaaa,w2],[w3,w4,w1,w0,w5,0xffffafaf00000000,w2],[w3,w4,w1,w0,w5,0xffffafafaaaaaaaa,w2],[w3,w4,w1,w0,w5,w181,w2],[w3,w4,w1,w0,w5,0xffffc0c000000000,w2],[w3,w4,w1,w0,w5,w153,w2],[w3,w4,w1,w0,w5,w103,w2,w9],[w3,w4,w1,w0,w5,0xffffff00aaaaaa00,w2,w9],[w3,w4,w1,w0,w5,0xffffffaa00000000,w2],[w3,w4,w1,w0,w5,0xffffffaaaaaaaaaa,w2],[w3,w4,w1,w0,w16,w103,w2],[w3,w4,w1,w0,w103,w2,w33],[w3,w4,w1,w0,w139,w2,w9],[w3,w4,w1,w0,0xffffff00ffffaa00,w2,w9],[w3,w4,w1,w0,w12,w2,w17],[w3,w4,w1,0xff00ff00ff00fff0,w5,w2],[w3,w4,w1,0xff00ff00ff50ff50,w5,w2],[w3,w4,w1,0xff00ff00ffc0ffc0,w5,w2],[w3,w4,w1,w62,w46,w5,w2],[w3,w4,w1,w62,w5,w2],[w3,w4,w1,w78,w5,w2],[w3,w4,w1,w184,w5,w2],[w3,w4,w1,w147,w5,w2,w9],[w3,w4,w1,0xfff0ff00fff0fff0,w5,w2],[w3,w4,w1,0xfff0ffa0fff0ffa0,w5,w2],[w94,w4,w1,w0,w5,w16,w2],[0xaaaaffaaaaaaffaa,w4,w1,w0,w5,w2,w9],[0xaaffaaaaaaffaaaa,w4,w1,w0,w5,w2,w9],[0xaeaeaeaeaaaaaaaa,w6,w4,w1,w0,w5,w2],[w112,w7,w4,w1,w0,w2],[w112,w6,w4,w1,w0,w5,w2],[0xbfbfbfbfaaaaaaaa,w4,w1,w0,w5,w2],[w20,w7,w8,w1,w0,w2],[w115,w4,w1,w0,w5,w2,w9],[w7,w6,w8,w1,w0,w2],[w7,w4,w59,w8,w1,w0,w2],[w7,w4,w69,w8,w1,w0,w2],[w7,w4,w8,w22,w1,w0,w2],[w7,w4,w8,w1,w0,w31,w2],[w7,w4,w8,w1,w0,w182,w2],[w7,w4,w8,w1,w0,w2,w9],[w7,w4,w8,w1,w0,w2,w23],[w7,w4,w8,w1,w0,w2,w30],[w7,w4,w1,w0,w31,w2,w9],[w7,w4,w1,w0,w16,w2,w9],[w29,w4,w1,w0,w5,w2,w9],[w6,w4,w26,w1,w0,w31,w5,w2],[w6,w4,w26,w1,w0,w5,w16,w2],[w6,w4,w1,w0,w31,w5,w2,w9],[w6,w4,w1,w0,w31,w5,w9],[w6,w4,w1,w0,w5,w16,w2,w9],[w6,w4,w1,w0,w5,w16,w9],[w6,w8,w1,w0,w5,w2],[w4,w59,w8,w1,w0,w5,w2],[w4,0xeeaaeeaaeeaaeeaa,w1,w0,w5,w2,w9],[w4,w69,w8,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 2299 [0xa8f86619bfaa22df,0x11006b9f1df8a01,0x6b41071df5b15bf0,0x4b2b61e022002410,0x64b38f371df1e4b2,0xb38f471df1e4b255,0x8b2010571df2e724,0x128b8b22e022128b,0x2caf1df32012e022,0xdf1e727170e0102c,0xf5b1d5f7a91df671,0x411b05c2011b771d,0x71724f4871df1e42,0xf7a91df971df1e72,0xfa71df15bbf1df78,0x5b7a1df5b201e91d,0x4118a1df07f0df5b,0xb22df4111bb71df5,0xf0df2b2b6bf1df32,0xb61f91df591df254,0x55680a1dfb8f20e4,0x5e18b8f31a1df32,0xf00e102201e81e10,0xe82e1fc6e101e1aa,0xfe71df0e1bb22bb1,0x4b4b681fc1e1f71d,0x5e4772a1df181df6,0x1e74bf5e75eab00,0xe090909090e09091,0x1df0e0102df1e093,0x1b004e959f0db0f2,0xdb0e0ea1df4401b,0x4e0db04b070db0db,0x77541df431df0e1b,0xb56f2b1df4b8e0df,0x5e4c1e314f0e34b4,0x1b0e34b1df301e1b,0xdf7e75eab005e47e,0xc18b8b01000e7381,0x1015c691df05c0e2,0x6681441005b5b0e0,0x5c5c103e26f0e5c8,0xc5b1df00e5c481df,0x1022000fe6b1b5c5,0x1df0430df1e6b100,0xb08fe200e430df58,0x3bee21e3220e32e3,0x81df52253221e33e,0xdea0e0100a116f8,0xe8a81df06e8022,0xb8b6610010220dea,0x1020200e8bc81df8,0x222e4b8e23202e20,0x2e24a1df235e2b33,0x2024b332236c3b8f,0x202201e20220e02,0x220e03001e3b1e20,0x202e202020e021e0,0x62b27721e01e30e0,0x4c2e3970df1e32b6,0x2e1b0e366770025e,0x1e3220e32e608fe2,0xe607fe21e305fe2b,0x6c6cb8f1e6d91df2,0x1e2b7b1df04fe2b3,0x8b1e6be2be620fe1,0x8b5e2b10011e218b,0x21e1b220e8bf5f8b,0xf5f2e606fe21b1b6,0xe1b05fe2b1e1b1e6,0x10e21e4b00fea2,0x20e4bd8f4b4b5ea1,0xe2d8f00afea1e1b2,0x55e3b06fe2b1e1b1,0xe50e69e54bba1df6,0xeebdbdb010165005,0x2e0100102205e6b5,0x1df08b8b00213e01,0x10086601440e0ca,0xea4e8b0e09b1df5e,0xe0aa5e05ea003b02,0x60814013e2c4e030,0x3b3b1518e53e34e0,0x3b3b031df3bc12df,0xb1e53da1df0e30e5,0x79dab1df818813b3,0x1218e53e33b5003e,0xf3322131df2fbf22,0xe56c6c214e53ea1d,0x1e200202e24e8b24,0x50e0226e01001e3b,0xe09e500204e2003e,0x14101016801224,0x53210b22df010123,0xb01ea00aa1e5b020,0x20220e0226e05ea3,0xe3b1e200204e201e,0x20fe10e025e01001,0xea8e8b4e3b1e19e6,0xe01e200c22df6e05,0xfe12e0aebb1e8b10,0x19e611fe1d22df00,0xe611fe1e22df00fe,0xdf00fe19e620fe19,0xfe1be613fe1f22,0xe1c9e611fe1132df,0xc1e0ae7b02fe10cf,0x1b7e7b02fe80afe1,0x1e200232df0e02e,0x12e07ebb2e630df1,0x19e620fe19e620fe,0x1be620fe19e620fe,0xa1df11ce29e620fe,0xb024e59e81e73e1f,0xebdbdb6b6ba32df6,0xb0a0660e6b00aaeb,0x4e09e2b3e5b005e2,0x530df601006b4e08,0xab1df00fefb530df,0xb1df1e30e5531df,0x3666b1df0e31b1df,0xf0e57af0e5003e5,0x1e4b001e5f0f1e5f,0x2df0e00e291f22e5,0x723e0660e8b4e053,0x1df20e70077632df,0x15e01e23e50e2b9,0x202fe2b8b8b1021e,0x1eebb3ecb6e20110,0x2c6e011011020121,0x25e060084001002e,0x6b2e5b1e01e20220,0x19e68e15e078e07e,0x9e3b6e12e06e56e,0xfe2b4e2c5e030e,0xf8e400fe2b4e76e4,0xeab43b1df2e4991d,0xf251e20732df5e77,0xe050e0252210832d,0x7a1df20e0432df2,0xbe5020202fe2b10,0x3e4b1e0be52e4b2e,0xe2b1e4b2732df221,0x20e4b2255226c25a,0x91f253e61e27b1df,0x6c26c4e3b22cb255,0xb22cb4e27e6b5ecb,0xb5e25ecb6c26c4e3,0xf6c0e3631df6c7e3,0xe53226c26c6c4b1d,0x620fe10e6c1e56c8,0x620fe19e620fe19e,0x1e200932df0e09e,0x12e07ebb2e730df1,0x19e620fe19e620fe,0x2b08fe1b32df00fe,0xa8e8b4e3b1e103fe,0xfe19e620fe13e05e,0xfe2b08fe1d32df00,0xe92e033e01103,0x3b11024e0bb1df44,0xe25b5b200220e04e,0xe04e3b110a4e3b2,0xb005e43e3b6e5b33,0x101e7cb1df5e75ea,0xe7eaf07fe76e4be7,0x5e75eab005e41e59,0xb22fe40e101e7eaf,0x1e3dbf34411e05ea,0xfe5113e74c1df9e7,0xf6c1df5e5d01df00,0x100be573ff3f8c1d,0x9a1e5b0e6b22aa1,0x115b5b441e9dc1df,0xef1df3093374f4e3,0xdf68f7e3ff1df2e3,0x1df3cf00ec1dfe01,0xb46f41f774c1df3c,0xd1df1e4bfd2d1df4,0x1df0e0a4f04b0700,0x1d1df1e4c92f004d,0x191226cf004b704c,0xe577b02df773e49,0x1dfe30df5e1011df,0x1df51e141e30df0d,0x50e103af0011e54e,0x4e3d07155b3f0cf5,0xf02df0e02df0010,0x6c1df1e3d111df2e,0x4e0bb0514011e03d,0xbf6e5712df1711e2,0xdf0e71e14c1df112,0x50e1710d7f0171d1,0xaf06e50e9055116e,0x100cc1df0955009,0x4002e51e08011003,0x3e01e500ed1df014,0xb55009af02e50e3b,0x50031e5bfc1df5b5,0xfd1df00e53e01e,0xc12df440e93e01e5,0xdf99511df1e032e0,0xf09003d1df0997c1,0x3e0b4f01130100c8,0x11bb00540011e03,0xd12df8b812df0e8b,0x5b5b511df0e08b8b,0x4d1df05b5b8c1df,0xf31e5bbd1df5b5b0,0xe1df013e0a0f000c,0x6f0bb00505504000,0x622df1e50e3b0e06,0x5711df01e50e00e5,0xe03010006f04b005,0x3e5001e1df00e51,0xdf098c8c2e8b1e05,0x41e05d1df0900dc1,0xe081e1005e1df014,0x1df5e01ea21e0886,0x1e06d1df00e92261,0x2e0333e086f01101,0x5bbe1df5b1e9aa11,0x9a2f20e9acac223e,0x1e5b99ee1dfde1df,0xbc2f8b8bfe1df443,0xf9800bc1df0e18b8,0xe0ae1df69f014f1d,0xf0e0106b93ce1df0,0xdf0085b9f1df5f1d,0x1df00e9110e5bac1,0x6f1df5b14400e95d,0xe1df203e8b115b5b,0xed8b0e0de1df012b,0xf54f8b0038baf1df,0xd1df09110e8b8e1d,0x43e5bee1df5b0e96,0xb33f8b8bbf1df114,0x1df4af009e1df3e8,0xf002df4b97f775c,0xdf1e374f0e34b4b6,0xe3009cf04b070cf1,0xcb7f00202df00990,0x1df34c4c302df3e4,0xb0e3402df37700df,0x5e1e2f1e3053f004,0x22df51e1411cf1df,0xaf00130199212e57,0x4fc02df10e50e108,0x115e921e510e710,0x3d2e04e6b0885e01,0xe03b0514011e03e,0xdf0012df6e010e03,0xe0112]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w4,w8,w22,w1,w0,w5,w2],[w4,w8,w1,w45,w0,w2],[w4,w8,w1,w0,w31,w5,w2],[w4,w8,w1,w0,w18,w2],[w4,w8,w1,w0,w182,w5,w2],[w4,w8,w1,w0,w5,w2,w9],[w4,w8,w1,w0,w5,w2,w23],[w4,w8,w1,w0,w5,w2,w30],[w4,w8,w1,w0,w48,w2],[w4,w8,w1,w0,w12,w2],[w4,w26,w1,w0,w31,w5,w2],[w4,w26,w1,w0,w5,w16,w2],[w4,w35,w1,w0,w5,w2,w9],[w4,w35,w0,w31,w5,w2,w9],[w4,w35,w0,w5,w2,w9],[w4,0xf0f0a0a0a0a0a0a0,w1,w0,w5,w34,w2],[w4,0xf0f0a0a0f0f0a0a0,w1,w0,w5,w2,w9],[w4,w22,w1,w0,w5,w34,w2],[w4,w1,0xfaaafaaafaaafaaa,w0,w5,w2,w9],[w4,w1,0xfafaaaaafafaaaaa,w0,w5,w2,w9],[w4,w1,0xff00ff00aa00aa00,w31,w5,w2,w9],[w4,w1,w0,w54,w5,w2,w9],[w4,w1,w0,0xffaaaaaaffaaaaaa,w5,w2,w9],[w4,w1,w0,w105,w5,w2,w9],[w4,w1,w0,w111,w5,w2,w9],[w4,w1,w0,w31,w5,w34,w2],[w4,w1,w0,w46,w16,w2,w9],[w4,w1,w0,0xffff0000aaaa0000,w16,w2,w9],[w4,w1,w0,w5,w90,w2,w9],[w4,w1,w0,w5,w73,w34,w2],[w4,w1,w0,w5,w73,w16,w9],[w4,w1,w0,w5,w73,w2,w9],[w4,w1,w0,w5,w34,0xffffffaaffaaffaa,w2],[w4,w1,w0,w5,w34,w2,w9],[w4,w1,w0,w5,w34,w2,w30],[w4,w1,w0,w5,0xffffafafaaaaaaaa,w2],[w4,w1,w0,w5,0xffffffaaaaaaaaaa,w2],[w4,w1,w0,w5,w142,w2,w9],[w4,w1,w0,w16,w12,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 509) (nx := stop_x_6) (decHints stop_P 746 [0x1085f011df1df3e1,0x2122df211e51e177,0xbfce422e5116e50e,0x2df2e4ef1df7e4d,0x2dfe02df5e592e4b,0xe595fae5e7fd3f81,0xe93e5b5e5612df5,0x40e05e50e3b01100,0xe3b3e500212df014,0x36e52e33e03b79f5,0x29f5e51e3ff1df6e,0xfd12dff02df512e5,0x5622df03fe577fc3,0x5b2f1df5b5bd9f5e,0xe55e01e5003b031e,0x3e503e500312df00,0x2df02e94e079f00,0x130100702df09001,0x4001441e037e0a01,0x1e031e03b0050fbf,0x202df02e5b0007f,0xf31e5b902df5b5b0,0x22df7e0f9f00c02d,0xdf70400412df0102,0xb0df03b005050422,0x3b0e007f1e031e0b,0x30100802df04b00,0x5e500512df02e53e,0x99f01e51e03b3b0,0x4302df3e4dbfce40,0xdf012df1e492e55e,0xf05fe54b9f61f222,0x2df01fe31e5022d,0xdf112df519e51e34,0x4d0afe5acfb0f422,0x441e081e080111e9,0x8b1e01100822df01,0xb22df11441e03be,0x1e20e9ae13e0f4f0,0x1a002e29b4ea1a,0x6b7e001fe48f0ea,0xf01e48f1e13e080e,0xf5f1df1a6f215e1d,0xfa11e5b12d016f1d,0x1a002e29ba52f52,0xa006ba006b0220a0,0x2df522003e7116e0,0x22e7bcbc222e5c3,0xfaae155201e5e8f0,0x1e8f1199211ad32d,0x110ee8f19b14ee8f,0x2632df222e5003e7,0x1e50eb30df00230e,0x2004e152f5e15520,0x200ce12ea110e03e,0x3e5b2e020110e03e,0xe5fa9c1df4e06e6b,0x22edb0011db9bf3b,0x6e08e6b5e5baa1e9,0xf1dfc6f006b2e033,0xe5b1e0a3e05e6b09,0xe53e4bbe0be6b7,0xe00e503e500c22df,0xa22445e8b3e02e54,0x1ea5e5b3e023e0a,0xe3d8e04e3b3e8bae,0xe5bce03b00550022,0xfb2fae03b3b02e22,0x22110af1df0be1d,0x2e52e4b02e25eaca,0x4e3b3e500032df0,0x5a07002117e5b5e,0xe52e4bae00e3b0,0xe04e3b3e500232df,0xfe4b1e0de518fe73,0xf5b5b22e012fe506,0x132df1e21e5b3f1d,0x51e0432df02e3b22,0x21f1df2fe1df0e05,0xdfdeac3310fbf1df,0xacac832dfacac732,0x22]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 789 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xcccc,w13,w3,w4,w1,w0,w2],[0xcccc,w3,w4,w1,w0,w5,w2],[0xf0f0,w3,w4,w1,w0,w5,w2],[0xcc00cc,w3,w4,w1,w0,w5,w2],[0xf000f0,w3,w4,w1,w0,w5,w2],[0x44444444,w3,w4,w1,w0,w5,w2],[0x50505050,w3,w4,w1,w0,w5,w2],[0xc0c0c0c0,w3,w4,w1,w0,w5,w2],[w15,w56,w3,w4,w1,w0,w5,w2],[w15,w27,w3,w4,w1,w0,w5,w2],[w15,w71,w3,w4,w1,w0,w5,w2],[w15,w14,w3,w4,w1,w0,w5,w2],[w15,w66,w3,w4,w1,w0,w5,w2],[w15,w40,w3,w4,w1,w0,w5,w2],[w15,w10,w3,w4,w1,w0,w5],[w15,w10,w3,w4,w1,w0,w5,w2],[w15,w3,w94,w4,w1,w0,w5,w2],[w15,w3,w6,w1,w0,w5,w2],[w15,w3,w4,w22,w1,w0,w5,w2],[w15,w3,w4,0xf0f0f0f030303030,w1,w0,w5,w2],[w15,w3,w4,w1,0xf0f0f0f0fcfcfcfc,w0,w5,w2],[w15,w3,w4,w1,w110,w0,w5,w2],[w15,w3,w4,w1,w0,w125,w5,w2],[w15,w3,w4,w1,w0,w31,w5,w2],[w15,w3,w4,w1,w0,w47,w5,w2],[w15,w3,w4,w1,w0,w5,0xffff0000ffffcccc,w2],[w15,w3,w4,w1,w0,w5,w16,w2],[w15,w3,w4,w1,w0,w5,w48,w2],[w15,w3,w4,w1,w0,w5,w12,w2],[w15,w3,w4,w1,w0,w5,w9],[w39,w13,w3,w4,w1,w0,w2],[w39,w14,w3,w4,w1,w0,w5],[w39,w14,w3,w4,w1,w0,w5,w2],[w39,w66,w3,w4,w0,w5,w2],[w39,w10,w3,w4,w1,w0,w5,w2],[w39,w3,w7,w4,w1,w0,w5,w2],[w39,w3,w7,w4,w1,w0,w2],[w39,w3,w6,w4,w1,w0,w5,w2],[w39,w3,w4,w22,w0,w5,w2],[w39,w3,w4,w1,w145,w5,w2],[w39,w3,w4,w1,w0,w46,w5,w2],[w39,w3,w4,w1,w0,w5,w2],[w39,w3,w4,w1,w0,w5,w30],[w39,w3,w4,w1,w62,w5,w2],[0xfafafafa,w3,w4,w1,w0,w5,w2],[0xff00ff00,w14,w3,w4,w1,w5,w2],[0xff00ff00,w10,w3,w4,w1,w0,w5,w2],[0xffaaffaa,w3,w4,w1,w0,w5,w2],[0xfff0fff0,w3,w4,w1,w0,w5,w2],[w72,w27,w3,w4,w1,w0,w2],[w72,w14,w3,w4,w1,w0,w5,w2],[w72,w40,w3,w4,w1,w0,w5,w2],[w72,w10,w3,w4,w1,w0,w5,w2],[w72,w3,w4,w22,w1,w0,w5,w2],[w72,w3,w4,w1,w0,w31,w5,w2],[w72,w3,w4,w1,w0,w12,w2],[w75,w3,w4,w1,w0,w5,w16,w2],[w75,w3,w4,w1,w0,w5,w2],[0xfffff0f0,w3,w4,w1,w0,w5,w2],[0xffffff00,w3,w4,w1,w0,w5,w2],[0xcc000000cc,w13,w3,w4,w1,w0,w2],[0xcc000000cc,w3,w4,w1,w0,w5,w2],[0xf0000000f0,w3,w4,w1,w0,w5,w2],[w93,w3,w4,w1,w0,w5,w2],[0xc0c00000c0c,w13,w3,w4,w1,w0,w2],[w149,w13,w3,w4,w1,w0,w2],[w149,w3,w4,w1,w0,w5,w2],[0x505000005050,w3,w4,w1,w0,w5,w2],[w100,w10,w3,w4,w1,w0,w5,w2],[w100,w3,w4,w1,w0,w5,w2],[w146,w13,w3,w4,w1,w0,w2],[w146,w3,w4,w1,w0,w5,w2],[w21,w13,w3,w4,w1,w0,w2],[w21,w3,w6,w4,w1,w0,w5,w2],[w21,w3,w4,w1,w0,w5,w2],[w13,w56,w3,w4,w1,w0,w2],[w13,w27,w3,w4,w1,w0,w2],[w13,w71,w3,w4,w1,w0,w2],[w13,w14,w3,w4,w1,w0,w2],[w13,w66,w3,w4,w1,w0,w2],[w13,w40,w3,w4,w1,w0,w2],[w13,w10,w3,w4,w1,w0,w5,w2],[w13,w10,w3,w4,w1,w0,w2],[w13,w3,w7,w1,w0,w2],[w13,w3,w4,w22,w1,w0,w2],[w13,w3,w4,w1,w110,w0,w2],[w13,w3,w4,w1,w0,w31,w2],[w13,w3,w4,w1,w0,w47,w2],[w13,w3,w4,w1,w0,w5,w2,w9],[w13,w3,w4,w1,w0,w16,w2],[w13,w3,w4,w1,w0,w48,w2],[w13,w3,w4,w1,w0,w12,w2],[w13,w3,w4,w1,w0,w2,w9],[w13,w3,w4,w1,w0,w2,w92],[w13,w3,w4,w1,w0,w2,w30],[w13,w3,w4,w1,w0,w2,w33],[0xf0f000000000,w3,w4,w1,w0,w5,w2],[w56,w87,w3,w4,w1,w0,w2],[w56,w80,w3,w4,w0,w5,w2],[w56,w10,w3,w4,w1,w0,w5,w2],[w56,w3,w7,w4,w1,w0,w2],[w56,w3,w6,w4,w1,w0,w5,w2],[w56,w3,w4,w99,w0,w5,w2],[w56,w3,w4,w1,w0,w5,w2],[w56,w3,w4,w1,w0,w5,w2,w9],[w56,w3,w4,w1,w0,w12,w2],[0xf0f0f0f0f0f0,w3,w4,w1,w0,w5,w2],[0xfafa0000fafa,w3,w4,w1,w0,w5,w2],[w120,w10,w3,w4,w1,w0,w5,w2],[w120,w3,w4,w1,w0,w5,w2,w9],[w127,w3,w4,w1,w0,w5,w2],[0xfff00000fff0,w3,w4,w1,w0,w5,w2],[w27,w28,w3,w4,w1,w0,w5,w2],[w27,w161,w3,w4,w1,w0,w2],[w27,w10,w3,w4,w1,w0,w5,w2],[w27,w3,w7,w4,w1,w0,w2],[w27,w3,w81,w4,w1,w0,w5,w2],[w27,w3,w6,w4,w1,w0,w5,w2],[w27,w3,w4,w1,w0,w5,w2],[w27,w3,w4,w1,w0,w5,w2,w9],[w27,w3,w4,w1,w0,w16,w2],[w27,w3,w4,w1,w0,w2,w33],[w114,w3,w4,w1,w0,w5,w2],[w114,w3,w4,w1,w0,w5,w2,w9],[0xffff0000f0f0,w3,w4,w1,w0,w5,w2],[w138,w3,w4,w1,w0,w5,w2],[0x44004400440044,w3,w4,w1,w0,w5,w2],[0x50005000500050,w3,w4,w1,w0,w5,w2],[w102,w10,w3,w4,w1,w0,w5,w2],[w102,w3,w4,w1,w0,w5,w2],[0xc000c000c000c0,w3,w4,w1,w0,w5,w2],[w32,w3,w6,w4,w1,w0,w5,w2],[w32,w3,w4,w1,w0,w5,w2],[w108,w10,w3,w4,w1,w0,w5,w2],[w108,w3,w20,w1,w0,w5,w2],[w108,w3,w4,w1,w0,w5,w2,w9],[w108,w3,w4,w1,w47,w5,w2],[0xf000f000000000,w3,w4,w1,w0,w5,w2],[w71,w10,w3,w4,w1,w0,w5,w2],[w71,w3,w7,w4,w1,w0,w2],[w71,w3,w6,w4,w1,w0,w5,w2],[w71,w3,w4,w1,w0,w5,w2,w9],[w87,w10,w3,w4,w1,w0,w5,w2],[w87,w3,w4,w1,w0,w5,w2,w9],[w87,w3,w4,w1,w0,w16,w2],[w87,w3,w4,w1,w0,w2,w33],[w164,w3,w4,w1,w0,w2],[w76,w3,w4,w1,w0,w5,w2],[w14,w80,w3,w4,w1,w5,w2],[w14,w28,w3,w4,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 4516 [0xde300fe2b70f3ae2,0x9e2b5e3de22e35e2,0x303fe2b2c2df37e2,0x5fe2bbe302fe22e,0x4c2df2e13ae121e3,0xe20b2e6603df64e1,0xa0b7eabe620fe172,0x63ea3e2df2ea7b2e,0xbbe0b06fea2e0b4e,0x12e2df01fe102fef,0xe16b6b7e6a03df61,0x1191b991b09e61ff,0x81b6061b80111e4,0x2e1b14fe93020203,0xb6d0400101414141,0x3df600fe15e1b0c,0xe1c7e47e20b81e17,0xfe11e00cfe803f,0x47e20b81e1803df6,0xe70e19e2b17fe17e,0x13e31e82e1cc4e13,0x1cc1e1700131e88e,0x7032e0300882e71e,0x4e02003300566027,0x37e0ec0814011e3,0xe13eab0e10e00e30,0x10e72271e82e1fc4,0x1e1ab00101ab888e,0x1b511dfa1e83e1fc,0x66556688aa80b1ba,0x14411e0b10010e4b,0x10f1b880ecc0f0e0,0x80b8d0b81b1b0b0b,0xeab1b0e41e10800e,0x8eab9440e0f05e76,0x3eab11b1b1e411e7,0x802e104e13e40e10,0x17e01e83e16e00e,0xe9110010e090f011,0xeb0f3f0144199d7,0xdb014413e91b1b2e,0x141410cfe91e0eb0,0x1e01e10ebb3f0014,0x9116e06baa014419,0xe1b6e080db01441,0xeb40010109d0990,0x901e11e1b3e010f0,0xeb09f1df014419bf,0x1e901b1b1e0995e0,0x4e95e0db081401,0x1b331e1b09bf0e01,0x909090909091e3ae,0xdc3f04f9d0e1b4e0,0x5f00b80f61f0b5dc,0xbfcb0f0b0e301d9,0xb71f01e1b0cc81f0,0x10e411b1e15e1b00,0x1b9e10e72271e81e,0x14108d0f1e82e11b,0xe411b1e18810088,0x72270e81b1b101e1,0xf1e82e11b1bbe10e,0xe41008140010824,0x1eab1e11e1b1041b,0xab0e411b1bbe43e7,0x40110e701eab00e,0x55aa00e13e45e12e,0x6e0102e100ae13e0,0xaa80b1ba1b9f1dfa,0xe4b661b1e82e1b08,0x1b5e0bf3f1b01010,0xe041410b34f0b81b,0x92e01e0b031f72f2,0x6006b0086601441,0xe0991883e06b0060,0x14401003e900c1f2,0x15e01120f0400dd0,0x66834f82e4b0f0e4,0xfde43e70e83e43e8,0xe788d8774e81e4b0,0x660277032e040080,0xe36e03e31e1b002b,0xe0872f0014133002,0x14413020e0013df9,0x1b00300220055660,0xe06f2df00200200,0x2e30e050f3e00e3,0x8044f400144010,0xb2e481f0e415e02d,0x91f3e41b401e31ea,0x31e4d3fbe4cf2df4,0x15eab00eab0e381f,0xf26daf1df24004d1,0xb226c5e4b2aa2371,0x2e4b22024b72f1e4,0xb3fa1f0104b4b44f,0x140e8770e371f3e3,0x11ec004b6c6c6e4b,0x2fe1b91b911e1b0,0xf2e9c1f9990f9e9,0x1912e1bce91b2e95,0xba1f040010141414,0xf69e101fe25e1b0c,0x21e144110b81e166,0x14f00fe10afe22e1,0xfb0b00fe81e6b3e8,0x6b02fe806fea07fe,0x2b0b88666e80ea1e,0xa2e2b0e04e83ea2e,0xb1b1e2b03eaae81e,0x53e1b6e1a41df7b1,0x9b3e104fe7b2e07b,0xb114f2154f01e88e,0xe12e9b3e05e7b1e1,0xec1df6b1a4d1dfa5,0xe17e055aa04e16e0,0x272df05e100a003,0x1e1d32df114e7110,0x52df003e56962df6,0x96f001e701100c,0x11e06e87b7b106e2,0xe05e53e11e0202e,0x32e130e1222df8e1,0x62df84e1e32df2e1,0xe164f144110b2e8a,0xe500e169f10e202f,0x54fbe174f8e10e01,0xa2df85e1442e13e8,0xe71d92df10b0e8f,0x102201e81e1005e1,0xb1b1e101e174f00e,0x8fd2df84e138e181,0xb7b7b1dfe19b9b3e,0x811fd2df01fe1ae2,0xc6b6b4e20e8a03df,0xe0ae7b06fe10bfe1,0x506903df61e27336,0x3e200a2f6e00c005,0x5fe12e08e5007e7,0xb7e20b81e1a03df6,0xe08e7b0afe107fe9,0xe80afea0ba0cfe81,0xe20b803fe19ea07f,0xe1be2b1b21fe1aa7,0xbfe9b4e25e1c09f,0xb0b1e07e7b0afe1,0x7e7b7e0b631dfbaf,0xe0b0e62ea0b883ea,0x5e7bbe0b4e02ea4,0xe6bebeb111e0aa3e,0xb8e05e6beb885e03,0x2df6b1018e6b03ee,0xea0300e601fe6b8b,0xb6f66c6f00dfe6b0,0x1c1e004fe6b1e1b0,0xb5e8a03df00fe88e,0x1b15fe807fe9b4e2,0x3a7f3387f2af302e,0x9f02e22e33e201fe,0x202e23e300b2f27,0xb2e1b002e2b9e32e,0x3b7e52e4b1e3b0e2,0x2f0e635ebb4b333e,0x60e507efb5566b,0x3e56e74e23004001,0x2023e08e2b7331e0,0xb111e0224e0220e0,0x334e06baa01448b8,0xb7e0556602778b8b,0xe71e22e0d6f220e8,0xe2b2e75e28e50c22,0x12e020e73e2b2e58,0x6b002e68e54b4b1,0xe53e4b3e01e51e,0x5e04e61e500970df,0x3229e5be3bf1df33,0xfe3d6f6c6c29e50e,0x2200b2f08fe500,0x9e2b16b2df11003,0xe2f05e20e0bc0030,0xbe2b5c22c2f20e0,0x3030101e20e021e,0x7b2df1b1011b1b01,0x2b1e680224040e1b,0xf1e231b04ef8f02b,0x662b20c0c203fef8,0x1e1b05cf22e6f02b,0xc0ced0e0c006e2b,0x5e9b1b26e1b0c4cf,0xb5b2df1b1011b1b0,0x1e701e230ae7b0e1,0x2299f01e7b08fe9b,0x6fe7b1e1b007f,0x1550cf1df0102002,0xe50202205fe58e4b,0x202fe508fe4b1e09,0x224b4bbe2be3f3ae,0x233be2b331e22e4b,0xb37e2be2b5e304fe,0xfea2e4b224b4bee2,0xfe1330cfe2b7e308,0x51bfe1511554e603,0xc82df0e218e203fe,0xe1f20cfea53e67e2,0x2b4b4bec4b03f1e2,0xf6f3ae22bb2f07fe,0x6dcf0e67af8e60e3,0x2b03fe406fe73e26,0xb0df2e245f35e2ae,0xdf5e60e26cf2e2b,0xe65e33e60af0e69b,0x5e34e27cf7e24e3a,0x2e27b2e232e29e2b,0x2201b8e60e2dd2df,0x994f02fe922af2df,0xe121e307fe2b03fe,0xe18f2df0e11b8e6e,0xbe611fe113f00f,0x25b5b1107d1df003,0x5b0fd00bc03e3b1e,0xe049f005e3b0e21e,0x2df21013e25b5b24,0xd00fe2bc7e68e208,0x30f1e601f2e64e2f,0x2f1ae206fe2b5b00,0xf5e711775e63e12,0xe104fe808fe28e76,0x4fe16e711778e6e,0x3ee20cfe82e260f2,0x31e22e300fe2b12f,0x2b5e305fe29e3a0f,0xf0e3184fdf1df19e,0x2df81441f62df39c,0xf4f21e302f8d2f69,0xf29f3f9f27f3e9f2,0x32b662b277231da4,0x1d1e3b4f4e32302f,0x303fe2b37e2323f3,0x6e3a0f4e304fe22e,0xe204fe77e306fe2b,0x75e63e122f3e100f,0xe36e807fe16e7117,0xf31e21ce2be38e25,0xe3de22e300fe2b12,0x1fe22e1be29e2b5,0xaeab11abab1e67e1,0xe3b0bbe66e804fe1,0xe0baefb0b0e6105f,0x70bdefbbe0b9e3b2,0xfeab92e46af40dfe,0x4f8eab02fe47e103,0xe8be22e1be21eab1,0xf111e8be4114401f,0x38b1e21e805fe143,0x3e3b2e202e2301e2,0xb8b1e3b0e25e8b00,0xb8b4e238b8b3e238,0xb1e299011b1f0928,0x2238b0e28b28b1e3,0x3b2e29b1f91e235b,0x16e9d1f8b8b28b1e,0xeb1e3bebeb111e41,0x141ee9d1f00fe9eb,0x5e33beb3beb41414,0x62e27e3a0f6e360f,0x9e3b1f3b51f3b3b6,0x122e165655272e2b,0x2e140cfe81afe21e,0xe10efe77e853f0e8,0xeab1144113eab21f,0xe3b880bfe3b93e62,0xfb04fe0b0e3b35f8,0x9efb37f4efba9f4e,0xe7fbfbb6f0efbc4f,0x86602fe818fe413f,0x294f229922488448,0x20e8b003e3b2e202,0xe3b299238b1e2302,0xf2e8b2e93b3bd4f2,0x28b5e3b4e27e8b51,0xce235b1e238b228b,0x4e31e23300fe62e3,0x45f23e34e2d4fae2,0xb82f0bfe2b3e32e2,0xfe75e22b2b5cf0e2,0x9e4f6f0dfe46e305,0x7f0e2b05f07fe2b,0x305fe2b335e22b2b,0xe2e3f23e30cfe22e,0x224b4b08fe2b3e32,0x1f997cf0e9124b4b,0xb40f40f1e3b2e295,0xf8e938b2235b28b8,0xf99d1f6e935f9943,0x14141414104fe9d1,0xb3bcb3bcb4411441,0x72e3bcbcb3b3bcbc,0xb4e453f18fe411fe,0x1afe3b0b3e611aea,0xefb75f6efb06fe0b,0x82e61e0bfbfb47f4,0x2e35e20e36e2ce38,0x12e270f27e306fe2,0x7e604fe1330cfe2b,0xbe3b03fe2b19fe17,0xfea2e7b1e38e6be5,0xe6ae5be1c00fe80e,0xce80afe1c306fe51,0xb1e12e64e82283f2,0x3e3b8e1701e17d,0xf8e3b6e1d7f0d1df,0x2010e3b2e13b3bd7,0x7e88e760f1e77e1a,0xfe57e76e1ce71177,0x75e16e86e185f100,0x72df11332e70e10e,0xc5e1717131e80e15,0xf5e31e80e11e711c,0xe1882e713cc1e385,0xfe516fe1502fe63d,0xe711778e604fe109,0xe191108fe511fe16,0x2df003e3b5e113f0,0x75f2df1e1701e14f,0x1d7f3bd7f4e3b1e1,0x8e28e3b4e20e3b6e,0x8fe255220b02fe5,0xe1dea4e883f04fe8,0xe16e70e14de2b04f,0x609fe1ae59e2b13f,0xe61cfe16e711778e,0xf01e23f1dfdb1e2b,0x1e2ebeb112e21b1d,0xb200ffc1df000e20,0xb2200f4e25e6b1ee,0x113df2210a1e21ee,0x201e2cbcb11290e2,0x21b01e21f2df000e,0x2cb22f2df3f2df1e,0xecb00f3b00f4e3b2,0xf0e218e29e3b5e25,0xf2201b8e68e2372d,0x64e267f02fe2fe2d,0xb4b0057f1e61af2e,0x205fe88e209fe2b4,0x6fe8de26e722771e,0xf001001122001e21,0x10e0c91df0e0081d,0xe21e02e3b02e21e3,0x4e02200330056602,0xe23be23e020e00e2,0x322ce3220e33e3b5,0x1e3b5e25e3de23e,0xdf0e030010030220,0xb02e2011290e07d1,0x3b1e225f331e02e3,0x13e015f26e03006e,0xacf01001f0ef1df0,0xe70124e3a0f3233,0xe5e1f2652df08210,0x2e25e38af33af03,0x6e321e31bae32e02,0x55002e2b1e311f,0xdf9e2b0022013e06,0x33006e2b5e02b172,0xe00e200221e02200,0x30ee3130fff1df13,0xf792df81441f62df,0xf0e0202331b1b803,0x527720015f73f392,0x11f4e30e2b7f5566,0x2e38e2331b3302e3,0xe304fe22e303fe2b,0xfd0e0900308fe2bb,0xe02e3b02e201120,0x2e239f0e202202bc,0xe2300e7f073f21e0,0x20e030221e04e3b1,0x3099e65e2072dfae,0x64e239fbe20e3223,0x2b30092f1e642f2e,0x2172df6e201b08fe,0x1e608fe22e33e63e,0x2e1bb9f1b77f2e1b,0xf0e218e23303fe2b,0x300e1b8e68e2d62d,0xaf1e63cf2e608fe2,0xe01b06fe2b8b004,0xb02e201120fd0e09,0xf0e20220232e02e3,0x2e3b1e28e8b2e2c7,0xae6be78e23e1b1e0,0xcfe700fe27e7177,0x62df0e218e2779e6,0xfe2300e1b8e68e2c,0xbcf1e6c9f2e608,0x2ea01b07fe2b4b4b,0xbd2df2ea7b0ea119,0xae2df6601b5e63ea,0xb9e0b8eaf2f00fea,0x6bbe652fbe106fef,0xe6b65f01fe6b116b,0xd1df0083e00efe88,0xf109b9b40e5b1108,0x41f006b04e3bcc1d,0x5e0dfa04ea1e5b0,0x2df61015ea0e5b8e,0xad2df2ea7b41e602,0x41feea6b6b4e63ea,0xb0036f1e6a3f08ea,0xb9e6de107fefbebe,0x2b0ffe1aeab11aba,0xe81a5f002df103fe,0x441812df0bde0df0,0x3d2fe92df30b19f1,0xf0b46fa3f0dfa0e8,0xaa80b80fccffcf97,0xb664b0e0b6619f88,0xf1e0b2cfecf0b0e4,0xfb0b7ea0b9af0b80,0xe0b06fea2e0b03fe,0xea0eeb1ea06fefb9,0xa0224ea92ea800,0xf4e3b5ea2e90bfeb,0xb443e91ea3b3b0b,0xb1dfe1c06fefb7e,0xaaf2faa1e902fe2b,0xeacbcb00a0224ea9,0xe3b1ea1ecb1ea800,0xa7e91ea0bf3b0bf2,0xee85ea5e3b2ecb4e,0x621fe4ae84e62e0b,0xe16b6b8e603fe11e,0xe6b1e103fe2b1af,0x3e3b4e12e6b00e1,0xe3b5e16bcf0df6b0,0xe1a4e13b3bcf0df8,0xe511551e89e13e58,0xdf103fe50e2ee14,0x10eab5e16e87e1df,0x1b1b131ab17eab0e,0xe11eab11fc5e1ab,0xf0df4c10e72271e8,0xe191181e1fc1e1d,0x6b6b003e3b5e165f,0x10e6b0e16b6b00e1,0xdf3bcf0df4e3b0e,0xaa003e26ea8e1cf,0x8b112e02b0aa002b,0x20bc1df109b9b40e,0x60e04ea8b8b336e0,0xe01ea1e8b6e03006,0xe8b11090e0213df3,0x208d2df109b9b40,0xa2b0aa002b0aa5e,0xea5e8b6e058f02ea,0x62e00ea0050a05,0xce69b41e38ea0e03,0xe3b58fae3b3e32b,0x2b4cf0afe2b00fe3,0xfe3b1e2b3e600fe3,0x2b6e6ef0df6be304,0x1df6e6b0afe303fe,0xe7bde0b101df6b20,0x6603fe2b0e618ea5,0x1df02fea2b662b2b,0xdf1e6401df68ea60,0x4fe2b4b4b2d4b501,0xe7bdefb0bbea2e60,0xe0b05fea7bf1b07f,0xa6efb08ffaf5efbc,0xaa1f71df01ea111e,0x4ea1e0b10ead91df,0x68f1e3b7ea1e8022,0x9f111df2e09f1b1b,0x4ea09f011df0e0]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w14,w10,w3,w4,w1,w0,w5,w2],[w14,w3,w20,w4,w1,w0,w5,w2],[w14,w3,w57,w4,w1,w0,w5,w2],[w14,w3,w7,w4,w1,w0,w5,w2],[w14,w3,w7,w4,w1,w0,w2],[w14,w3,w6,w4,w1,w0,w5,w2],[w14,w3,w4,w22,w1,w0,w5],[w14,w3,w4,w22,w1,w0,w5,w2],[w14,w3,w4,w1,w0,w46,w5,w2],[w14,w3,w4,w1,w0,w5,w2],[w14,w3,w4,w1,w0,w5,w2,w9],[w14,w3,w4,w1,w47,w5,w2],[w14,w3,w4,w1,w5,w2,w30],[w61,w3,w4,w1,w0,w5,w2],[w61,w3,w4,w1,w0,w5,w2,w9],[w136,w3,w4,w1,w0,w5,w2],[0xffffff00000000,w3,w4,w1,w0,w5,w2],[w113,w3,w6,w4,w1,w0,w5,w2],[w165,w3,w4,w1,w0,w5,w2],[w80,w3,w4,w22,w0,w5,w2],[w80,w3,w4,w1,w5,w12,w2],[w169,w3,w4,w1,w5,w2],[w95,w3,w4,w0,w31,w5,w2],[w95,w3,w4,w0,w5,w2],[w66,w3,w7,w4,w1,w0,w2],[w66,w3,w6,w4,w1,w0,w5,w2],[w74,w3,w4,w0,w5,w2],[w74,w3,w4,w0,w5,w2,w30],[0xf0fffff00000000,w3,w4,w1,w0,w5,w2],[0xfff0fff00000000,w3,w4,w1,w0,w5,w2],[w89,w7,w4,w1,w0,w2],[w24,w3,w6,w4,w1,w0,w5,w2],[w24,w3,w4,w1,w0,w5,w2],[w150,w3,w7,w4,w1,w0,w2],[w150,w3,w4,w1,w0,w5,w2],[0x3333333333330000,w3,w1,w0,w5,w2,w33],[w11,w3,w7,w4,w1,w0,w2],[w11,w3,w4,w1,w0,w5,w2],[w126,w3,w4,w1,w0,w5,w2],[0x3f3f3f3f00000000,w3,w4,w1,w0,w5,w2],[0x4040404040404040,w3,w4,w1,w0,w5,w2],[w38,w10,w3,w4,w1,w0,w5,w2],[w38,w3,w6,w4,w1,w0,w5,w2],[w38,w3,w4,w1,w0,w5,w2],[w28,w3,w6,w1,w0,w5,w2],[w28,w3,w4,w1,w0,w5,w12,w2],[w28,w3,w4,w1,w0,w5,w2,w30],[w28,w3,w4,w1,w0,w5,w2,w33],[w28,w4,w1,w0,w5,w2,w9],[w166,w10,w3,w4,w1,w0,w5,w2],[w166,w3,w4,w1,w0,w5,w2],[w40,w3,w7,w4,w1,w0,w5,w2],[w40,w3,w7,w4,w1,w0,w2],[w40,w3,w6,w4,w1,w0,w5,w2],[w40,w3,w4,w1,w0,w46,w5,w2],[w40,w4,w1,w0,w31,w5,w2],[w40,w4,w1,w0,w5,w2,w9],[0x5500550000000000,w10,w3,w4,w1,w0,w5,w2],[0x5555000000000000,w10,w3,w4,w1,w0,w5,w2],[w161,w3,w4,w1,w0,w12,w2],[0x5555550055555500,w3,w4,w1,w0,w5,w2],[w10,w60,w3,w4,w1,w0,w5,w2],[w10,w171,w3,w4,w1,w0,w5,w2],[w10,0xaa00aa00ff00ff00,w3,w4,w1,w0,w5,w2],[w10,w170,w3,w4,w1,w0,w5,w2],[w10,w3,w20,w4,w1,w0,w5,w2],[w10,w3,w109,w4,w1,w0,w5,w2],[w10,w3,w7,w4,w1,w0,w5,w2],[w10,w3,w7,w4,w1,w0,w2],[w10,w3,w6,w4,w1,w0,w5],[w10,w3,w6,w4,w1,w0,w5,w2],[w10,w3,w4,w99,w1,w0,w5,w2],[w10,w3,w4,w135,w1,w0,w5,w2],[w10,w3,w4,w22,w1,w0,w5,w2],[w10,w3,w4,w1,w134,w0,w5,w2],[w10,w3,w4,w1,w121,w0,w5,w2],[w10,w3,w4,w1,w0,w54,w5,w2],[w10,w3,w4,w1,w0,w46,w5,w2],[w10,w3,w4,w1,w0,w5,w90,w2],[w10,w3,w4,w1,w0,w5,w12,w2],[w10,w3,w4,w1,w0,w5,w2,w30],[w10,w3,w4,w1,w0,w5,w2,w33],[w10,w4,w1,w0,w5,w2,w9],[w163,w3,w4,w1,w0,w5,w2],[w137,w3,w4,w1,w0,w5,w2],[w60,w3,w4,w1,w0,w5,w2],[w171,w3,w4,w1,w0,w5,w2],[0xa0a0f0f0a0a0f0f0,w3,w4,w1,w0,w5,w2],[w3,w94,w4,w1,w0,w5,w2],[w3,0xaaaaaaaafafafafa,w4,w1,w0,w5,w2],[w3,0xaaaaaaaaffaaffaa,w4,w1,w0,w5,w2],[w3,w162,w4,w1,w0,w5,w2],[w3,0xaaaafafaaaaafafa,w4,w1,w0,w5,w2],[w3,0xaaaaffaaaaaaffaa,w4,w1,w0,w5,w2],[w3,0xaaaaffff00000000,w4,w1,w0,w5,w2],[w3,w123,w4,w1,w0,w5,w2],[w3,0xaaffaaaaaaffaaaa,w4,w1,w0,w5,w2],[w3,0xaaffaaff00000000,w4,w1,w0,w5,w2],[w3,w124,w4,w1,w0,w5,w2],[w3,w49,w6,w4,w1,w0,w5,w2],[w3,w49,w4,w1,w0,w5,w2],[w3,w20,w7,w1,w0,w5,w2],[w3,w20,w7,w1,w0,w2],[w3,w20,w4,w1,w0,w5,w2,w9],[w3,w20,w4,w1,w0,w5,w2,w30],[w3,w143,w4,w1,w0,w5,w2],[w3,0xc0ccc0ccc0ccc0cc,w1,w0,w5,w2],[w3,0xc8c8c8c8c8c8c8c8,w4,w1,w0,w5,w2],[w3,w109,w4,w1,w0,w5,w2,w9],[w3,w57,w4,w1,w0,w5,w2],[w3,w115,w4,w1,w0,w5,w2],[w3,0xccc0ccc0ccc0ccc0,w4,w1,w0,w5,w2],[w3,w7,w6,w1,w0,w5,w2],[w3,w7,w6,w1,w0,w2],[w3,w7,w4,w8,w1,w0,w2],[w3,w7,w4,w22,w1,w0,w5,w2],[w3,w7,w4,w22,w1,w0,w2],[w3,w7,w4,w1,w110,w0,w2],[w3,w7,w4,w1,w45,w0,w2],[w3,w7,w4,w1,w0,w31,w5,w2],[w3,w7,w4,w1,w0,w31,w2],[w3,w7,w4,w1,w0,w18,w2],[w3,w7,w4,w1,w0,w47,w2],[w3,w7,w4,w1,w0,w5,w2,w9],[w3,w7,w4,w1,w0,w5,w2,w30],[w3,w7,w4,w1,w0,w16,w2],[w3,w7,w4,w1,w0,w48,w2],[w3,w7,w4,w1,w0,w12,w2],[w3,w7,w4,w1,w0,w2,w9],[w3,w7,w4,w1,w0,w2,w17],[w3,w7,w4,w1,w0,w2,w92],[w3,w7,w4,w1,w0,w2,w30],[w3,w7,w4,w1,w0,w2,w33],[w3,w81,w4,w1,w0,w5,w2],[w3,w168,w4,w1,w0,w5,w2],[w3,w29,w4,w1,w0,w5,w16,w2],[w3,w29,w4,w1,w0,w5,w2],[w3,w58,w4,w1,w0,w5,w2],[w3,w58,w1,w0,w5,w2],[w3,w41,w4,w1,w0,w5,w2],[w3,w6,w4,w26,w1,w0,w5,w2],[w3,w6,w4,w22,w1,w0,w5,w2],[w3,w6,w4,w1,w110,w0,w5,w2],[w3,w6,w4,w1,w88,w0,w5,w2],[w3,w6,w4,w1,w0,w31,w5,w2],[w3,w6,w4,w1,w0,w25,w5,w2],[w3,w6,w4,w1,w0,w47,w5,w2],[w3,w6,w4,w1,w0,w5,w16,w2],[w3,w6,w4,w1,w0,w5,w50,w2],[w3,w6,w4,w1,w0,w5,w48,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 5959 [0x8d1dfaa4e6b991ea,0x3ea19b1df11a90ea,0xf8868f1b1b6ba022,0xe3b0badb5ea8411d,0xf311df3b2bfaa1b4,0x1ea445ea03ea3b10,0x1c4efb0e844aa4e8,0xb2e2b0b88663e83e,0x3e8611df55eab1b1,0xb0e6882ea82ea0b,0xe0b1e6bea88efb1e,0xe3b0b4ea0b711df5,0xb2e4b01e69c2df55,0xe1f66d52df6635eb,0xe3b621df53b1e566,0xefbe01df1b1b8e57,0x650cebb0b811df84,0xa3f3b102df3b1665,0x3fbb942dfbb3613b,0x6881e5885e0b3bb6,0x1dfa11df51e0bd5f,0x5f1e0b5c01df3b52,0xe62bfb5fb11df6eb,0x8d01df5c11df6e50,0x11df3e0b0e8611df,0x85880e0b5bf3e0b9,0x2df10b88d5f60e58,0xb711dfee0b136f20,0xf31b1b1441812df0,0x321dfa88303ff92d,0xdf78f011df0b68fa,0x66bf88aa81b1b311,0xf0b0e4b6650e0b0e,0x81b1e0b911df811d,0x8ea0b81b0e80b18f,0x8f17fe80afeaae7b,0xbe7b1e8112ea5e80,0x66be87e1c4efb0e8,0x80efbfaf7efb0b88,0xb332e3b2e2b0ea2e,0xf6603e2b0b57efb4,0x8bf53b1e50e6ce2d,0xb5668e53e4b3e3b,0x18ea550e60e501e6,0xa2e0b03fefb0b0e6,0x60b06fea9e0b06fe,0xf11aa41faa09aa1e,0xa2e6b0223ea1a12d,0xba1b2e3b1ea111df,0x1df1b78f3bb11df1,0xa7e3b08ea81b1b22,0xaa03dfdeab12df8e,0xe65bf60afea83e6a,0x1b04fea888d818f1,0xf006fea2e0b05fe6,0xaf00fea5e1b1e6d5,0xf0e618ea0b0b6e0c,0xe1b01fefb0e6612d,0x1ea62f0afea0e6b0,0x1b1bd21df1e688f6,0xa2e61b05fefbcbcb,0x12df11aa41faa09a,0xe6b1e1b0223ea17,0xaa031df1ea821dfa,0xfaa21df1ba1b2e3b,0xf21df1b98f3bc21d,0x2ea1e03eacb1b1b,0xe2b0e618ea3e3b1b,0x60cfea80e636603f,0xb1b431df1e6331df,0xe2b6603fe2b4b4b1,0xe308fefb2e38e3b3,0x8fefb04fe0bde3b2,0xe190e4313df4410,0xe71eab0e4412df44,0x31df2e4cd4e40e11,0xdf5e71eab831df47,0xfe1abab7cd1e7931,0xe40e120e135e802,0xee86e13bf15fe131,0xe2df1b09fe82727,0x53e2b0afe80efe1c,0x1e2b08ffaf8e2b0e,0xafe712fea305fe7,0xe5223e54e24e783f,0xc31df6e208fe0b24,0x30e7b101fe32c5f2,0xf0afea52f01fea1e,0xe60dfe48f5eaf31d,0x9b2e66b6b666b6b3,0x77d31df71e7b14fe,0xb7720f7e31df737f,0x13df0e41167674e7,0xdf0e4113ae792e44,0xe4ae7114e53e4312,0xf8e52e7bbf07fe76,0xe4513df4411e554,0x44330e43e1331e49,0x11e71eab0e4412df,0x241df2e41b1b4e41,0xbbf5e71eab341df4,0xfe9b1b2eab11b1e7,0x7f77541df71e7b16,0xf6e7b41b7741df74,0x2e2df09fea6767ca,0x1b1e6641df00afea,0x7e7b42e1b841df2e,0xdf01155ae6caf1e6,0xfe0c5e310c0c0302,0xc00fe36e0107e108,0xfb0ba0e18ea0afe0,0x9e0b01fea7e108fe,0xe3ae92e3930afefb,0xe3451df6e3351dfc,0x5551df541410e511,0xdf85e1442e1c01df,0x310a2df10b0e80b2,0x31df2e15d7e13143,0xe72271e8831df17,0x1e1751df651df0e1,0x1241df8893f8815d,0xb81e1b03df605fe,0xdf210fe130e148e2,0x41df6e29e82e2851,0xf1e77e15e2b1e23,0xe711778e83e32e76,0x1abf116e58e76e1c,0x1e8112e76e1cbf7e,0x11770e13ce504fe1,0x3de2bae713fe16e7,0x61ffe22c2df206fe,0x2df010332e21e3ce,0xcf33a8f010daf060,0x701a51df5e3a0f38,0xf5af752df055100e,0x1df3b61df02e5063,0xe03c050703c5e307,0x3761df1e3a8fbe32,0x52e3861df961df7e,0x1df005505a61df1e,0x1028f0702df010d0,0x5100e701b51df5e3,0x3ebf00e506f7f605,0xdf0e03c050703cbe,0xe502fe31e0300d61,0x1df003e505c61df5,0xf6b6b1e3ebf330e0,0xdf151df802df871d,0x5de7b5e0b6b6b251,0x6e6b1e0b2e51e2b5,0xdf6b971df6b52b2b,0x506fe7b04fe0b771,0x4613df0e4112b52b,0x47e14e709feab92e,0xeab9e7c71df703fe,0x144de2b9e11e705f,0x2b0ffe4aaf01fe41,0xe5b01e1df000e19e,0xaa07b1df109b9b40,0x991021f0013e06b,0xb0881df014414bf9,0x1df1e9f5f0e98e0e,0xf4681df14f1df918,0x402df1381df42b2d,0x1a2df38a5f892df8,0x91dff5f01e1384f,0x10099f81dfd8f3e9,0xeb46f981dfeb144,0x1df09110e9fa81df,0xf99091df0101e958,0x407b4c81df41194b,0xdf80502df1481df1,0x202030ebeb606781,0x103fe921f03fe930,0x81df040010141414,0xe91e068f00eb0ebb,0x1e11b6e938e91b6,0xff91df01fe9e91df,0x1df0b14411e90a1d,0x27f891df00b97f79,0x400101414141e10,0x11df000b00b991df,0x1e21e37ea331e00,0xdfb81df1213e252,0x2a1df8ef20df6df2,0x20df991df4ef20df,0xe02004b36e3b5e2f,0x60010038f7e06ea0,0xb000b4e0a0e0100,0x11ea10100a91df0,0x22e04e3b0e0b4aa0,0x691df3e05e3b2e,0x24e020e01001e2,0x200110100b91df03,0xaaf0e914e02e3b02,0x1f9994f2e9f2f5e9,0x91df05fe921f4e92,0xe91a1df3e90a1dff,0x14001014141413,0xdf00cb0cb2a1df04,0x16e0821df00cb111,0xaa4e13e1df114001,0xe1016f0043e06b,0x18e08aa00e19b9b1,0x6f01fe9bce2b02fe,0x3e11e010fe84e9b1,0x14405e85e40e1440,0x3e100b8f4e0300e,0x2e11e08e80e02e1,0x1443e10e05e51e02,0xdf0e411447e8ae41,0x6a1df111e8de45a1,0xf8e10e05e50e21e1,0xe43e11e89e14a1d,0x1413141e815e40e1,0x7e4ba1df7a1df0e4,0x119a1df8a1df188,0xf00e102201e81e10,0xb7330e0101e14a1d,0xe54e04e7100407e2,0xe01e200da1df001,0x9b05fea2e03e57e7,0x6b6b0afea13fe86e,0x5f5e9b0e1aaf11e0,0xb16f9b9b13f2e9b6,0x1a16b8e9b16f4e9,0x8a1df143f216a1df,0xb1e5b190f019a1df,0x2203e9bca1dfae9,0x16e0aa0a06ba006b,0x5b1104e1df006001,0xf0e02d1df04e6b5b,0x5b5b880e0a006b1d,0xe50aea1dfa08aa,0xf002006b6b0e5b7e,0xa01445b5b1105e1d,0x5b5b330e021e06ba,0xb1df0053b3b0277,0xe31e20e5b4e030e0,0x6e309fea3e3be3b7,0x6fe57e4b2e20afe5,0x2fe4b07fe3b55220,0x1df5b5b0e106fe50,0x4190e5b4bf5b5b6f,0x112e8beb5bdb5b14,0xe8baa6b144100100,0x1dfdb0e90edb7e93,0x1dfdbdb0e4dbdb4b,0x8e21e1c9b105e17f,0x1df6b1a5d1dfa4e1,0x1c4e14edb002e23b,0xb1eebdbdb0ea9b1c,0xb2b2b55e0dfa05e6,0x223e6bebeb115ed,0xe0200db2eeb7edb,0x53b3b02778b8b33,0xb8b114e049f0e030,0xe8bae06baa01448,0x1e1c8f08b8b5b1df,0xc8f8e21e1c8e13e4,0xe4002e24aa1e10e2,0xf40e1228b1df21a3,0xac2df6bdb1e6b06,0x6b1e90e6b251df6b,0x6f10100e136635e,0x6b0224e6ba6b6b1,0x1e0444eeb1771df0,0x30028f00bc2df003,0x300866014419110,0xe030001f00e52df0,0x221e04e9000e1df2,0x1221e00eebaa0144,0xe0cb1df090b1f090,0xf3e0eb0c1df00140,0xdaf0a42df03090c,0x1df80111e4115e93,0x1ebeba3f0852dfeb,0x90cfee90bd1df01e,0xfb1df014419b1f1e,0x90e18b1df11e0eb0,0x1412e9bb1dfeaf4e,0x1df92bf00eb40014,0x5b14414b1dfee9fd,0x9111e8beb5b2c1df,0x44199d05fe9dd1df,0xf8bebccf3c1dfeb1,0xb1df7e98ba4f4c1d,0x14141412e9bb1dfc,0x1b1b8beb5c1df8b4,0x814414f1df9dbee9,0xf2a2df3836f992df,0xe1dfed1df00e1330,0xe1b1fd1df1b5e91,0x1102206baa6b1441,0x414119d03e9eaf09,0x8b311dfeb6c1dfeb,0x12e1df15f8b7c1df,0xea0e11ea1e13ea5e,0x49e10e22e1dfae21,0xe10e0a113ea002e2,0x56604e10c000c003,0xb1a6d1dfa8e1be05,0xb02e21e06b6bc5f6,0xe1c0e1be9b4e11b1,0xb0e9b223e1df6e21,0xe9b142e26baaae11,0x8b8b330e022aa110,0x2e6b001e3b003e6b,0x3b2e03e6b5e8bce0,0xb94e6b1eeb1b1b1e,0xb68e2df6db83ea96,0x4e1df2e6b56650e6,0xeb10e6b1ba096b6b,0x6b23d1df26e6b4e,0xfdbdba000ea101df,0xadbebdb881df443d,0xe6b1eaea1dfa01e,0xbdbab1df0edbae3b,0xdb2c1df3beb1df1d,0x1edb0220dbdb3ea,0x56602778b8b330e,0xde2df0e03e290030,0xbc005e1df2e030e0,0xa0220145e8b1e02e,0x21e8b0b43df8e06b,0xb1df002b6600e,0x1e25e8bae030022,0x3b81df2e5f6e0220,0xb1df2e25ea5f1df3,0x6e252db3e2520325,0x1c1df20c1df22e5f,0x3b5e2b3f5c1df122,0xe0203b1d1dfd6f6e,0x6b6b5e05eadb880,0x8c1df06c1df3b5e,0xa9b1eadc1df1ea10,0xe2db332e03e3b0e0,0xdf26e0f8f007e3b1,0xac1df09c1df07c1,0xf5e02e3b02e29010,0x16f5b6f1df5b9921,0xdfdb07f1dfdb9b9b,0xb43df00db41f0443,0xf99b9c8f3e900fd0,0x1f8b90cf090bf906,0xdf5e1bfd1df1b8bd,0xf9b09bcf0df9b2e1,0xfe5f05e1b9bd7,0xea38f0ea001fe1b,0x6baa095e3b01fea1,0xf06ea0e1b01fea1e,0xfe1df3b3b66ee1d,0x1e21e001feaebeb0,0xde3b8e210e2691df,0xe20e1b04fe232209,0xf1df1e3bdbf2e3b2,0xf1df3e3bee25b001,0xe41194bf6e91e3b2,0xbeb6db65bebeb111,0xfe935b28b25b38be,0xf1df00fe96f1df0a,0x4141414141411e94,0xbdbeb8beb5f1df8b,0x125fdbdb8b411dfd,0xb81e1c03df605fe,0x9b7f1df07fe9b8e2,0xfe19e2b9b0cfe85e,0x7e711770e13ce504,0xe91b9009fe512fe1,0x6e90e1b2e9013dfd,0xdb60ebeb110e4011,0x5fe930202030806,0x1014141411e99bf,0xf00eb0ebaf1df040,0xe1b05fe11e0511d,0x6e9b5e25e1c02fe1,0xb1e01e1c1e208fe1,0x6b5e0b00e1b07fe6,0x6b060103020201fe,0x1e0de6b04fe0b96b,0xe1b003aef8f6e3,0xb6055100e70225e3,0x8f01e23e30e503b3,0xe50025e500fe30ef,0xe33b005355bf1df0,0xde3bde10cfe2a7f2,0xfe29e511fe71177,0x213e3b113df6e3b0,0x1b5e201fe6b0b0e,0x6bde0b1e21b1df22,0x22e30ffe21e004fe,0x3bde201fe3ce3b8e,0xe3b5e2c91df5e27e,0xdf0e210e3b7d1dfc,0x230109de3b8e2081,0xf1e3bef1df2e3b1e,0x35e3bde25b00ff1d,0xe3b213df00fe3b6e,0x2b2baa07fe2b2e33,0xa06fe2b6e37e2baa,0xb01fea0b0ea10ffe,0xe006fea03fe0b4e3,0x6e3bbead91df5ea1,0x1df0ea10e3b8d1df,0x801095e3b01feaf7,0xf3b3b66102df05ea,0x3feacbcb00202d,0x80e13bf1144ae11e,0xf104f1e784a2df1e,0x1e81e1d02df1c02d,0x2df902df10e7227,0xb13fe181104f1e1a,0x2b02df2116eabce2,0xfe2be71e208fe82e,0x4e260f01fe27b301,0x2e1233221afe58e7,0x351df1713dfe02df,0xf8cf02df1e8c2e13,0xe360f1fbf48c8b1d,0x1df414b02df1e811,0xe5abf14212df41c7,0x80b5761df5012df2,0xf8112df841410b0e,0x1e1aaf11e911611d,0x12c8f2c8f2e21c1c,0xe144002e24aa1e,0xf02df21a4e40e144,0x21e1c444e1c4e122,0x8abab008e2b7ea3e,0x8112df57eab2ea0e,0x6fe4884efb2e7bde,0xeab340e15e75eab1,0x7412df3e7312df7d,0x6fe9b1e703fe7b2e,0xb72b7de7b00fe0b0,0x1445e25e1c1afe12,0xab2e2512df2ceab1,0xd23df6b011e206fe,0x1acac0e6b2e96b6b,0x24e6baa06f906f99,0x1e6b971df006b02,0xa71dfb71df1e6b1b,0x62fa21df9e6b9ecb,0x2df912dfaa116363,0x8af71dfe71dfaacc,0x12df3b3b666ea0b8,0xea880e3b9b1df3ba,0xb1e64b4b3e0b1e81,0xb812df03fe0b3e4,0x8a6680e0bb12df3e,0x64b64b1e0b2efb8a,0xb661e9813df0afe9,0xe6b4b4b0e601fe6,0x97e6b671df0e6b1b,0x6b6e9f12dfe12df9,0xb16fe464b64b04fe,0xdf7ceab884400fe2,0xdf0007fe2b7e7122,0x9091e3b23df33b2,0x232df33009090909,0x1df00132df003093,0x32c2df092df330cb,0xdf1e34b2df1b00fe,0xdf0b2651df772902,0x332df3300becfe22,0x2e4c2e3a0f3b4f33,0x2df3385f3432df33,0xb3532df33770072,0xdf330811df000b30,0xf522df311f0e3a32,0x22df93451df9913d,0xdf9922df9581df96,0x2df90b9c22df94a1,0xbb1dfeaf9b32df63,0xfb4f3642df422df3,0x2df3cbf3a22df3a0,0xc32df732df30b3d2,0xa02df861df961df3,0xf931dfb22dfb02df,0xf22df0b851df751d,0xf0df032df2e0b2cf,0x74f832df822df0bd,0x11df0b932df0bbbf,0xdf10e79919e35e99,0x150e9d13df9915a1,0x9bd1df0e9f13df99,0xec2df3011e4111e3,0xe02df6e3b61df5e3,0xe40111e3522df6e3,0x6f0dfb52df055110,0xdf0b42df0807f0df,0x10e51daf076f0462,0xdf711a11df005400,0x3107e2df17ee2f23,0x211c61df1b1b7ae8,0x4e81e1722df128e7,0x5e89e51122162df2,0xafe1c13df112727,0x53e131552df110e2,0xe1a61df5e42df2e,0x22df8e134e1b02df,0xdf0e82e144e87e18,0xe700fe18e77e8f42,0xdf3e94e7512df0df,0x5114411ee54e9922,0xe45e3033df34412e,0x5e7212df05fe703f,0xe3a22df3e34e7fbf,0x5452df7e569f7e54,0x133df0e03e5a6f0e,0xfb0e06e3b000e900,0x23e06b003e63006e,0x603e900e12df092,0x5e500c42df01440e,0x1af00362df0034e6,0x88e90d13df7e0300,0x223df001e81e918,0x30b52df07e5660e9,0xc7e98c11e0f51df0,0xe9c22df6e9f12df8,0x42df48f114414411,0x1d31df48f441140d,0x952df01e0b1e400,0xf33a3f0c6f0562df,0x8e55e3233df3ec2d,0xa52df3b5515b52df,0xfe50e3bfb1df3b,0xd22df8e3ae5be2df,0x3e5b62df05fe51e3,0xe4be763f0e5662df,0x4e7122df15fe701f,0xf02fe83e4032df43,0x3df0e0488440e85b,0x3df00e9002e90043,0x144221e02e90032,0x1b0033e00ecbaa,0x1f090122271df003,0x2df0900132df0905,0x4001014130100f3,0x33e060080cb262df,0x3cf00300762df00,0x4e59e3b00633df2e,0x3e633e01e0b066,0xf00b0e04efb471df,0x2df04e530100342d,0x33e06607e50015,0x100c9f00300862df,0x23df00302fe93301,0x1e6010e41e30e903,0xe323d61df2e310e3,0x11e2b11e3232dfe,0x62df00e500144114,0xdf06005401df6803,0x1f0e6f0762df0f52,0xfe45e3733df34410,0xf334e7fbf0efe703,0x62df08fe51e3432d,0xfc2df335599f0e50,0x62df8e55e3833df3,0xc1df2262df252153,0x3de5503dfce52e20,0xf0afe51e3532df3e,0x13df00e1f0e5862d,0x23df996a1dfae90f,0x51f90cf990cf6e92,0xe0cb0a52df014419,0x171df030462df032,0x32df4e90e1f02df1,0xdf142df4e9b32df6,0x11400141415e9042,0xbb11df00cb441140,0xc21df80562df0cbc,0x5070dc7e30e188f,0xf010462df013e0dc,0xf6e3be2df6e3be1d,0x7e3012df3a8f33a8,0x2df4e3c32df732df,0x2df1e55e3642df74,0x510401052df705e4,0x62df055c11df000e,0x330131df231df806,0x832df11fe7ee4be7,0xf3e434e7242df4e7,0xdf0011ae54e4f42d,0x5f1e0b0551df0123,0x10562df011e06eb,0xb62df3e50e6ee1df,0x30662df032e00b55,0xb0e8112df8371df0,0x42df3e0b932df3e0,0x5800889e0b442df5,0x1040252df352df88,0xb55541df641df55,0xe0bd5f0b0bd5f1e,0x2df013e0202e27e3,0xe30e66e3dbf01076,0x6e323571df33ebf3,0x2df842df3e3a32df,0x40127002e2b5e364,0x862df08660054210,0xdf010330331df680,0xe21e3081df0100d2,0xe0300072df0e0202,0x2b1e680221e72e21,0x2fce329e3ad4e32b,0x6e2b1e3f62df331,0x172df006003e0c0,0x4e71e37e516fe133,0x2df1122f2ee17711,0x4e29e307fe56e157,0xa72df8e91e64e25b,0xf14e21e366225b00,0x72df231be2b3c72d,0xdfee900fe32c2f2e,0x2b111e41e21e9423,0x72df8e92b2b1e62b,0x5b1b7d1b5bb72df7,0xe32b330e121661df,0xb11e3d72df3345f8,0x2df33414133142e2,0x2f2e362b62b0e3f7,0x1e12e36eab1cfe44,0x2feab1b0e4482df4,0xdf0e3f6f2e3fbf30,0x6fe7b33d3f0e3782,0xf31e7b08fe9b1e30,0xbd4182df3f1f22fb,0xdf50e232306fe7b4,0x26ea1e32255151d2,0xf2982df2322a82df,0xe55e0bee52e21c1d,0x33ee5561df0e51b0,0xfe51e3882df33e3f,0x5f1e910e5b82df0a,0xf9e91df1e9091dff,0xdf9523df7a1df9f5,0xdd1dfed1df1e9623,0xf2d2dfcb1441e100,0xf4f3d2df0cb3f0d,0xe9622df0911b04e9,0xdfc92df81441101,0xe933e4f6a2df38af,0xe43130e11b1b9e14,0x80e17b7b1492df13,0xbf1130e10e72271e,0x1e1822df722df113,0xe788a2df1e81e11b,0xbe18811b1b8810,0x9e71eab0e13e44e1,0xe7141e101e7922df,0xc02df4c3fce41412,0x1eab0e11e4d02df4,0xe7c3f1e7b22dfbe7,0x1eab7492df7abab1,0xdf523df00e1431e7,0xdf90e899184e9933,0x14410099823df723,0x2df6b6bd12df1e0b,0x6be51df66a5f60c9,0x9c22df04e902206b,0x4192df48f144101e,0x2df311e31df48f41,0xf1b1ba92df357faa,0xb981dfa2d2dfa36,0xa1df1c92df1791df,0xb61f3c1dfb92dff,0xe860b19f0e0b8aa8,0x2df4e0b0e4b664b1,0xb61f1e0bf22dfe2,0xdf414392df292df1,0x2df19f0b141df041,0xfba2df36bf0b0b1b,0xe4b0fbe40e0b3332,0x83e41e8689af4e83,0xb0f1e7032dfbe70e,0x80e7818f8774e877,0x9a33df623df01484,0x23df90e31310333e,0x6514410099a23df9,0x872df023f9f1e356,0x6a2dfb72dfa72df,0x161df061df2284f2,0xe3232df3311261df,0x104e3d72dfc72df0,0x2df83ca2df414144,0xdf92f311501df8aa,0x3d2df230f1b1b3a2,0x2df1891df3a81df2,0x1df5a2df2b1df16a,0x2b662b2772395f4c,0x332df5e32302f0e3,0x4e3092dff82df0e3,0xf83da2df4141395f,0xb7f302f31bf8ba2d,0x493f3e481fbe41e3,0xdf4282df1e31eab2,0x61df4361df3e4482,0xdf40e3432df30e44,0xeab381f0e31e4782,0x47a2df111eab2e70,0x41b]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w3,w6,w4,w1,w0,w5,w12,w2],[w3,w6,w4,w1,w0,w5,w2,w9],[w3,w6,w4,w1,w0,w5,w2,w92],[w3,w6,w4,w1,w0,w5,w2,w30],[w3,w6,w4,w1,w0,w5,w2,w33],[w3,w6,w4,w1,w0,w5,w9],[w3,w104,w4,w1,w0,w5,w2],[w3,w42,w4,w1,w0,w5,w2],[w3,w42,w4,w1,w0,w5,w2,w9],[w3,0xccccccccc0c0c0c0,w4,w1,w0,w5,w2],[w3,w51,w4,w1,w0,w5,w2],[w3,w51,w4,w1,w0,w5,w2,w30],[w3,w19,w4,w1,w0,w5,w2],[w3,w19,w4,w1,w0,w5,w2,w33],[w3,w19,w1,w0,w5,w2],[w3,w19,w1,w0,w5,w2,w33],[w3,w4,0xeaeaeaeaeaeaeaea,w1,w0,w5,w2],[w3,w4,0xeeaaeeaaeeaaeeaa,w1,w0,w5,w2],[w3,w4,w8,w1,w0,w5,w2],[w3,w4,w26,w1,w0,w5,w2],[w3,w4,w99,w22,w0,w5,w2],[w3,w4,w99,w1,w0,w5,w2,w9],[w3,w4,0xf000f000f0f0f0f0,w1,w0,w5,w2],[w3,w4,w140,w1,w0,w5,w2],[w3,w4,w140,w0,w5,w2],[w3,w4,w35,w1,w0,w5,w2],[w3,w4,w35,w0,w31,w5,w2],[w3,w4,w35,w0,w5,w2],[w3,w4,w135,w1,w0,w5,w2,w9],[w3,w4,w135,w1,w0,w12,w2],[w3,w4,0xf0f00000f0f0f0f0,w1,w0,w5,w2],[w3,w4,0xf0f0a0a0f0f0a0a0,w1,w0,w5,w2],[w3,w4,0xf0f0f000f0f0f000,w1,w0,w5,w2],[w3,w4,w22,w1,w0,w46,w5,w2],[w3,w4,w22,w1,w0,w5,w2],[w3,w4,w22,w1,w0,w5,w2,w9],[w3,w4,w22,w1,w0,w5,w2,w30],[w3,w4,w22,w1,w0,w5,w30],[w3,w4,w22,w0,w5,w2,w92],[w3,w4,0xf0f0f0f00000f0f0,w1,w0,w5,w2],[w3,w4,0xf0f0f0f030303030,w1,w0,w5,w2],[w3,w4,w172,w1,w0,w5,w2],[w3,w4,w172,w1,w0,w5,w2,w9],[w3,w4,w53,w1,w0,w5,w2],[w3,w4,w53,w0,w5,w2],[w3,w4,w53,w0,w5,w2,w30],[w3,w4,0xf0f0f0f0f0f00000,w1,w0,w5,w2],[w3,w4,w1,0xf0f0ffff00000000,w0,w5,w2],[w3,w4,w1,0xf0ff0000f0ff0000,w0,w2],[w3,w4,w1,0xf0fff0ff00000000,w0,w5],[w3,w4,w1,0xf0fff0ff00000000,w0,w5,w2],[w3,w4,w1,0xf3f3f3f300000000,w0,w5,w2],[w3,w4,w1,0xfaaafaaafaaafaaa,w0,w5,w2],[w3,w4,w1,0xfafaaaaafafaaaaa,w0,w5,w2],[w3,w4,w1,0xfafafafa00000000,w0,w5,w2],[w3,w4,w1,0xfafafafaaaaaaaaa,w0,w5,w2],[w3,w4,w1,w134,w0,w5,w2,w9],[w3,w4,w1,w121,w0,w5,w2,w9],[w3,w4,w1,w121,w5,w2,w30],[w3,w4,w1,w145,w5,w2],[w3,w4,w1,0xff00ff00aa00aa00,w0,w5,w2,w9],[w3,w4,w1,w0,w125,w5,w2],[w3,w4,w1,w0,w62,w5,w2],[w3,w4,w1,w0,0xff00ff00ffffff00,w5,w2],[w3,w4,w1,w0,0xff00fff0ff00fff0,w5,w2],[w3,w4,w1,w0,0xff00ffff00000000,w5,w2],[w3,w4,w1,w0,w122,w5,w2],[w3,w4,w1,w0,0xff55ff00ff55ff00,w5,w2],[w3,w4,w1,w0,w54,w5,w2],[w3,w4,w1,w0,0xffaaaaaaffaaaaaa,w5,w2],[w3,w4,w1,w0,w105,w5,w2],[w3,w4,w1,w0,w111,w5,w2],[w3,w4,w1,w0,w31,w46,w5,w2],[w3,w4,w1,w0,0xffc0ffc0ffc0ffc0,w5,w2],[w3,w4,w1,w0,w18,w5,w2],[w3,w4,w1,w0,w25,w5,w2],[w3,w4,w1,w0,w147,w5,w2],[w3,w4,w1,w0,0xfff0fff000000000,w5,w2],[w3,w4,w1,w0,0xfff0fff0ff00ff00,w5,w2],[w3,w4,w1,w0,w46,w5,w2,w9],[w3,w4,w1,w0,w46,w5,w2,w30],[w3,w4,w1,w0,w46,w16,w2],[w3,w4,w1,w0,w46,w2,w33],[w3,w4,w1,w0,0xffff0000aaaa0000,w5,w2,w9],[w3,w4,w1,w0,w5,0xffff0000ffffcccc,w2],[w3,w4,w1,w0,w5,w144,w2],[w3,w4,w1,w0,w5,0xffff0000ffffff00,w2],[w3,w4,w1,w0,w5,w141,w2],[w3,w4,w1,w0,w5,w101,w2],[w3,w4,w1,w0,w5,0xffff0c0cffff0c0c,w2],[w3,w4,w1,w0,w5,0xffff0f00ffff0f00,w2],[w3,w4,w1,w0,w5,w167,w2],[w3,w4,w1,w0,w5,0xffff0f0fffff0000,w2],[w3,w4,w1,w0,w5,0xffff5500ffff5500,w2],[w3,w4,w1,w0,w5,w90,w2],[w3,w4,w1,w0,w5,w73,w16,w2],[w3,w4,w1,w0,w5,w73,w2],[w3,w4,w1,w0,w5,w34,w2],[w3,w4,w1,w0,w5,0xffffc0c0ffffc0c0,w2],[w3,w4,w1,w0,w5,0xffffcc00ffffcc00,w2],[w3,w4,w1,w0,w5,w50,w2],[w3,w4,w1,w0,w5,0xfffff000fffff000,w2],[w3,w4,w1,w0,w5,w63,w2],[w3,w4,w1,w0,w5,w82,w2],[w3,w4,w1,w0,w5,w103,w2],[w3,w4,w1,w0,w5,0xffffff00ff00ff00,w2],[w3,w4,w1,w0,w5,w139,w2],[w3,w4,w1,w0,w5,w12,w2],[w3,w4,w1,w0,w5,w12,w2,w9],[w3,w4,w1,w0,w5,w142,w2],[w3,w4,w1,w0,w5,w2,0xffffffff0000f0f0],[w3,w4,w1,w0,w5,w2,0xffffffff0000ff00],[w3,w4,w1,w0,w5,w2,0xffffffff00ff0000],[w3,w4,w1,w0,w5,w2,0xffffffff0c0c0c0c],[w3,w4,w1,w0,w5,w2,w148],[w3,w4,w1,w0,w5,w2,0xffffffff0f0f0000],[w3,w4,w1,w0,w5,w2,0xffffffff55005500],[w3,w4,w1,w0,w5,w2,0xffffffff55550000],[w3,w4,w1,w0,w5,w2,0xffffffffc0c0c0c0],[w3,w4,w1,w0,w5,w2,0xffffffffcc00cc00],[w3,w4,w1,w0,w5,w2,w17],[w3,w4,w1,w0,w5,w2,0xfffffffff000f000],[w3,w4,w1,w0,w5,w2,0xfffffffff0f00000],[w3,w4,w1,w0,w5,w2,0xffffffffff000000],[w3,w4,w1,w0,w5,w2,w30],[w3,w4,w1,w0,w5,w2,0xffffffffffaaffaa],[w3,w4,w1,w0,w5,w2,w33],[w3,w4,w1,w0,w5,w2,0xffffffffffffaaaa],[w3,w4,w1,w0,w5,w2,0xffffffffffffff00],[w3,w4,w1,w0,w5,w148],[w3,w4,w1,w0,0xffff0f00ffff0f00,w2],[w3,w4,w1,w0,w16,w12,w2],[w3,w4,w1,w0,w139,w2],[w3,w4,w1,w0,w12,w2,w33],[w3,w4,w1,w62,w5,w2],[w3,w4,w1,w147,w5,w2],[w3,w4,w1,w47,w5,w12,w2],[w3,w4,0xf0fff0f0f0fff0f0,w0,w5,w2],[0xafaaafaaafaaafaa,w4,w1,w0,w5,w2],[w112,w4,w1,w0,w5,w2],[w7,w4,w8,w1,w0,w2],[w4,w8,w1,w0,w5,w2],[w4,w1,w0,w111,w5,w2],[w4,w1,w0,w31,w5,w2,w9],[w4,w1,w0,w5,w34,w2],[w4,w1,w0,w5,w16,w2,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 4090 [0x1df3b81df24d2df2,0xb1aa2df13ca2df99,0x4b71f5c1df9a2df4,0xe4b0e61b2df82aa2,0xdf3e4b224bda2df1,0xf4e4b22d2f24bba2,0xe4b882df1e4b532d,0xb140e877371f0e31,0x1b1b4b4bea2df6e4,0xf1e921fd8f3e903f,0x9723df8a1df9f91d,0x9fd1df1b3e9923df,0x206baa6b14410e1b,0x3e9632df092e102,0x141414111b03e91b,0xf1b1b878f1b1bcb4,0x1b373f1b1b8bd21d,0xab009e41b1b4af1b,0x4832df040e13e75e,0xe73eab0e1b3e401e,0x6c1df1b0e0a0a111,0xa81b1bfe1df1b1b1,0xb2e8066556688a,0xe82e0b01e0b932df,0xf1b41b1b592df1b0,0xb31b0b1b0e0b741d,0xe02021b1bbcf1b1,0xf1df1b1b17c1df1b,0x1e3566527721b1b1,0x2e3a32df5e32323f,0x311b1b092df1b330,0x1b1b83ea2df41413,0x90e1b31b0e3431df,0x90a1df5e9f81df4e,0xe9823df999a1df2e,0xb9fd1df2e9a23df2,0xcfb92dfcb14411b1,0x98b29f5a2df8bcbf,0xb7e9b32df132dfae,0xb414141414140e11,0x1b1bcb8bcb9a2df8,0x35e818fe11e8b98f,0xe11e40e130e120e1,0x1b6e1e32dfd32df8,0x1b0dfe9272703fe8,0x65bcbcb111e4111b,0x25b38bcbcb64f0df,0xf32df00fe935b28b,0x1414111b6e9042df,0xcbab2df8b4141414,0xb8b221df1b1bcb8b,0x5b21f5b3e9e7f1b1,0xe8b95b5b91a1df1e,0xbaa6b14412e5b990,0xb2e9142df08e93e8,0xdf1b1bcb414115e1,0xab18fe4111e8bf21,0x9eab2e10e435e75e,0x3feab1b6e7242df7,0x5d2dfbb2dfaa1e70,0xf1e0ba38f291dfaa,0xb1b3b3b666eaa91d,0x81ea880e1b8c1df1,0xb4b1e64b4b3e0b1e,0x42df342df02fe0b4,0x8a8a663e81b6e0b4,0xea61b64b1e0b2efb,0x42df07e0b0e6002f,0xcb2df61e85e1b665,0xe60e1ba841dfaa66,0x26d2dfeb2df22883,0x2e322691df491df2,0x1b1b5e3b2e2b91df,0x221e7220e1b9c1df,0x6f4e32b2b1e62b2b,0x62b0e30c0e329e38,0x70f2e3642df2e31e,0xb331b0e3092df0e3,0x332fb2df277276e2,0xfe277f2e362b62b,0xe2b4e31e21e31e60,0xe1b220e3842df335,0x77f0e2338e2b0e37,0xe2591df20c2df233,0xc2ac1df1b1b5e3b2,0x642df32b662b20c0,0x31b1b092df333f22,0xc2df0e0c1b1b6e2b,0x62b60cef0df0c0c3,0xefe2b9f2321c2df3,0x2e1b1e6842df2e60,0xf223e1b16fe2b0e3,0xfe18e203fe1332b9,0xeab11445e25e1c10,0x2bbe6b6e0b1e003f,0xafe90d23df0e00e,0x6b6b03020201fe6b,0xfe6b251df6b6b01b,0xf10e79918e31e004,0x3550e9133df991b8,0x9433df99130e912e,0xb2df05fe90e1df0e,0x6055110e40111e93,0xdc2df07e95503b3b,0x143e528f01b01b0,0x5355fc2df0e50013,0x1df5e93af2e33b00,0x33df99ba1df2e909,0xe1df5e9a33df2e99,0xcb110e401108fe91,0x2030806bf0df60cb,0x1014141415e93020,0xcb0cb4d2df0400,0x2df24fe11e0321df,0x2fe2b1b5e83e12e,0x1143df2e11e28e7b,0xe1df2e2aa13e52f1,0x2e24de122e1df22,0x14ea0e1aa00e1aa0,0xffe13e23ea2e1aa1,0xe7bbe2b66a03df62,0xe2b32fe1aefb4e1e,0x11aa1100fe511aad,0xb8d2df5e3b6e1ae5,0xa6e2b00fe3bc1df3,0xf0cfe11e36863e51,0x8e24e9b16fe1b33d,0xaa7e29b9b8ea11aa,0xc33df08feaaefb11,0xfefb7b08fe48f9ea,0xf2e66b6b666b6b0a,0xe52fd33df00fe52,0xd42dfc42df1e81e1,0x11dd1192df1a9f28,0xb1a2e29ba52f52f6,0xdf69d2df68682ef,0xe9b11243df2e1697,0x3dfa0e1de8b3e201,0x6b6bc31df6b1ad0,0x7e20c01e11b0113e,0xe80cfe23e03e1c70,0xfe50c0c221e7b0df,0x166e03df62bfe10b,0x19e0c0e148e20b81,0xf33df0afe1ae0c1e,0x81166f03df614fe1,0xc0e11b0e18e9b0b,0x332ffe1ce0c1e1de,0xae54e1aea11aade5,0xb6e76e2043df73e2,0xdf223301e27b77e2,0x2e27b5e50e2ee2,0xe2b2afe1770e27e5,0x1e9b1e1ee2bce7bc,0x11b2e21c1c1116f1,0x11e42e26baace11b,0xea5e23e1c3e10e9b,0xe86e7b1e2b03fe89,0x2fe1c889efb3e7b6,0xa4e7b01fea07fe81,0xf01e81e106fe9b2e,0x2b5e1b153f21f42d,0xdf1b941df1b0e45e,0xb2cfe16e0be7ba41,0xe1de2bee51177de2,0xb9e840e13de2b2cf,0xfe811fe1cae2b0e1,0xe1bae2b3e9b5e215,0x16f11e9b1e1ae2b0,0xb2e21c1cca1df1e1,0x2e26baaee11b11,0xe1b010e01c1c11e4,0x2b32fe13e21e1c11,0xefb11aa7e2be7bde,0xc1df1b1b5e3b6e1a,0x52df152df1e81e1d,0x11b1592df175f282,0xf68682efb1a5e2b1,0xdf012fea21b61e2d,0xbcb2df2e1b1e6352,0x2e67b7b9ea3e82e1,0x2b2cfe188ce63e1b,0xe2de2bee0c0e13de,0x7b16fe2b01fe313f,0x2fe306fe9b3e28e,0x6fe9b1e0b5e37e7b,0xe52b2b7de7bbe0b0,0xe7b08fe0b12fe9b2,0x3e0b8e51e2b770ef,0x3fe12b2b772b2b77,0x2e86e50e1204fe83,0x143df09fea0c70c7,0xefb0e52f06fe15ea,0xfe1aefb11aa1112f,0xfe17e2243df0e206,0xe0c0e11b11be0c1a,0xe7b4e25e1c3ffe1c,0xdf6e23e1cee11e08,0x25e1c18fe14e23e1,0x1e01e1c1e22e9b5e,0xb6b543df2e6b8b8b,0xe07e6bde8b5e3b96,0xe6b05e3b30060034,0x3df2e6bcb6b5e3b1,0xacac6b6b096b6b74,0x6baecb1b6b1b0e6b,0x1df06b2303df2ae,0xaa65652e6b003ea2,0x8fe0b9e07e7b1e0b,0xb68e7b2e1b6e7b0,0x6e18e1b631df1b0b,0xec1df1b1b2e22e0b,0x7bfd2df2e204fe0b,0xdf2e6bcb6b2525de,0x43df6b0096b6b743,0xb1b0e6bacac6b6b3,0x3df2ae6bcecb1b6,0xea1e1b001df06b24,0x3b1b1b5a3e1b1e00,0xfea07fe0b0ffea0e,0x1e64e0b6e60b0b0d,0x665e2b25fe813fea,0x3fea1e64e7b7e688,0x52ae5660ffe5ee31,0x310fe811fea2e60e,0xe68866887e60bfe5,0xb109e2df07ea1e32,0xfe2b08fe31e034e2,0x15fea330e2b4e31e,0x6652df0166012b2b,0x3ea4b4b00792df1e,0x4fe2b7b4ea7d2df,0x79f6601e566037e6,0x221cfe5ee315fea6,0xa443df0afea2e255,0x52df612eac12df9e,0xbebdbdb992df1e68,0xe62ea8e2df09feae,0xb3e31e60e6b0e695,0x6b0543df00302fe6,0x6b19fefb01fe0bae,0xbee6b2e66b6b666b,0x1ce6b643df9e6b0,0xf66952df06b6b55f,0xf930df00a92df0c4,0x300e618fe6b930d,0xb04fe6b5e0b1e066,0xb743df6b6b0500e2,0xee0b8e6b4e1df0e6,0x6b6b03020215fe6b,0xdf4e01e51e060109,0x57e4b001e3b00843,0x3e65e5009d2df00e,0x49e04e66b0660030,0x4fe2b5e0b6ea2afe,0xfea2e68844887e60,0xb6613fe505fe313,0xea332e655660e5ae,0xd2df0ea09fe0b0ff,0x7e64e0bcea7b4eac,0x5fe813fea1e64e0b,0x866887e688665e52,0xb2afe815fe1c2e68,0xfe811fea1e2b44e2,0x6e2b02fe82e2df10,0xbc8b8b1e64e7b7e6,0x900053df00ebc00,0x149e8b6e0943df0e,0x600506ba07000e20,0xf3e01e1b3e0223e0,0xe58e4b5e3b00153d,0x6607e5001e2df03,0x8ebc3e36e02b2b3e,0x943df0031ebc3133,0xe343e506fe3bcbc0,0x1e60e360e5002e20,0x1b00220f8f306005,0x30e0202e21e301b0,0xe32f1df0e1b3e01e,0xe52e1b1c2df1b02f,0x26e1b0e36605e1b5,0x8b8b0e1b87f1b302,0x53df00ebc00bc,0x9e8b6e0a43df0e09,0xb00506ba07002014,0x20e01e1b1e025e03,0x319fe2b04fe310fe,0x6c52df2e610fe27e,0xd92df12e6e62df2e,0x7001b15fe2b4e801,0xcfe4b11fe201b00e,0xb255222e515fe2b0,0xf0f2df2e26e6b1e0,0xdf21b1dfbb227f2d,0x9fe0b2fc1df21f2,0x252255225516fe7b,0x6d52df2e613fe252,0xf92df12e6472df2e,0xf19fe2b4b4bc0f4b,0xe50e20b2e2bce2d,0x2177111dfe529fe1,0x2205fe521fe712fe,0xe56e127722772277,0x9715253df59f2df7,0xe10d1df14f2df177,0xefe2125fe505fe71,0x277221ffe505fe70,0xb02fe0b14fea2232,0xbfe255222e51dfe2,0x52df2e64e2b43df0,0x2df12e6672df2e6e,0xe2df18fe2b8b002a,0x4e2010322092e2bd,0xf20e0d43df04e230,0x2c00e72df100a72d,0x21e04e23003fe2b,0x2febc20e021e01b0,0x3df3ebc103c43df0,0x662b20c0c21ebce4,0xdf082f22f52df02b,0x2c17f010b72df972,0x7e2b2c02c3a2df2c,0x4e0c0020c0c1040,0x3020306002b66806,0xbc25e31e20020010,0xdf052da1df00e7bc,0xc06e30e5bcbc2843,0xe1df0ebc053dfbcb,0x71040225e508fe35,0x53b3b80604e50027,0xe4202ebc09e33b00,0x222feab7b25e316f,0x2fe21b0e2bf2df4e,0x22e51ffe2b04fe31,0xc2df2be30ffe2552,0x1e318fe2b3e32e22,0x2fe0b14fea4e322,0x9b255222e51dfe2b,0x77062df71e7b12fe,0x77482df382df705f,0x4d77a2df77d9ff0f,0x72277227718fe7b7,0x162df2e615fe2722,0xe6682df6582df2e6,0xb11d0f18a2df3212,0x7b2e2bee2df1bfe2,0xf26ea0e4b20e70e2,0xf5003df1e522103d,0xdf2df2559515353d,0xfe509fe4b21d1df2,0x23e5203df5e50b19,0x612fe501fe315fea,0x12fe20e2b662e5ae,0x2552220fe508fe0b,0xfe314fea22322552,0x255222e51bfe2b00,0x53df20ea222a1df2,0xf1e2922453df2e25,0x82df2262dfe5f2e5,0xb2dfa1f9a2df1229,0xe26cae3b9e236d3a,0xdf2202df2df236c2,0xdf08fe2501e25ef2,0xe6362df2e64e2453,0x12e6e82df6d82df2,0x9e24b4b00aa2df32,0x5fe2b7b4e2ed2df,0x6e1201b0e2bff2df,0xe1df1e7011e05e3b,0xe0b110dfe520fe77,0xdf1e1b015e06e6b1,0x14fe7b0cfe0b8e1,0xe32e230203020020,0xdf1e2b012e09e2b1,0x23fe2bee36e2b9e1,0x32e000fe83cfe133,0xe0b12fe9b44122e1,0x1b0e2df1b3e2b0cf,0x1bde7b3e1b1e7b2e,0xb071b1b6e0b1b7bf,0x1e2b03020302b1e1,0x25fe2b04fe30efe2,0xfea04fe0b16fea33,0xde312fe288ae3b12,0x7fe23312e29b2df2,0x224e31e22e3ce3b0,0x11ae7deab3cfe433,0xe1b015e06e6b1e0b,0xfe7b0efe0bae1df1,0x31e2b0302032e012,0x17e0db05070db1e,0xdf1bde3ce1df1e1b,0xb2c2df1b33e1b4b2,0x1b012e1b5e5312e1,0xe1b355503df0e51e,0x31b1b4e361e1b082,0x4fe0b12fea1e1b6e,0xa2e2dfa14e1b3e20,0x7e0108e1aefb07fe,0x8fe3de1df1e1b01,0xb0afe3b1125fe0c,0x2fea3323fefb0cfe,0xa2e2dfaea04fe0b1,0xffea88ee68e7b4e,0x2df2e1b1e6562df0,0xa4e2dfcea12e1bdb,0xfe26b6b06fe67b4e,0x312e22c2df2de30e,0x2332e21e316fe2b3,0xb1e6762df2e609fe,0xb6c2df1b5c2df2e1,0xe25e2dfce23212e1,0x531df4e60bae67b4,0x2fea1b1b0e23e1b6,0xdf2e1b1e2862df01,0x212e1b8c2df1b7c2,0xe67b4e26e2dfce23,0xfe0b06fe9b5501f,0xbfae7b0e2df2e2b0,0xb06fe9b2b1b1b77,0xe30e2727de7b00fe,0xe64e2553df04fe20,0xe6a82df2e6f72df2,0x6fe2b344f3ca2df1,0xe2103df22ed6e291,0x3df1e26e6b1e0b1,0x7b01fe0b23d1df23,0xf2e60dfe252502fe,0x36c3ea2df1e6b82d,0x8fe23c2df2fb2df2,0xe20b5e6203dfde60,0xdf1b1b5e3b6e1333,0xdf962df1e81e14d1,0xb1fa2df166f28a62,0x8682efb1a5e2b111,0xe3b6e121b6903df6,0xfe36d1df3bd03df5,0xe36863e51a6e2b00,0x3fe509fe712fea1,0xe30afe9b24e5de63,0xb1e31e7b1e3de7bb,0x7de7b00fe0b08fe9,0x71e7b06fe9b2b72b,0x513df76af77413df,0xc70c702fe7b7e0f7,0xf2e3033df3392e30,0xf2e3071df5e3233d,0xf1e3913df6e3713d,0x13df5b41df77a13d,0x23dfb13df58f0dfe,0xc13df1e5f41df0d0,0x21df5123df5564f5,0xdf1e3b23df01fe35,0x333df5c41df77c23,0x23df990e3559f0df,0xe5051df59f533dfe,0xf7f23df355733df3,0xdf50e3833df37796,0x8af1e35621df5633,0xb2b50afe7b06fe0b,0x8e0df6b743df6b52,0x6b2ecbaa1c2b52b5,0x23df09f2f00813df,0x3df723df035f3b92,0xa9baa2e5bc1f0082,0xdfc33dfb33dfa9ba,0xa0f31dfa65faad33,0xa8001c1ca001c03b,0x6ba006b3b3ba099a,0x31dfa800343df6b,0xf6b0067f0453df00,0xf0b041f06b00643d,0x6e041f08000b743d,0x5e33df5e504fe3aa,0x3e5a2f5043df589f,0x53df5301df5f43df,0xdfc43df4e358bf51,0x9ac29b9256fbc053,0xb0d4f22323df093b,0xf5b94f5b5b423df5,0xb50f05ba23df923d,0xb229b3eac99030e5,0x2213f22f33df29,0xf553df0ee8f0029b,0xdfe8fe8f58fe8fe8,0x8f601dfe8fe8f453,0x993b3b00ac3b00e,0x3df3039f0e0943df,0xfd43df0c7f0300a4,0xdf30fd0e2f00e43d,0x220fd03003053]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 446 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w15,w3,w4,w1,w0,w5,w2],[w39,w3,w4,w1,w0,w5,w2],[0xff00ff00,w3,w4,w1,w0,w5,w2],[w72,w3,w4,w1,w0,w5,w2],[w13,w3,w4,w1,w0,w5,w2],[w13,w3,w4,w1,w0,w2],[w56,w3,w4,w1,w0,w5,w2],[w120,w3,w4,w1,w0,w5,w2],[w27,w3,w4,w1,w0,w5,w2],[w108,w3,w4,w1,w0,w5,w2],[w71,w3,w4,w1,w0,w5,w2],[w87,w3,w4,w1,w0,w5,w2],[w14,w3,w4,w1,w0,w5,w2],[0xc0c0c0c0c0c0c0c,w3,w4,w1,w0,w5,w2],[w80,w3,w4,w1,w0,w5,w2],[0xf0f00000f0f0000,w3,w4,w1,w0,w5,w2],[w66,w3,w4,w1,w0,w5,w2],[w28,w3,w4,w1,w0,w5,w2],[w40,w3,w4,w1,w0,w5,w2],[0x5500550055005500,w3,w4,w1,w0,w5,w2],[w161,w3,w4,w1,w0,w5,w2],[w10,w3,w4,w1,w0,w5,w2],[w3,w20,w4,w1,w0,w5,w2],[w3,w109,w4,w1,w0,w5,w2],[w3,w7,w4,w1,w0,w5,w2],[w3,w7,w4,w1,w0,w2],[w3,w6,w4,w1,w0,w5,w2],[w3,w4,w99,w1,w0,w5,w2],[w3,w4,w135,w1,w0,w5,w2],[w3,w4,w22,w1,w0,w5,w2],[w3,w4,w1,w110,w0,w5,w2],[w3,w4,w1,w134,w0,w5,w2],[w3,w4,w1,w121,w0,w5,w2],[w3,w4,w1,w0,w31,w5,w2],[w3,w4,w1,w0,w47,w5,w2],[w3,w4,w1,w0,w46,w5,w2],[w3,w4,w1,w0,w5,w16,w2],[w3,w4,w1,w0,w5,w48,w2],[w3,w4,w1,w0,w5,w12,w2],[w3,w4,w1,w0,w5,w2,w9],[w3,w4,w1,w0,w5,w2,w92],[w3,w4,w1,w0,w5,w2,w30],[w3,w4,w1,w0,w5,w2,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 446) (nx := stop_x_8) (decHints stop_P 2699 [0x991d1bf21df90f99,0x7b04f31f1b9c9d9c,0xb0b591dfb3f7b1b,0x330b0bbd1bb8fc3f,0x92e36d1b1c1df95f,0x30b961f9cd9d3f2e,0xf5d1bc0f1b93981f,0xf0b2e9c9dce9c20,0xf3f380f71f30b2db,0x1b0b30bdd38d1b1b,0xf191fc1b1b310f1b,0x13131f191cc1031d,0xf81dfe0f1371df13,0xf1dfba1df59f80b1,0x18a1df0bc1f8ec83,0x1e9b327d22c1df23,0x1f1b1b1e21e1c5e1,0xd2844f72f1e81e1a,0xf5e2b111b134f14,0x2b2b227b24f1e7be,0xb50f91fd0f1b0d1b,0xe0b131df0e0b21b1,0xb3c1df8e7b8e0b90,0xe0b9e1df0b0b30e7,0x1b1b6b52b2b6e6b1,0xf00fe7b04fe0b74f,0x31df0e32b1b1b554,0x1df0e37b8e390e32,0x30b0e3ca1df0e349,0xf77f8f1e3be1df2e,0x8f0e355f8fb2f5a6,0x5e500fe3b6f1b1bf,0x5355d6f0e51b5c6f,0x39296f3e3a2f1b1b,0x7b0e384f3e3d2f0e,0x7f3e3c2f0e30b0e3,0x3b662e23e36d0e31,0x2b4f23393a0f333b,0x2e2b6e3f1f7e32fd,0x772723313f39cf33,0x62b62b330b329f33,0x9f3989f0e386f0e3,0x307f3d9f9cf1f339,0xe93ad37cf3e6f30b,0x90b927f956f9e9f2,0xa4f0b9e9c60f9f9f,0x30f4d02f8cf0b49f,0x1df19101f0b23f0b,0xe3184f191e1f133,0xda1df60b1331cbf1,0x1df733f11e7b6ed6,0x3b6e18c1df77d1bd,0x1e81e147f3b12f5e,0xf3b1f313f3343f3,0xb23837f0e8d1f138,0xf5522f0e517130e7,0xf0b0b223236865f4,0xe7b8e0b90e0b431d,0xe7b0cf0e7b8d1df7,0xe26e6b1e0b4c1df0,0xb01fe0b2e3f270f1,0x9223231e0b300fe7,0x17f292f0f2631df2,0x7b233f2abf0af1e3,0x1df60b2b81df27b2,0x1df66f20b6e2f6fa,0x3b2e253f3320e3be,0x3b75f3b3b9b0df2e,0x62b20c32c4f3b7af,0x305f389f3382f336,0xb63e0c20c6e2b3fc,0xb9996f3366f23362,0xe0b00f3e0be4f0e0,0xbc2f0e0b33e0b7b0,0x3e0bbd0e0b57f0e0,0xf867fa2afa3666ea,0xb15f02fe0b0e832,0xe0b2efb8a836630e,0xb83f7b7b19163631,0x36e7b30e7b00f0e7,0x7b25f0e7bed7b7b2,0xf5e3b6e17b7bec0e,0x1f51e81e1a7f3b73,0xb112d142f149f211,0x31df0e3252504fe7,0xb6f1df7b9e390e37,0x3581df481df337b7,0xe3dd1df3e38d1df3,0xe7f36ea1e3ea1df0,0xfe392fab7fa0e3,0x72ba2b3f4f1e31ea,0x77f33656530b1e37,0xa85fa931dfa960e3,0x6bbf4af1e0b57f69,0x5fa381dfa1e7b25f,0xf65c1df63a9e1df5,0x8af0b0ba0e0b36e2,0x9f3ba5f3b3b666ea,0xc9fc7f2e0baa3cf3,0x10f0bbcf0b01f60b,0xefb3afa6f2f60b0b,0xb91fd0ffb87f5af1,0xf0b0b55f60b0b2ef,0x9c7e9b6a2f6f7f54,0x30e7b6c1df8e7b1e,0xdf0e7bed1df7b7b4,0xe7bde9c07fe9b0a1,0x1df2e9b0c30c304f,0xb9c2e0b7c2e9b7f,0xf5e7b0b0b141df2e,0xdf31e7bfe1df7c1d,0xe1dffd1df1e0bd91,0xbe91dff91df1e0be,0xb08fe0b03fe9b1e0,0xe7b46f7b7b37f3e7,0xb72b73af5e7b97f3,0xf1e38e7b4e38e9b2,0xb1e3c91df0e30e1d,0xe7b37e7bbe304fe9,0xc2e9b9bf2e9b1e39,0x4041df43437b7b47,0x7b30e7b9c1dfae7b,0xe7b06fe9bf81df7b,0xd7fcf730f772cf71,0xc75e7b24fde7b78,0x917b0e958f4e90c7,0x99130e9e4f9910b9,0x1d0e9201df0e9d2f,0x1df00fe91bf05fe9,0x141314141411e930,0x1df0b30b401df34,0x53f3601df38af0b5,0x9b130e9b58f0e9b1,0xe9b83f9b9b40b2e,0x8f0e9be1f9b9b23,0xbe01dfce9bcc0e9b,0xfaf1e84e9b68f6e9,0xd1c01df156f28caf,0xdfa8a2e2b8e9b11c,0xe0b7c0ba2a6f2d01,0xb30e7bac1df8e7b8,0x31df0e0b1e1df0e0,0xe0b7e7c6e7b1e0b8,0x32b52b502fe7b02f,0xe398f20e9b8e37c3,0xdf3e30b0e30b1df0,0x7c1e3531df0e32e1,0x3e500fe33e7c338e,0x552bf0e52720e39b,0xf7c75f2e33b53b53,0xe9201df001df7c62,0x8fbafc21df411df1,0xfd21df511df1e9b0,0x1b1df321df0b011d,0x1df0b611df85fd7f,0x3fbc1df521df311,0xf04fe7c3711dff0f,0xf99b9811df0e7c62,0xdfa11df967f9911d,0x1df5bf960ffd9b11,0x7f9bd5f920f5d9c1,0x6bf9b47f9b78f9ba,0xf621df18f9ba1f9b,0x74f8bf221df92fe3,0x4fb6f821df7bf39f,0x6e158f191aaf191c,0x1df2e31df1e21e1c,0xdf40b13317b7b181,0x1df2310b400f16b1,0x1df4c5f13284f2fc,0x7b34ef0df431f13e,0xe9c32f9c9c88310e,0x16e9cd31dfc31df0,0xe2b4142e20b0e80b,0xb23233cf2bf31df2,0xb3e0b90be71df0e0,0xf9341df932b2b6e6,0xd1df8e7b3e0b911d,0xb4e1df0e0b30e7b0,0x7b05fe0bdf0df0e0,0x1df0e32b32b302fe,0x3e37c393af1df3f7,0xf3355928f9faf779,0xf9251df93393451d,0xf0df0e37b3e3a11d,0x1e0b0e37b1df0e39,0xcf0df0e35e1df0e3,0xf0e3f1fbe3c31df3,0x51df332e51e3741d,0x72f7a41df3343f35,0xf5330b3651df3377,0xb51df335c7f5351d,0xf1df941df382f0e3,0xf9c41df2e930bf99,0x51df90b9f41df9ca,0xaf39cf1f3b11df97,0xb3051df38f0df3d,0xdf9cbf0df3851df3,0x1e9c841df6e9cd31,0x41df0b11f151df0b,0x51df0b2cf44f93fb,0x1df361df99c9f0ba,0x99201df101df9908,0x9561df9301df0e9c,0xf30b9761df9c01df,0x9271dfa8f939a61d,0xbf9c9d9cc11df5bf,0x8e0df7b661dfc5f3,0xb0b7f0df6f0df7b,0x57f1af8b1df861df,0x1d1dfb61df330b0b,0x1df7e9c2e317f94f,0xc9c9d6e9c841df74,0xdf30b42f961df0b9,0xfebf461df3b1fc61,0xb30bd61df3fcf34,0x171df3bcf0b071df,0x1a1df0b0b2e105f3,0xe7b1152f7b7b190b,0xfe0b2d5f24bf2e23,0x30e7b2d1df4e7b0b,0xf0df0e0be5f0b0b1,0xdf7b7bd1f7e7b0b4,0x332e125259e7b181,0x1e1c2e131932a1df,0xfe3278f2981df1e2,0x1df9b1df1e351f09,0x1df3e3ccf0b1e34f,0x7b1e513f0df0e37e,0x55a81df0e51712e3,0xf192e11e3fb8fb83,0xe1c2e108f1914a1d,0x5f26bf2091df1e21,0xf1e81e13141f131c,0xf18cf28b41dfa41d,0x76fe0f11f3f1461d,0xb825f8bb1df80b1,0x7b3233f24d1df231,0xe246f0e7b181df1e,0xe7be0f138f7b7b1,0x2b291df21f2b2b22,0x2bc6f2bd8f87f5af,0x32e9b241df0dfe9b,0x7e9f77c41df71e7b,0x5fe7b77d3f7561df,0x6f0e7bf6f7b7b230,0x27277e7b14f0e7b1,0xb97b2b1df4e7b1e3,0xf6b5a1df6b1e33e0,0x1e304fe7b0bfe318,0xe30b336f0e38e1df,0x4e7b1e0b1e31e0b2,0xb97bbf1df7b4b1df,0xf6b52b2b53e0b7c0,0xbfe0b221df6b6a1d,0xf1df7d1df08fe7b0,0x63f0b0bb9f31e7b1,0x2b51e0b7a1df3e0b,0x3e7ce01df6e7c2b5,0xccf1df7c2e3b1e0b,0x1df6b2e0baa1c0e7,0x1df28f99e4f69954,0x1f9761df927f69f4,0x681dfa9baa9baa96,0x3f67ba881df781df,0x1efbecfde0df7ba8,0xb60b1e699aa1ca1c,0x6b36a9f606f63660,0x69f6bae1df63b1df,0x9b6b2f65b1df85f6,0xf7b7b15f1e7b10fe,0x7151df732e7b641d,0xb7b0f7961df7a4f7,0x2f5e7b5f1df05fe7,0xe7b6cf7b7b437bf,0x7b7b64f0e7bab1df,0xd01df77bc1e36767,0xc1df3355bc5b1df5,0xf1e37c393df1df3e,0xbccb1dfbc0e3eb1d,0x37b332e508fe37bf,0x37750f7d8f3e345f,0xeaf53e30b36d1df3,0x1df33dcf1e35f7f5,0x1e3ce7c1e321e3fb,0x9b320e7cef1df7c2,0xf33451df33662b2,0xf233f51dfe51df3a,0x2b381f3a61df33d2,0xb2c81df29b229b3e,0xe0c29b27b2e1f27,0xf20b0ce7f0c0cdbf,0x662b62bacf60b206,0x9b0df232eb1df399,0xce1df2dc1dfcc1df,0xfe9bf0f279f970df,0xcf33551df31e7b10,0xb161df7b061df439,0x1f3c61df9c7b32e7,0x51f0afe7b35e7b37,0xe7b3d1df7b23237b,0x401df3327b7b5cf0,0xf2922bf22dbf26ea,0xf2c8f2311df29206,0x651df3e4baa2621d,0x261df4b4b29f4b4b,0xd3d61df33c2f234b,0xf297fa65f1df623d,0xb2f5f2222f22a81d,0x230b3a2a27b2ed27,0x230b0b665652e30b,0x5d1df52d6f32f1df,0x7ce2f24cf5de1df2,0x7c7c68f2e7c1bf2e,0x7cef1df2e7ccf1df,0x31df62f7c7c62f6e,0xf92af9341df99b9e,0xf9fb4f9751df251d,0x9c0f1b9271dfa8f9,0x1d1b99471df571df,0x81df9b73f9b4bf99,0xb9b091df9b12f9b9,0xb9b691df791df9b1,0x8f5a1df9b9bcc1b9,0x1b1b6a1dfb7f70fc,0xe1df1b0b9a1dfa5f,0x1df65f5e0df0b1ba,0xb30c1df7af1b1bcb,0xb0df6af31bce1df1,0xf71e7b0efe9b0e9b,0x441b7ebf702f7793,0xf7e7b31e7b4671df,0xc0c1b1b705fe7b38,0x7b76f7b35f2e7b30,0xb666ea501df0b0ba,0x1df69a8bf1b1b3b3,0xaf31dfa21dfa96ae,0xba51df351df2e0ba,0x1b0b071df0b23f60,0xb0b771df871df0b,0xdf21f4efb0e0bbd6,0x891dfaa0d1bfb291,0xec67ba991dfa91df,0xb0e67b19f9af7ba,0x655f60b0b7a1df0b,0x63661b6eaf55f63f,0x20e0bd4f636de1df,0x1b5e3b2e2601df33,0x2ce1df292821df1b,0x33662b20c3288f29,0x171df386f33b51df,0xdf971dfa71df31b3,0xf336d233b71dfc71,0xc1b1b6e2b9caf0d,0xb27d27b0cb91df0c,0x62b77f662f1df667,0x60b2de1df20b662b,0x66f233fb1df33a3f,0xe366fdcf2]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 43 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w3,w4,w1,w0,w5,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 43) (nx := stop_x_9) (decHints stop_P 62 [0x3f7c4d7c9d9c9c7c,0x44f7cb3f7c24f7cf,0xfd3f7cc1f7c04f7c,0xcfc9c61f9ccd9cc3,0xf9c1dec9c95fb0f9,0x2da1f71f9cad9c81,0xfc0f5dcc34fdd20f,0x31fe0f91f90f6d50,0x72f8d7d76fd0f10f,0x80fbd0d]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3473173063425499306
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [13]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 40) (p2 := 44) (p3 := 46) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128051__k13

theorem PEqualNP.Outside.V_meta_128051__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473173063425499306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3473173063425499306 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128051__k13.upper, PEqualNP.Outside.V_meta_128051__k13.lower⟩

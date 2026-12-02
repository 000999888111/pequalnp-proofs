import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128089__k13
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
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0x3300330033003300
def w7 : Nat := 0xa0a0a0a0a0a0a0a0
def w8 : Nat := 0x5500550055005500
def w9 : Nat := 0xcc00cc00cc00cc00
def w10 : Nat := 0xffffffffffff0000
def w11 : Nat := 0xfffff0f0fffff0f0
def w12 : Nat := 0xfffffffff0f0f0f0
def w13 : Nat := 0xf0f0f0f00000000
def w14 : Nat := 0xf0f00000f0f0000
def w15 : Nat := 0x8888888888888888
def w16 : Nat := 0x4444444444444444
def w17 : Nat := 0x7700770077007700
def w18 : Nat := 0xffff000000000000
def w19 : Nat := 0xf0f00000f0f0
def w20 : Nat := 0xf0f0f0f0
def w21 : Nat := 0xaaaa0000aaaa0000
def w22 : Nat := 0xf0f00000f0f00000
def w23 : Nat := 0xf0f0f0f000000000
def w24 : Nat := 0xaaaaaaaa00000000
def w25 : Nat := 0xf000f000f000f000
def w26 : Nat := 0xf0f0f0f0f0f0000
def w27 : Nat := 0x5050f0f05050f0f0
def w28 : Nat := 0x50505050f0f0f0f0
def w29 : Nat := 0xffff00000000
def w30 : Nat := 0xffff0000
def w31 : Nat := 0xaa00aa00aa00aa00
def w32 : Nat := 0xa0a0a0a0a0a0a0a
def w33 : Nat := 0xffff0f0fffff0000
def w34 : Nat := 0xffffffff0f0f0000
def w35 : Nat := 0xf0f0f0f0f0f0
def w36 : Nat := 0x5050505050505050
def w37 : Nat := 0xb0b0b0b0b0b0b0b0
def w38 : Nat := 0xffff00000f0f0000
def w39 : Nat := 0xffff0f0f00000000
def w40 : Nat := 0x8c8c8c8c8c8c8c8c
def w41 : Nat := 0xf0f00000ffff0000
def w42 : Nat := 0xf0f0ffff00000000
def w43 : Nat := 0xc4c4c4c4c4c4c4c4
def w44 : Nat := 0xffff0f0f0f0f0000
def w45 : Nat := 0xaaaa0000aaaa
def w46 : Nat := 0xa0f0a0f0a0f0a0f0
def w47 : Nat := 0xaaaaaaaa
def w48 : Nat := 0xf500f500f500f500
def w49 : Nat := 0xafaf00000f0f0000
def w50 : Nat := 0xafaf0f0f00000000
def w51 : Nat := 0xfafafafafafafafa
def w52 : Nat := 0xaaaa0a0aaaaa0a0a
def w53 : Nat := 0xffff0000fffff0f0
def w54 : Nat := 0xffffffff0000f0f0
def w55 : Nat := 0xaaaaaaaa0a0a0a0a
def w56 : Nat := 0xf0f0fffff0f0f0f0
def w57 : Nat := 0xf0f0f0f0fffff0f0
def w58 : Nat := 0xf0f0f0ff0f0f0f0
def w59 : Nat := 0xf0ff0f00f0ff0f0
def w60 : Nat := 0xafafafaf00000000
def w61 : Nat := 0xafaf0000afaf0000
def w62 : Nat := 0xf000f000f000f00
def w63 : Nat := 0xa0a0a0a0aaaaaaaa
def w64 : Nat := 0xa0a0aaaaa0a0aaaa
def w65 : Nat := 0xffff5050fffff0f0
def w66 : Nat := 0xffffffff5050f0f0
def w67 : Nat := 0xc0c0c0c0c0c0c0c0
def w68 : Nat := 0x5f5f5f5f00000000
def w69 : Nat := 0x5f5f00005f5f0000
def w70 : Nat := 0xc0c0c0c0c0c0c0c
def w71 : Nat := 0xfffff0f0f0f0f0f0
def w72 : Nat := 0x55550000ffff0000
def w73 : Nat := 0x5555ffff00000000
def w74 : Nat := 0xf0fffff0f0f0000
def w75 : Nat := 0xf0f0f0fffff0000
def w76 : Nat := 0xf0f0f0f0f0f00000
def w77 : Nat := 0xaaaaaaaaaaaa
def w78 : Nat := 0xaaaa000000000000
def w79 : Nat := 0xa0a0a0a000000000
def w80 : Nat := 0xa0a00000a0a00000
def w81 : Nat := 0xfafafafaf0f0f0f0
def w82 : Nat := 0xfafaf0f0fafaf0f0
def w83 : Nat := 0xf0f00000f0f0f0f0
def w84 : Nat := 0xf0f0f0f00000f0f0
def w85 : Nat := 0xaaaaaaaaa0a0a0a0
def w86 : Nat := 0xaaaaa0a0aaaaa0a0
def w87 : Nat := 0xfffff0f0f0f0
def w88 : Nat := 0xf0f0fffff0f0
def w89 : Nat := 0x5f5f5f5f5f5f0000
def w90 : Nat := 0xaaaaaaaaaaaa0000
def w91 : Nat := 0xaaaa0a0a0a0a0a0a
def w92 : Nat := 0x5050f0f0f0f0f0f0
def w93 : Nat := 0x5a5a5a5a5a5a5a5a
def w94 : Nat := 0xcececececececece
def w95 : Nat := 0xa0aaaaa0a0aaaaa
def w96 : Nat := 0xf0f05050f0f05050
def w97 : Nat := 0xa0a0a0aaaaaaaaa
def w98 : Nat := 0xf0f0f0f050505050
def w99 : Nat := 0xafafafafaaaaaaaa
def w100 : Nat := 0xafafaaaaafafaaaa
def w101 : Nat := 0x505050505050f0f0
def w102 : Nat := 0xf4f4f4f4f4f4f4f4
def w103 : Nat := 0xf5f5f5f500000000
def w104 : Nat := 0xf5f50000f5f50000
def w105 : Nat := 0xff000000ff000000
def w106 : Nat := 0xaaaa0000aaaaaaaa
def w107 : Nat := 0xaaaaaaaa0000aaaa
def w108 : Nat := 0xa0a00000ffff0000
def w109 : Nat := 0xa0a0ffff00000000
def w110 : Nat := 0x5f5f5f5ff0f0f0f0
def w111 : Nat := 0x5f5ff0f05f5ff0f0
def w112 : Nat := 0x5555555500000000
def w113 : Nat := 0x5555000055550000
def w114 : Nat := 0xa0a0a0a0f0f0f0f0
def w115 : Nat := 0xa0a0f0f0a0a0f0f0
def w116 : Nat := 0xff0aff0aff0aff0a
def w117 : Nat := 0xcccc0000cccc
def w118 : Nat := 0xff00ff0000000000
def w119 : Nat := 0xf0f0f0f030303030
def w120 : Nat := 0xf0f03030f0f03030
def w121 : Nat := 0xffffffffa0a0a0a0
def w122 : Nat := 0xffffa0a0ffffa0a0
def w123 : Nat := 0xafaf0f0faaaa0000
def w124 : Nat := 0xafafaaaa0f0f0000
def w125 : Nat := 0xafaf0f0f0f0f0000
def w126 : Nat := 0xcccc0000cccc0000
def w127 : Nat := 0xcccccccc
def w128 : Nat := 0xffffffffaaaaaaaa
def w129 : Nat := 0xffffaaaaffffaaaa
def w130 : Nat := 0xf0f0f0f0fafafafa
def w131 : Nat := 0xf0f0fafaf0f0fafa
def w132 : Nat := 0xaaffaaff00000000
def w133 : Nat := 0xaaff0000aaff0000
def w134 : Nat := 0xffffffff0a0a0a0a
def w135 : Nat := 0xffff0a0affff0a0a
def w136 : Nat := 0xa0a0a0a0
def w137 : Nat := 0xa0a00000a0a0
def w138 : Nat := 0xbbbbbbbb00000000
def w139 : Nat := 0xbbbb0000bbbb0000
def w140 : Nat := 0xa0a0a0a0a0a0aaaa
def w141 : Nat := 0x5555ffff5050f0f0
def w142 : Nat := 0x55555050fffff0f0
def w143 : Nat := 0xff000000ff00
def w144 : Nat := 0xa0a0a0a00000000
def w145 : Nat := 0xf0f0000ffff0000
def w146 : Nat := 0xa0a00000a0a0000
def w147 : Nat := 0xf0fffff00000000
def w148 : Nat := 0xfff0fff00000000
def w149 : Nat := 0xfff00000fff0000
def w150 : Nat := 0xaaaa0000ffff0000
def w151 : Nat := 0xaaaaffff00000000
def w152 : Nat := 0xa0a00000a0a
def w153 : Nat := 0xf000f000f000ff00
def w154 : Nat := 0xafafafafafaf0000
def w155 : Nat := 0xffff5f5fffff0000
def w156 : Nat := 0xffff00005f5f0000
def w157 : Nat := 0xffffffff5f5f0000
def w158 : Nat := 0xffff5f5f00000000
def w159 : Nat := 0xcccccccc00000000
def w160 : Nat := 0xf0f0000000000000
def w161 : Nat := 0xffffffff50505050
def w162 : Nat := 0xffff5050ffff5050
def w163 : Nat := 0xa0a0aaaaa0a0a0a0
def w164 : Nat := 0xa0a0a0a0aaaaa0a0
def w165 : Nat := 0xa0a0a0a0a0a00000
def w166 : Nat := 0xfff0fff0fff0000
def w167 : Nat := 0xaaaaa0a0a0a0a0a0
def w168 : Nat := 0xa0aaaaaaaaaaaaa
def w169 : Nat := 0xf0f0505050505050
def w170 : Nat := 0xf5f50000ffff0000
def w171 : Nat := 0xaaaa0000fafaf0f0
def w172 : Nat := 0x55005500f5f0f5f0
def w173 : Nat := 0x44444444f4f4f4f4
def w174 : Nat := 0x55555555f0f0f0f0
def w175 : Nat := 0xf5f5ffff00000000
def w176 : Nat := 0xaaaafafa0000f0f0
def w177 : Nat := 0x5500f5f05500f5f0
def w178 : Nat := 0x4444f4f44444f4f4
def w179 : Nat := 0x5555f0f05555f0f0
def w180 : Nat := 0x3b0a3b0a3b0a3b0a
def w181 : Nat := 0xa0a0f0f00000f0f0
def w182 : Nat := 0xa0a00000f0f0f0f0
def w183 : Nat := 0x50005000f0f0f0f0
def w184 : Nat := 0x5000f0f05000f0f0
def w185 : Nat := 0xffff0a0affff0000
def w186 : Nat := 0xffffffff0a0a0000
def w187 : Nat := 0x40404040f0f0f0f0
def w188 : Nat := 0x4040f0f04040f0f0
def w189 : Nat := 0x5050fffff0f0f0f0
def w190 : Nat := 0x5050f0f0fffff0f0
def w191 : Nat := 0xafafafaf0f0f0000
def w192 : Nat := 0xafaf0f0fafaf0000
def w193 : Nat := 0x5555fffff0f0f0f0
def w194 : Nat := 0x5555f0f0fffff0f0
def w195 : Nat := 0xf0fff0ff00000000
def w196 : Nat := 0xf0ff0000f0ff0000
def w197 : Nat := 0x30303030f0f0f0f0
def w198 : Nat := 0x3030f0f03030f0f0
def w199 : Nat := 0xf3f3f3f300000000
def w200 : Nat := 0xf3f30000f3f30000
def w201 : Nat := 0x3f3f3f3f00000000
def w202 : Nat := 0x3f3f00003f3f0000
def w203 : Nat := 0xffff000055550000
def w204 : Nat := 0xffffaaaaffff0000
def w205 : Nat := 0xffff555500000000
def w206 : Nat := 0xffffffffaaaa0000
def w207 : Nat := 0xfafafafa00000000
def w208 : Nat := 0xfafa0000fafa0000
def w209 : Nat := 0xf0f0303030303030
def w210 : Nat := 0xffff0000ffffa0a0
def w211 : Nat := 0xffffffff0000a0a0
def w212 : Nat := 0x4f4f4f4f00000000
def w213 : Nat := 0x4f4f00004f4f0000
def w214 : Nat := 0xf0f000000f0f0000
def w215 : Nat := 0x5f5f0f0fffff0000
def w216 : Nat := 0xf0f00f0f00000000
def w217 : Nat := 0x5f5fffff0f0f0000
def w218 : Nat := 0xbbaa3b0a3b0a3b0a
def w219 : Nat := 0xffffff00ffffff00
def w220 : Nat := 0xffffaaaaaaaaaaaa
def w221 : Nat := 0xf000f0f0f0f0f0
def w222 : Nat := 0xf0f0f000f0f0f0
def w223 : Nat := 0xc0c0c0c0cccccccc
def w224 : Nat := 0xc0c0ccccc0c0cccc
def w225 : Nat := 0xf0f0f0f0fcfcfcfc
def w226 : Nat := 0xfcfcfcfcf0f0f0f0
def w227 : Nat := 0xf0f0fcfcf0f0fcfc
def w228 : Nat := 0xfcfcf0f0fcfcf0f0
def w229 : Nat := 0xf0f0f0f0a0a0a0a0
def w230 : Nat := 0xf0f0a0a0f0f0a0a0
def w231 : Nat := 0xf5f0f5f0f5f0f5f0
def w232 : Nat := 0xafafafafafafaaaa
def w233 : Nat := 0xfafafafafafaf0f0
def w234 : Nat := 0xff000f000f000f00
def w235 : Nat := 0xaaaafafafafafafa
def w236 : Nat := 0xffff550055005500
def w237 : Nat := 0xffff505050505050
def w238 : Nat := 0xffff444444444444
def w239 : Nat := 0xffff0f0ff0f00000
def w240 : Nat := 0xf0f0f0faaaaaaaa
def w241 : Nat := 0xfffff0f00f0f0000
def w242 : Nat := 0xf0faaaa0f0faaaa
def w243 : Nat := 0x5f0f5f0f00000000
def w244 : Nat := 0x5f0f00005f0f0000
def w245 : Nat := 0xb0b0b0b000000000
def w246 : Nat := 0xb0b00000b0b00000
def w247 : Nat := 0x8c8c8c8c8c8c8888
def w248 : Nat := 0x5500f500f500f500
def w249 : Nat := 0x4444c4c4c4c4c4c4
def w250 : Nat := 0xffff0f0ffffff0f0
def w251 : Nat := 0xffffffff0f0ff0f0

def s0_T : Nat := 8246779703540740722
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 2237197251817250572
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,8,9,10,11,12],[0,1,4,5,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 2 - 1) 6 2 (Nat.pow 2 2) (mkRep 2 6) (Nat.pow 2 12 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,6,11,7,4,9,8,1,10,5,2,13,14,12]]
def s2_d_2 : List (List Nat) := [[w15,0xeeeeeeeeeeeeeeee,w0],[0x8a8a8a8a8a8a8a8a,w3,w0],[w40,w2,w0],[w7,w3,w51],[0xa2a2a2a2a2a2a2a2,w3,w0],[w2,w37,w3],[w2,w67,0xfcfcfcfcfcfcfcfc],[w2,w43,w0],[w2,w3,0xd0d0d0d0d0d0d0d0],[w2,w3,0xf2f2f2f2f2f2f2f2],[w2,w3,w102],[w2,w94,w0],[w2,0xdcdcdcdcdcdcdcdc,w0],[0xaeaeaeaeaeaeaeae,w3,w0],[0xbabababababababa,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w32,w2,w3,w0],[w70,w2,w3,w0],[0x2222222222222222,w2,w3,w0],[0x3030303030303030,w2,w3,w0],[w16,w2,w3,w0],[w36,w2,w3,w0],[w15,w2,w3,w0],[w7,w2,w3,w0],[w2,w67,w3,w0],[w2,w3,0xeeeeeeeeeeeeeeee,w0],[w2,w3,w0,w51],[w2,w3,w0,0xfcfcfcfcfcfcfcfc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0xb3ba982b7651b43,0x210210]) s2_cfg (s2_l_2) s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0x1837a09450b62]) s2_cfg (s2_l_3) s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 6301194977249744754
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s3_s_0
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,4,5,6,8,9,10,12,14],[0,2,3,7,11,13,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0x8fe0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 1 = s3_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 13310591802206107832
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7],[0,1,2,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 4303255106414459832
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,7,8,9,11,12,13],[0,1,2,6,10,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x8fe0]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 9222386859403673596
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s6_s_0
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,14],[0,1,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 (Nat.pow 2 3 - 1) 13 3 (Nat.pow 2 3) (mkRep 3 13) (Nat.pow 2 39 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0xcfe0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 3980969917317857036
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,26,27),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,8,9,10,11,12,13,16,17,18,19,20,21,24,25,26,28,29],[0,1,4,5,6,7,14,15,22,23,27,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_6 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x20fe0]) s7_cfg (LevelN_nil true s7_T 5) rfl rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 1 = s7_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 16493559407081481444
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,5,6,7],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 3073753647438899880
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5,7,9,11,13],[0,1,2,4,6,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0xcfe0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 15625477333024561368
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 1 = s10_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 15587196152067446864
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s11_s_0
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,6,11,12,14,15],[0,1,2,3,5,7,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0x0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 2859697304899661708
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,5,[1,3,4],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14699973487531969536,3,[0,2,4],true) := mkSlice (w := 10) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (14757170082422194176,3,[0,2,3],true) := mkSlice (w := 18) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (18374686483949813760,3,[0,1,2],true) := mkSlice (w := 24) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,5,[1,3,4],false),(723401728380766730,5,[1,3,4],false),(14699973487531969536,3,[0,2,4],true),(14757170082422194176,3,[0,2,3],true),(18374686483949813760,3,[0,1,2],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
  · exact s12_s_4
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(1,[]),(1,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,1)]),(1,[(2,2,1)]),(1,[(2,1,2)]),(1,[(2,2,0)]),(1,[(2,0,2)]),(1,[(2,1,0)]),(1,[(2,0,1)]),(1,[(0,1,2)]),(1,[(0,0,2)]),(1,[(0,0,1)]),(1,[(2,2,1),(1,0,3)]),(1,[(2,1,2),(1,0,3)]),(1,[(1,1,2),(0,1,2)]),(1,[(2,2,0),(1,1,3)]),(1,[(2,0,2),(1,1,3)]),(1,[(1,0,2),(0,0,2)]),(1,[(2,1,0),(1,2,3)]),(1,[(2,0,1),(1,2,3)]),(1,[(1,0,1),(0,0,1)]),(0,[(2,2,1),(2,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,2,0),(2,1,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,1,0),(2,2,3)]),(0,[(2,0,1),(2,2,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,7,8,9,10,11,13,15,16,17,18,19,21,23,24,25,26,29],[0,1,4,5,6,12,14,20,22,27,28,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 31 31 (Nat.pow 2 13 - 1) 19 13 (Nat.pow 2 13) (mkRep 13 19) (Nat.pow 2 247 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,31,10,8,12,7,11,9,32,35,38,39,36,41],[40,33,42,37,34,15,14,13,6,5,4,3,24,25,27,21],[26,29,18,28,30,23,22,20,19,17,16,43,45,46,44]]
def s12_d_5 : List (List Nat) := [[w2,0xcc000000cc000000,w3,w0,w1,w4],[w2,w9,w0,0xffccffccffccffcc,w4],[w2,0xcc00cccccc00cccc,w0,w1,w4],[w2,0xcc00ff00cc00ff00,w3,w0,w4],[w2,w126,w0,w1,0xffffccccffffcccc],[w2,0xcccc00cccccc00cc,w0,w1,w4],[w2,w3,0xccff0000ccff0000,w0,w1],[w2,w3,w0,w105,w219],[w2,w3,w0,0xff003300ff003300,w4],[w2,w3,w0,w1,0xff330000ff330000],[w2,w3,w0,w1,0xffff00ccffff00cc],[w2,w3,w0,w1,0xffff3300ffff3300],[w2,w3,w0,0xff00ffccff00ffcc,w4],[w2,w3,w0,0xff33ff00ff33ff00,w4],[w2,0xccccffccccccffcc,w0,w1,w4],[w2,0xccffccccccffcccc,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 76 [0x2c2c1e0111e1c022,0x1e4c00e13c3c00e1,0x6c10e05c5c10e011,0xc221e01e7c10e06c,0xc00e19c9c10e08c8,0xecc1e01ebc1e21ea,0x1eec1e11edc1e21,0x1e11efc1e]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 16 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w117,w2,w3,w0,w1,w4],[w143,w2,w3,w0,w1,w4],[0xcc00cc00cc00cc,w2,w3,w0,w1,w4],[0xff000000ff0000,w2,w3,w0,w1,w4],[w6,w2,w3,w0,w1,w4],[0x3333000033330000,w2,w3,w0,w1,w4],[w2,w9,w3,w0,w1,w4],[w2,w126,w3,w0,w1,w4],[w2,w3,w0,w105,w1,w4],[w2,w3,w0,w1,0xffccffccffccffcc,w4],[w2,w3,w0,w1,w4,0xffffccccffffcccc],[w2,w3,w0,w1,w4,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 16) (nx := s12_x_5) (decHints s12_P 205 [0xe20d0e20e40e01e4,0x510e01e21e4222b0,0xe503b0e01d0e01e,0xe11e6223e01e51e2,0xe65b0e24b2e20e60,0x12d0e11e71e21e11,0xe11e71e20e716b0e,0xb01e10e80e01e804,0x90e02e11e88b0e07,0xe13d0e10e90e01e,0xeab1102e11e9019b,0xa0e1003001eab113,0x1ebb003ebb0020e1,0xb10e00b0021e0113,0x21ecb110e02233ec,0x1e1a117edb221b3e,0xe17eeb5e21edb00,0xefb5e21eeb1e00b0,0x3e21b221efb5e07]) s12_cfg (s12_l_5) s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 12 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 12) (nx := s12_x_6) (decHints s12_P 16 [0x1b0b6b5b8b04fe0c,0x9ba7b2b5e0c3b34b]) s12_cfg (s12_l_6) s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 18046199070018566768
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,9,11,12,13,14,15],[0,1,2,3,7,8,10])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 8391460049216894068
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 10052187752503479168
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[7,8,9,11,15],[0,1,2,3,4,5,6,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[3,0,1,2]]
def s15_d_3 : List (List Nat) := [[w62,w2,w3,w0],[w15,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 4 [0x3210]) s15_cfg (s15_l_3) s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 17614972825707541620
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,4,5,6,10,12,13,14,15],[0,1,3,7,8,9,11])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 831911938245757824
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s17_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2,4],true) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],true),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
  · exact s17_s_4
  · exact s17_s_5
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(5,[]),(1,[]),(3,[]),(0,[]),(1,[(1,2,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(1,[(1,1,2)]),(1,[(2,1,3)]),(0,[(1,1,3)]),(1,[(2,1,2)]),(0,[(1,1,2)]),(0,[(2,1,3)]),(0,[(2,1,2)]),(2,[(2,3,2)]),(1,[(2,1,3),(1,2,4)]),(1,[(2,1,2),(1,3,4)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,8,9,11,15,16,17,19,23,24,25,27],[0,1,2,3,4,5,6,10,12,13,14,18,20,21,22,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 19 19 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,4,10,22,12,21,9,8,6,20,19,3,16,18],[17,14,15,13,11,7,5,23]]
def s17_d_5 : List (List Nat) := [[0xf0f0f000f0f0f00,w2,w3,w0,w1,w4],[w2,w3,0xf0f0f000f0f0f000,w0,w1,w4],[w2,w3,w0,w1,0xffff00f0ffff00f0],[w2,w3,w0,0xff00fff0ff00fff0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 7 [0x5b5b4b4b3b3b0]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 4 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w19,w2,w3,w0,w1,w4],[0xf000f000f000f0,w2,w3,w0,w1,w4],[w2,w3,w0,w1,0xfff0fff0fff0fff0,w4],[w2,w3,w0,w1,w4,w11],[w2,w3,w0,w1,w4,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 4) (nx := s17_x_5) (decHints s17_P 103 [0x2135311001e41e6b,0x61e7b01001144112,0x3660031711e3221e,0x223e83e8b8823223,0x9b9901103230e233,0x11210e011003e93e,0x10325ea5eabaa113,0x21e01e21b110b]) s17_cfg (s17_l_5) s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 5 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 5) (nx := s17_x_6) (decHints s17_P 18 [0xb729e2b9ebb3e2b,0x2cb001b502]) s17_cfg (s17_l_6) s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
theorem s17_n_7 : 1 = s17_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 10087923460962484464
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,27,31],[0,1,2,3,8,9,10,11,12,13,14,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 15 - 1) 17 15 (Nat.pow 2 15) (mkRep 15 17) (Nat.pow 2 255 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 17627357913664255136
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,7,10,12,13,14,15],[0,1,2,3,4,6,8,9,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w2,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 17627216488981099520
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,8,12),(3,2,10),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s20_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (280375465148160,3,[0,1,2],false) := mkSlice (w := 8) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(18446462603027742720,4,[0,1,2,3],false),(13889313184910721216,3,[0,3,4],false),(14757170082422194176,3,[0,2,3],false),(280375465148160,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(0,[]),(2,[]),(3,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[10,12,13,14,21,23,26,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,11,15,16,17,18,19,20,22,24,25,27])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 5 5 (Nat.pow 2 21 - 1) 11 21 (Nat.pow 2 21) (mkRep 21 11) (Nat.pow 2 231 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3,5,4,6,8,9,12,16,17,14,15,13,11],[10,7,18]]
def s20_d_3 : List (List Nat) := [[w17,w21,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w45,w2,w9,w0,w1],[w19,w2,w9,w0,w1],[w95,w2,w3,w0,w1],[w6,w8,w2,w0,w4],[w16,w21,w3,w0,w1],[w27,w2,w3,w0,w1],[w17,w2,w3,w0,w4],[w15,w21,w3,w0,w1],[w40,w2,w0,w1,w4],[w52,w2,w3,w0,w1],[w2,w37,w3,w1,w4],[w2,w9,w25,w0,w4],[w2,w3,w96,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 4 [0x440]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 13 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w45,w2,w3,w0,w1],[w19,w2,w3,w0,w1],[w6,w2,w0,w1,w4],[w16,w2,w3,w0,w1,w4],[w36,w2,w3,w0,w1,w4],[w8,w2,w3,w0,w1,w4],[w15,w2,w3,w0,w1,w4],[w7,w2,w3,w0,w1,w4],[w31,w2,w3,w0,w1,w4],[w21,w2,w3,w0,w1],[w2,w9,w3,w0,w1,w4],[w2,w9,w0,w1,w4],[w2,w3,w25,w0,w1,w4],[w2,w3,w22,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 13) (nx := s20_x_4) (decHints s20_P 74 [0xe256011b1540b100,0x8012b0e350702200,0x1094b07001013b2,0x21e089005b0e011,0x55006b00a600a224,0x10e0]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 14 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w2,w3,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 14) (nx := s20_x_5) (decHints s20_P 39 [0x5b003b83397224b,0xb203a2b1e304111b,0x6117b03000b1e56,0x2e]) s20_cfg (s20_l_5) s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 1 = s20_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def stop_T : Nat := 819527586886418672
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,4,12),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,7,[0,1,2,3,5],true) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446744069414584320,7,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,3,4,5],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,4,5],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,2,4,5],false) := mkSlice (w := 9) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (93823560602965,4,[1,2,3,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14355442858917939,6,[0,2,4,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14699973487531969536,6,[0,2,4,5],false) := mkSlice (w := 10) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361376567555522560,4,[0,1,3,5],true) := mkSlice (w := 20) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (17361641477096079360,4,[0,1,3,4],true) := mkSlice (w := 36) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (280375465148160,5,[0,1,2,5],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (9570295239278626,5,[2,4,5],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (38281180957114504,5,[2,4,5],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (9799982325021313024,5,[2,4,5],false) := mkSlice (w := 11) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18764712120593,3,[2,3,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (37529424241186,3,[2,3,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (286331153,3,[2,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (186916976765440,3,[1,2,5],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (13889101254044418048,3,[0,3,5],true) := mkSlice (w := 22) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (13889313181676863488,3,[0,3,4],true) := mkSlice (w := 38) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (14757170078986272768,3,[0,2,3],true) := mkSlice (w := 50) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (280375465082880,3,[0,1,2],true) := mkSlice (w := 40) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (4278190080,3,[0,1,2],true) := mkSlice (w := 24) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4,5],false),(14757395258967641292,8,[0,2,3,4,5],false),(18374966859414961920,8,[0,1,2,4,5],false),(18446462603027742720,7,[0,1,2,3,5],true),(4294967295,6,[0,1,2,3,4],false),(18446744069414584320,7,[0,1,2,3,4],true),(2459565876494606882,6,[2,3,4,5],false),(9838263505978427528,5,[2,4,5],false),(12249977906276641280,6,[1,2,4,5],false),(93823560602965,4,[1,2,3,5],false),(1431655765,4,[1,2,3,4],false),(14355442858917939,6,[0,2,4,5],false),(14699973487531969536,6,[0,2,4,5],false),(17361376567555522560,4,[0,1,3,5],true),(17361641477096079360,4,[0,1,3,4],true),(280375465148160,5,[0,1,2,5],false),(4278255360,5,[0,1,2,4],false),(18446462598732840960,4,[0,1,2,3],true),(9570295239278626,5,[2,4,5],false),(38281180957114504,5,[2,4,5],false),(9799982325021313024,5,[2,4,5],false),(18764712120593,3,[2,3,5],false),(37529424241186,3,[2,3,5],false),(286331153,3,[2,3,4],false),(572662306,3,[2,3,4],false),(186916976765440,3,[1,2,5],false),(2852170240,3,[1,2,4],false),(13889101254044418048,3,[0,3,5],true),(13889313181676863488,3,[0,3,4],true),(14757170078986272768,3,[0,2,3],true),(280375465082880,3,[0,1,2],true),(4278190080,3,[0,1,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(15,[]),(16,[]),(13,[]),(24,[]),(22,[]),(27,[]),(30,[]),(23,[]),(14,[]),(31,[]),(10,[]),(5,[]),(18,[]),(3,[]),(28,[]),(9,[]),(25,[]),(19,[(2,0,1)]),(19,[(2,0,2)]),(19,[(1,0,1)]),(19,[(1,0,2)]),(17,[]),(19,[(1,1,2)]),(21,[]),(6,[]),(26,[]),(29,[]),(15,[(2,3,2)]),(19,[(2,2,0)]),(19,[(2,1,0)]),(19,[(0,0,2)]),(19,[(0,0,1)]),(8,[]),(19,[(2,2,1)]),(19,[(2,1,2)]),(5,[(0,1,3)]),(3,[(0,1,3)]),(19,[(2,0,2),(1,1,3)]),(19,[(2,0,1),(1,2,3)]),(19,[(0,1,2)]),(5,[(2,2,4)]),(20,[]),(3,[(2,2,4)]),(6,[(2,0,3)]),(5,[(0,0,2)]),(5,[(2,2,0)]),(5,[(2,3,1)]),(3,[(2,3,1)]),(3,[(0,0,2)]),(19,[(0,1,2),(1,1,2)]),(5,[(0,2,4)]),(5,[(0,0,4)]),(3,[(0,0,4)]),(6,[(1,0,2)]),(3,[(2,2,0)]),(19,[(2,1,0),(1,2,3)]),(6,[(2,0,2)]),(19,[(2,2,0),(1,1,3)]),(6,[(1,0,3)]),(19,[(2,0,2),(2,1,3)]),(16,[(2,3,2)]),(3,[(0,2,4)]),(19,[(2,0,1),(2,2,3)]),(5,[(2,0,4)]),(5,[(2,1,0)]),(5,[(2,3,0)]),(5,[(0,0,1)]),(3,[(2,1,0)]),(4,[(2,4,2)]),(5,[(0,2,3)]),(3,[(0,0,1)]),(1,[(0,1,4)]),(1,[(0,1,3)]),(2,[]),(3,[(0,0,1),(2,3,5)]),(19,[(2,2,0),(2,1,3)]),(1,[(0,3,4)]),(3,[(0,2,3)]),(3,[(2,0,4)]),(1,[(2,4,1)]),(2,[(1,2,3)]),(3,[(2,3,0)]),(5,[(0,0,4),(2,2,5)]),(5,[(0,0,1),(2,3,5)]),(19,[(2,1,0),(2,2,3)]),(3,[(0,0,3)]),(1,[(2,1,4)]),(5,[(0,0,3)]),(1,[]),(2,[(1,3,4)]),(2,[(1,2,4)]),(3,[(2,3,0),(2,3,1)]),(3,[(0,0,4),(2,2,5)]),(1,[(1,1,4)]),(1,[(2,3,1)]),(1,[(1,1,3)]),(5,[(2,3,0),(2,3,1)]),(2,[(2,2,4)]),(6,[(2,0,2),(1,3,4)]),(2,[(2,2,3)]),(1,[(2,1,3)]),(6,[(2,0,3),(1,2,4)]),(1,[(1,3,4)]),(5,[(2,2,0),(2,1,5)]),(5,[(0,2,3),(0,1,3)]),(1,[(2,3,4)]),(1,[(2,4,1),(2,3,5)]),(1,[(2,3,1),(2,4,5)]),(1,[(2,4,3)]),(1,[(2,3,1),(1,4,5)]),(15,[(0,0,1)]),(1,[(0,3,4),(1,3,4)]),(0,[(1,3,4)]),(3,[(2,2,0),(2,1,5)]),(3,[(2,1,0),(2,2,5)]),(5,[(2,1,0),(2,2,5)]),(1,[(2,4,1),(1,3,5)]),(3,[(0,2,3),(0,1,3)]),(8,[(1,2,3)]),(19,[(2,2,1),(1,0,3)]),(1,[(2,1,4),(2,3,5)]),(1,[(2,1,3),(2,4,5)]),(19,[(2,2,1),(2,0,3)]),(19,[(2,1,2),(1,0,3)]),(19,[(2,1,2),(2,0,3)]),(19,[(0,0,2),(1,0,2)]),(6,[(1,2,3)]),(19,[(0,0,1),(1,0,1)]),(1,[(2,1,4),(1,3,5)]),(8,[(1,1,3)]),(1,[(2,1,3),(1,4,5)]),(8,[(2,1,3)]),(2,[(2,2,4),(1,3,5)]),(0,[(1,1,4)]),(8,[(2,1,2)]),(2,[(2,2,3),(1,4,5)]),(8,[(1,1,2)]),(3,[(0,0,4),(0,0,1)]),(5,[(0,1,3),(2,2,4)]),(3,[(0,0,4),(0,0,1),(2,3,6)]),(0,[(1,1,3)]),(3,[(0,0,4),(2,1,0)]),(2,[(1,3,4),(2,5,2)]),(12,[(2,1,3)]),(12,[(2,1,2)]),(3,[(0,1,3),(2,2,4)]),(5,[(0,0,4),(2,1,0)]),(5,[(0,0,1),(0,0,4)]),(5,[(0,0,1),(2,3,5),(0,0,4)]),(5,[(0,1,3),(2,0,4)]),(5,[(2,2,4),(2,0,5)]),(12,[(2,3,1),(2,2,4)]),(12,[(2,1,3),(2,2,4)]),(12,[(2,1,2),(2,3,4)]),(12,[(1,1,3)]),(12,[(1,1,2)]),(2,[(1,3,4),(0,2,5)]),(12,[(1,2,3)]),(12,[(0,1,2)]),(3,[(2,2,4),(2,0,5)]),(3,[(2,0,4),(2,2,5)]),(12,[(2,2,1),(2,3,4)]),(7,[(2,2,0),(2,1,3)]),(7,[(2,1,0),(2,2,3)]),(12,[(0,2,3)]),(12,[(2,3,1)]),(12,[(0,1,3)]),(12,[(2,2,1)]),(0,[(2,1,3)]),(0,[(2,4,1)]),(0,[(2,3,1)]),(3,[(0,1,3),(2,0,4)]),(12,[(2,1,3),(1,2,4)]),(12,[(2,1,2),(1,3,4)]),(12,[(2,3,2)]),(12,[(2,2,3)]),(12,[(0,2,3),(1,2,3)]),(12,[(2,3,1),(1,2,4)]),(5,[(0,2,4),(2,0,5)]),(12,[(2,2,1),(1,3,4)]),(0,[(0,0,3),(2,1,5)]),(12,[(0,1,3),(1,1,3)]),(12,[(0,1,2),(1,1,2)]),(8,[(0,1,3)]),(11,[(0,0,3),(1,2,3)]),(8,[(2,1,3),(1,2,4)]),(0,[(0,0,4),(1,1,4)]),(8,[(2,1,2),(1,3,4)]),(0,[(0,0,3),(1,1,3)]),(2,[(0,2,4)]),(2,[(0,2,3)]),(1,[(2,4,3),(2,1,5)]),(1,[(2,3,4),(2,1,5)]),(1,[(0,1,3),(0,4,5)]),(1,[(0,1,4),(1,1,4)]),(1,[(0,1,3),(1,1,3)]),(12,[(2,3,2),(2,1,4)]),(12,[(2,3,2),(1,1,4)]),(12,[(2,2,3),(2,1,4)]),(12,[(2,2,3),(1,1,4)]),(3,[(0,2,4),(2,0,5)]),(11,[(0,0,3),(1,1,3)]),(11,[(0,0,2),(1,1,2)]),(11,[(0,0,3),(2,1,4)]),(11,[(0,0,2),(2,1,4)]),(1,[(2,4,3),(1,1,5)]),(1,[(2,3,4),(1,1,5)]),(8,[(2,3,1)]),(8,[(2,2,1)]),(11,[(0,0,2),(1,2,3)]),(5,[(2,0,4),(2,2,5)]),(7,[(2,2,1),(2,0,3)]),(7,[(2,1,2),(2,0,3)]),(11,[(0,0,3),(2,3,1),(1,2,5)]),(1,[(0,0,4),(2,4,3),(1,1,6)]),(1,[(2,2,0),(2,4,3),(1,1,6)]),(1,[(0,0,3),(2,3,4),(1,1,6)]),(1,[(2,2,0),(2,3,4),(1,1,6)]),(1,[(0,0,1),(0,4,5),(1,1,4)]),(1,[(0,1,4),(2,2,0),(1,1,4)]),(1,[(0,0,1),(0,3,5),(1,1,3)]),(1,[(0,1,3),(2,2,0),(1,1,3)]),(1,[(0,0,4),(2,2,0),(2,4,3),(1,1,7)]),(1,[(0,0,3),(2,2,0),(2,3,4),(1,1,7)]),(1,[(0,0,1),(0,4,5),(2,2,0),(1,1,4)]),(1,[(0,0,1),(0,3,5),(2,2,0),(1,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,15,16,17,18,19,20,21,22,23,24,25,27,31,32,33,34,35,36,37,38,39,40,41,43,47,48,49,50,51,52,54,56,57,59],[0,1,2,3,8,9,10,11,12,13,14,26,28,29,30,42,44,45,46,53,55,58,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 227 227 (Nat.pow 2 26 - 1) 38 26 (Nat.pow 2 26) (mkRep 26 38) (Nat.pow 2 988 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,2,3,0,4,11,5,9,6,7,8,10,12,16,14,22],[15,18,19,20,21,28,25,17,24,23,27,33,26,37,45,29],[36,46,30,38,39,13,42,41,34,49,31,55,35,43,32,69],[40,48,68,47,65,44,67,66,61,51,62,53,50,75,71,56],[58,82,60,84,63,83,78,52,92,64,70,86,57,93,97,88],[104,105,54,85,76,59,114,118,115,79,229,236,74,261,116,73],[89,254,257,113,72,259,242,99,91,87,80,77,227,228,234,248],[233,237,102,81,98,101,100,95,235,243,238,231,255,513,96,249],[252,244,140,245,256,424,517,139,142,138,107,108,94,251,246,241],[253,240,250,230,262,260,239,268,324,396,408,447,508,528,277,444],[347,352,381,123,495,497,111,112,121,122,258,232,247,270,273,274],[287,293,372,530,267,367,333,276,283,269,126,128,369,278,373,375],[300,309,306,531,374,355,362,358,380,125,427,472,487,490,496,110],[117,106,109,534,417,271,320,286,294,363,403,405,474,529,263,265],[327,328,329,331,337,284,379,344,282,279,280,521,288,290,503,297],[298,308,313,349,348,351,350,353,370,356,357,378,409,124,120,428],[434,510,443,532,682,119,134,103,90,149,364]]
def stop_d_3 : List (List Nat) := [[w26,w92,w17,w3],[w8,w218,w0,w10],[w17,w125,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 3 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w14,w17,w50,w3,w0],[w13,w17,w49,w3,w0],[w26,w16,w92,w3,w1],[w26,w92,w15,w3,w1],[w26,w17,w78,w3,w0],[w6,w8,w89,w0,w18],[w6,w8,w91,w0,w10],[w6,w8,w52,w0,w34],[w6,w8,w55,w0,w33],[w6,w8,w2,w0,w44],[w16,w125,w3,w0,w1],[w249,w2,w0,w1,w44],[0x4444c4c4c4c4cccc,w2,w0,w1,w44],[w28,w17,w3,w0,w33],[w27,w17,w3,w0,w34],[w92,w17,w3,w0,w10],[w190,w17,w3,w0,w5],[w189,w17,w3,w0,w4],[w8,w218,w0,w4,w5],[w248,w2,w3,w0,w44],[0x5500f500f500ff00,w2,w3,w0,w44],[w194,w17,w3,w0,w5],[w193,w17,w3,w0,w4],[w215,w17,w3,w0,w4],[w110,w17,w3,w0,w4],[w111,w17,w3,w0,w5],[w217,w17,w3,w0,w5],[w17,w2,w3,w0,w44],[w17,w49,w3,w0,w12],[w17,w50,w3,w0,w11],[w15,w125,w3,w0,w1],[w247,w2,w0,w1,w44],[w40,w2,w0,w1,w44],[w2,w218,w0,w1,w10],[w2,w9,w25,w0,w44],[w2,w9,w153,w0,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 3) (nx := stop_x_3) (decHints stop_P 12 [0xf13ff1f13ff1ff1f,0xf1f23f13f0ef1f23,0x23f]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 36 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w20,w6,w8,w2,w0,w33],[w20,w73,w17,w3,w0,w4],[w20,w68,w17,w3,w0,w4],[w20,w17,w2,w3,w0,w33],[w20,w40,w2,w0,w1,w33],[w20,w2,w37,w3,w1,0xffff4f4fffff0000],[w20,w2,w9,w25,w0,w33],[w30,w6,w8,w52,w0,w5],[w30,w27,w17,w3,w0,w5],[0xa0a0a0a0a0a0,w26,w2,w3,w0,w1],[0xa0a0a0a0aaaa,w26,w2,w3,w0,w1],[w77,w26,w6,w2,w0,w1],[w77,w26,w2,w9,w0,w1],[0xafafafaf0000,w2,w154,w3,w0,w1],[0xafafafafaaaa,w26,w2,w3,w0,w1],[w19,w6,w8,w2,w0,w34],[w19,w72,w17,w3,w0,w5],[w19,w69,w17,w3,w0,w5],[w19,w17,w2,w3,w0,w34],[w19,w40,w2,w0,w1,w34],[w19,w2,w37,w3,w1,0xffffffff4f4f0000],[w19,w2,w9,w25,w0,w34],[w35,w26,w36,w2,w3,w1],[w35,w26,w2,w9,w0,w1],[w35,0xf0ffffffffff0f0,w2,w3,w0,w1],[w35,w166,w2,w3,w0,w1],[w35,w6,w8,w2,w0,w10],[w35,w249,w2,w0,w1,w10],[w35,w248,w2,w3,w0,w10],[w35,w89,w2,w3,w0,w1],[w35,w17,w2,w3,w0,w10],[w35,w40,w2,w0,w1,w10],[w35,w2,w154,w3,w0,w1],[w35,w2,w37,w3,w1,w10],[w35,w2,w9,w25,w0,w10],[w35,w2,w9,w0,w1,w44],[w88,w6,w8,w2,w0,w5],[w88,w17,w2,w3,w0,w5],[w88,w40,w2,w0,w1,w5],[w88,w2,w37,w3,w1,w5],[w88,w2,w9,w25,w0,w5],[w29,w6,w8,w55,w0,w4],[w29,w28,w17,w3,w0,w4],[w87,w6,w8,w2,w0,w4],[w87,w17,w2,w3,w0,w4],[w87,w40,w2,w0,w1,w4],[w87,w2,w37,w3,w1,w4],[w87,w2,w9,w25,w0,w4],[w168,w26,w2,w3,w0,w1],[w14,w6,w8,w52,w0,w5],[w14,w6,w8,w2,w0,w39],[w14,w16,w50,w3,w0,w1],[w14,w27,w17,w3,w0,w5],[w14,w73,w17,w3,w0,w5],[w14,w17,w2,w3,w0,w39],[w14,w15,w50,w3,w0,w1],[w14,w40,w2,w0,w1,w39],[w14,w2,w9,w25,w0,w39],[w14,w2,w3,w0,w1,0xffff5f5f50505050],[w13,w6,w8,w55,w0,w4],[w13,w6,w8,w2,w0,w38],[w13,w16,w49,w3,w0,w1],[w13,w28,w17,w3,w0,w4],[w13,w72,w17,w3,w0,w4],[w13,w17,w2,w3,w0,w38],[w13,w15,w49,w3,w0,w1],[w13,w40,w2,w0,w1,w38],[w13,w2,w9,w25,w0,w38],[w13,w2,w3,w0,w1,0xffff50505f5f5050],[w26,0xf0fafafafafaaaa,w2,w3,w0,w1],[w26,w6,w8,w21,w0,w5],[w26,w6,w8,w24,w0,w4],[w26,w6,w8,w2,w0,w18],[w26,w16,w78,w3,w0,w1],[w26,w92,w2,w3,w0,w1],[w26,w92,w2,w3,w1],[w26,w17,w21,w3,w0,w5],[w26,w17,w24,w3,w0,w4],[w26,w17,w2,w3,w0,w18],[w26,w15,w78,w3,w0,w1],[w26,w247,w2,w0,w1,w18],[w26,w40,w2,w0,w1,w18],[w26,w46,w2,w3,w1,w18],[w26,0xaaaa0a0a0a0a0000,w2,w3,w0,w1],[w26,w91,w2,w3,w0,w1],[w26,w2,w125,w3,w0,w1],[w26,w2,w9,w25,w0,w18],[w26,w2,w9,w153,w0,w18],[w26,w2,w9,w0,w1,w44],[w26,w2,w3,w169,w0,w1],[w26,w2,w3,w0,w1,w238],[w26,w2,w3,w0,w1,w237],[w26,w2,w3,w0,w1,w236],[w58,w6,w8,w2,w0,w4],[w58,w17,w2,w3,w0,w4],[w58,w40,w2,w0,w1,w4],[w58,w2,w61,w3,w0,w1],[w58,w2,w9,w25,w0,w4],[w58,w2,w9,w214,w0,w1],[w58,w2,w9,w0,w1,w250],[w75,w6,w8,w2,w0,w4],[w75,w27,w2,w3,w0,w1],[w75,w17,w2,w3,w0,w4],[w75,w40,w2,w0,w1,w4],[w75,w2,w9,w25,w0,w4],[0xf0fcfcfcfcf0000,w2,w3,w0,w1,w18],[w59,w6,w8,w2,w0,w5],[w59,w17,w2,w3,w0,w5],[w59,w40,w2,w0,w1,w5],[w59,w2,w60,w3,w0,w1],[w59,w2,w9,w25,w0,w5],[w59,w2,w9,w216,w0,w1],[w59,w2,w9,w0,w1,w251],[w74,w6,w8,w2,w0,w5],[w74,w28,w2,w3,w0,w1],[w74,w17,w2,w3,w0,w5],[w74,w40,w2,w0,w1,w5],[w74,w2,w9,w25,w0,w5],[w6,w101,w8,w0,w4,w5],[w6,w28,w8,w49,w0,w5],[w6,w28,w8,w0,w4,w12],[w6,w28,w8,w0,w4,w10],[w6,w28,w8,w0,w65,w5],[w6,w27,w8,w50,w0,w4],[w6,w27,w8,w0,w4,w66],[w6,w27,w8,w0,w11,w5],[w6,w27,w8,w0,w5,w10],[w6,w8,w89,w0,w4,w5],[w6,w8,w80,w0,w122,w5],[w6,w8,w108,w7,w0,w5],[w6,w8,w79,w0,w4,w121],[w6,w8,w165,w0,w4,w5],[w6,w8,w7,w109,w0,w4],[w6,w8,w7,w41,w0,w5],[w6,w8,w7,w0,w42,w4],[w6,w8,w7,w0,w18,w10],[w6,w8,w7,w0,w38,w5],[w6,w8,w7,w0,w156,w5],[w6,w8,w7,w0,w4,w39],[w6,w8,w7,w0,w4,w158],[w6,w8,w7,w0,w4,w211],[w6,w8,w7,w0,w4,w54],[w6,w8,w7,w0,w4,w34],[w6,w8,w7,w0,w4,w157],[w6,w8,w7,w0,w210,w5],[w6,w8,w7,w0,w53,w5],[w6,w8,w7,w0,w33,w5],[w6,w8,w7,w0,w155,w5],[w6,w8,w140,w0,w4,w5],[w6,w8,w164,w0,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 36) (nx := stop_x_4) (decHints stop_P 142 [0x52b25f644f02fd3f,0xdf4e3f22fa2fa62f,0x54f443f02f33f1a0,0xab22fa2fdb62f2b5,0x935ff3f02f53fab9,0x64f22faba2fa62f5,0x45f54f63f02f33f6,0xf72f62fecf55f13f,0xfd3f4b22f0ba2f13,0x5f23f65f25f63f02,0xa2f23f72f62f74f7,0x2fab16ab044b22f9,0xf85f0e9f1f63fab0,0x4f4604f641eabf1,0xf85f04f72f04f62f,0x95f22f91eaba2ff6,0x9dd59ab4b4b95fab,0x40b0b0603969332b,0xdd07f007f410b319,0x1100ab]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w6,w8,w163,w0,w4,w5],[w6,w8,w21,w23,w0,w10],[w6,w8,w91,w0,w4,w5],[w6,w8,w167,w0,w4,w5],[w6,w8,w24,w22,w0,w10],[w6,w8,w123,w0,w4,w5],[w6,w8,w124,w0,w4,w5],[w6,0x55005500f5a0f5a0,w7,w0,w4,w5],[w6,0x5500f5a05500f5a0,w7,w0,w4,w5],[w6,w69,w2,w0,w1,w158],[w6,w68,w2,w0,w1,w156],[w6,w89,w2,w0,w1,w18],[w6,0x5f5f5f5fa0a0a0a0,w2,w0,w1,w4],[w6,0x5f5fa0a05f5fa0a0,w2,w0,w1,w5],[w6,w7,w0,0xf5a05500f5a05500,w4,w5],[w6,w7,w0,0xf5a0f5a055005500,w4,w5],[w6,w91,w2,w0,w1,w10],[w6,w52,w2,w0,w1,w34],[w6,w55,w2,w0,w1,w33],[w6,w2,w0,w1,w44],[w16,w28,w3,w0,w1,w33],[w16,w27,w3,w0,w1,w34],[w16,w92,w3,w0,w1,w10],[w16,w190,w3,w0,w1,w5],[w16,w189,w3,w0,w1,w4],[w16,w194,w3,w0,w1,w5],[w16,w193,w3,w0,w1,w4],[w16,w215,w3,w0,w1,w4],[w16,w110,w3,w0,w1,w4],[w16,w111,w3,w0,w1,w5],[w16,w217,w3,w0,w1,w5],[w16,w2,w3,w0,w1,w44],[w16,w49,w3,w0,w1,w12],[w16,w50,w3,w0,w1,w11],[w173,w2,w3,w0,w1,w33],[w178,w2,w3,w0,w1,w34],[0x4444f4f4f4f4f4f4,w2,w3,w0,w1,w10],[w213,w2,w3,w0,w1,0xffff4f4f00000000],[w212,w2,w3,w0,w1,0xffff00004f4f0000],[0x4f4f4f4f4f4f0000,w2,w3,w0,w1,w18],[0x4f4f4f4fb0b0b0b0,w2,w3,w0,w1,w4],[0x4f4f4f4ff0f0f0f0,w2,w37,w3,w1,w4],[0x4f4fb0b04f4fb0b0,w2,w3,w0,w1,w5],[0x4f4ff0f04f4ff0f0,w2,w37,w3,w1,w5],[w36,w91,w3,w0,w1,w10],[w36,w52,w3,w0,w1,w34],[w36,w55,w3,w0,w1,w33],[w36,w2,w3,w0,w1,w44],[w101,w17,w3,w0,w4,w5],[w28,w17,w49,w3,w0,w5],[w28,w17,w3,w0,w4,w12],[w28,w17,w3,w0,w4,w10],[w28,w17,w3,w0,w65,w5],[w28,w15,w3,w0,w1,w33],[w28,w2,w125,w3,w0,w1],[w27,w17,w50,w3,w0,w4],[w27,w17,w3,w0,w4,w66],[w27,w17,w3,w0,w11,w5],[w27,w17,w3,w0,w5,w10],[w27,w15,w3,w0,w1,w34],[w27,w2,w125,w3,w0,w1],[w92,w17,w3,w0,w4,w5],[w92,w15,w3,w0,w1,w10],[w92,w2,w125,w3,w0,w1],[w190,w15,w3,w0,w1,w5],[w189,w15,w3,w0,w1,w4],[w8,w89,w3,w0,w1,w18],[w8,w91,w3,w0,w1,w10],[w8,w52,w3,w0,w1,w34],[w8,w55,w3,w0,w1,w33],[w8,w2,w3,w0,w1,w44],[w172,w2,w3,w0,w1,w33],[w177,w2,w3,w0,w1,w34],[0x5500f5f0f5f0f5f0,w2,w3,w0,w1,w10],[w72,w17,w3,w0,w4,w12],[0x5555050505050000,w2,w3,w0,w1,w44],[w142,w17,w3,w0,w4,w5],[w194,w15,w3,w0,w1,w5],[w194,w2,w3,w0,w1,w12],[w73,w17,w3,w0,w11,w5],[w141,w17,w3,w0,w4,w5],[w193,w15,w3,w0,w1,w4],[w193,w2,w3,w0,w1,w11],[w93,w108,w3,w0,w1,w5],[w93,w109,w3,w0,w1,w4],[w93,0xa5a50000ffff0000,w3,w0,w1,w5],[w93,0xa5a5ffff00000000,w3,w0,w1,w4],[w244,w2,w3,w0,w1,0xffff5f0f00000000],[w243,w2,w3,w0,w1,0xffff00005f0f0000],[0x5f0f5f0f5f0f0000,w2,w3,w0,w1,w18],[0x5f0f5f0fa0f0a0f0,w2,w3,w0,w1,w4],[0x5f0fa0f05f0fa0f0,w2,w3,w0,w1,w5],[0x5f5f0f0fa0a0f0f0,w2,w3,w0,w1,w4],[0x5f5f0f0ff5f5f0f0,w2,w3,w0,w1,w4],[w215,w15,w3,w0,w1,w4],[w89,w17,w3,w0,w4,w5],[w89,w2,w3,w0,w1,0xffff5f5f5f5f0000],[w110,w15,w3,w0,w1,w4],[w110,0xa0a000000f0f0000,w2,w3,w0,w1],[w110,w2,w49,w3,w0,w1],[w110,w2,w3,w0,w1,w65],[w110,w2,w3,w0,w1,0xffff5f5ffffff0f0],[0x5f5fa0a00f0ff0f0,w2,w3,w0,w1,w5],[w111,w15,w3,w0,w1,w5],[w111,0xa0a00f0f00000000,w2,w3,w0,w1],[w111,w2,w50,w3,w0,w1],[w111,w2,w3,w0,w1,w66],[w111,w2,w3,w0,w1,0xffffffff5f5ff0f0],[0x5f5ff5f50f0ff0f0,w2,w3,w0,w1,w5],[w217,w15,w3,w0,w1,w5],[w17,w80,w3,w0,w11,w5],[w17,w182,w3,w0,w4,w5],[w17,w108,w3,w0,w5],[w17,w79,w3,w0,w4,w12],[w17,w7,w3,w0,w4,w54],[w17,w7,w3,w0,w53,w5],[w17,w181,w3,w0,w4,w5],[w17,w109,w3,w0,w4],[w17,w78,w3,w0,w4,w12],[w17,w78,w3,w0,w11,w5],[w17,w78,w3,w0,w10],[w17,w21,w3,w0,w57,w5],[w17,w21,w3,w0,w4,w66],[w17,w21,w3,w0,w34],[w17,w171,w3,w0,w4,w5],[w17,w24,w3,w0,w56,w4],[w17,w24,w3,w0,w33],[w17,w24,w3,w0,w65,w5],[w17,w176,w3,w0,w4,w5],[w17,w49,w3,w0,w5],[w17,w50,w3,w0,w4],[w15,w2,w3,w0,w1,w44],[w15,w49,w3,w0,w1,w12],[w15,w50,w3,w0,w1,w11],[0xa0a00a0aa0a00a0a,w2,w3,w0,w1,w251],[0xa0a0a0a00a0a0a0a,w2,w3,w0,w1,w250],[w7,w2,w3,w0,w1,w44],[w140,w2,w3,w0,w1,w44],[w63,w2,w3,w0,w1,w44],[w64,w2,w3,w0,w1,w44],[w31,w2,w3,w0,w1,w44],[0xaaaa0a0a0a0a0000,w2,w3,w0,w1,w44],[w91,w2,w3,w0,w1,w44],[w2,w235,w3,w0,w1,w44],[w2,w125,w3,w0,w1],[w2,0xafaf0f0f5050f0f0,w3,w0,w1,w4],[w2,0xafaf50500f0ff0f0,w3,w0,w1,w5],[w2,w100,w3,w0,w1,w44],[w2,w99,w3,w0,w1,w44],[w2,w232,w3,w0,w1,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 36) (nx := stop_x_4) (decHints stop_P 183 [0xab1dd053f84fab0,0xf53fa5f07f0efbdd,0xf02fabab0e8d3f33,0x8adba0e4bf1f0e63,0x14f670f33ab4ba2f,0x65f72f8c0e6314f6,0x494f349c494f490f,0xf72fb2f4645f72f4,0x7f64fe3fab85fb2,0xf39c02fd3f33f53f,0xf0e4b1e444f38c43,0xf54f55f54f25f575,0xf3a0df44d0df2e0d,0xc9c1e0df25f43a0d,0xa0df4a0df45d0df8,0xf74f43f74f44f44,0x4b2f4410f10f1e41,0x4f74f74f4410f74f,0x45f662e40f0e0df0,0xd0df40f6640fecf6,0xf74f465f442e50ff,0x70f6670f650f4450,0x90f4490f423f14f6,0xf14f62fab13f94f4,0xbf3f817fabb5f894,0x6f1eab63f72f35fa,0xab8f]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w2,w218,w0,w1,w4,w5],[w2,w9,w3,w0,w1,w44],[w2,w9,w0,w1,w44],[w2,w3,w25,w0,w1,w44],[w2,w3,w153,w0,w1,w44],[w2,w3,w0,0xff000f000f000000,w1,w44],[w2,w3,w0,w234,w1,w44],[w2,w3,w0,w1,0xffff5f5f5f5f0000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 36) (nx := stop_x_4) (decHints stop_P 10 [0x2fab22f0e8a5f84f,0xfba95f2]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 308 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0x5050f0f0,w2,w50,w3,w0,w1,w4],[w136,w6,w8,w7,w0,w4,w5],[w136,w6,w68,w2,w0,w1,w4],[w136,w2,w3,w0,w1,w155],[0xa0a0f0f0,0x5f5f0f0f00000000,w2,w3,w0,w1,w4],[0xa0f0a0f0,w243,w2,w3,w0,w1,w4],[w47,w6,w2,w0,w1,w33],[w47,w73,w2,w3,w0,w1,w11],[w47,w2,w9,w0,w1,w33],[w47,w2,w3,w41,w0,w1,w33],[0xb0b0b0b0,w212,w2,w3,w0,w1,w4],[w20,w29,w6,w8,w2,w0,w4],[w20,w29,w17,w2,w3,w0,w4],[w20,w29,w40,w2,w0,w1,w4],[w20,w29,w2,w37,w3,w1,w4],[w20,w29,w2,w9,w25,w0,w4],[w20,w13,w6,w8,w2,w0,w4],[w20,w13,w17,w2,w3,w0,w4],[w20,w13,w40,w2,w0,w1,w4],[w20,w13,w2,w61,w3,w0,w1],[w20,w13,w2,w9,w25,w0,w4],[w20,w6,w8,w7,w0,w4,w5],[w20,w6,w2,w0,w1,w33],[w20,w16,w73,w3,w0,w1,w4],[w20,w16,w68,w3,w0,w1,w4],[w20,w16,w2,w3,w0,w1,w33],[w20,w212,w2,w37,w3,w1,w4],[w20,w36,w2,w3,w0,w1,w33],[w20,w8,w2,w3,w0,w1,w33],[w20,w73,w15,w3,w0,w1,w4],[w20,w73,w2,w3,w0,w1,w11],[w20,0x5f5f0f0f55550000,w2,w3,w0,w1,w4],[w20,w68,w15,w3,w0,w1,w4],[w20,w17,w7,w3,w0,w4,w5],[w20,w17,w21,w3,w0,w4,w5],[w20,w15,w2,w3,w0,w1,w33],[w20,w7,w2,w3,w0,w1,w33],[w20,w7,w2,w3,w0,w1,w155],[w20,w63,w2,w3,w0,w1,w33],[w20,w31,w2,w3,w0,w1,w33],[w20,w2,w123,w3,w0,w1,w4],[w20,w2,w99,w3,w0,w1,w33],[w20,w2,w9,w3,w0,w1,w33],[w20,w2,w9,w0,w1,w33],[w20,w2,w3,w25,w0,w1,w33],[w20,w2,w3,w0,w1,0xff0f0f0fff000000,w4],[w30,w19,w6,w8,w2,w0,w5],[w30,w19,w17,w2,w3,w0,w5],[w30,w19,w40,w2,w0,w1,w5],[w30,w19,w2,w37,w3,w1,w5],[w30,w19,w2,w9,w25,w0,w5],[w30,w13,w6,w8,w2,w0,w4],[w30,w13,w27,w2,w3,w0,w1],[w30,w13,w17,w2,w3,w0,w4],[w30,w13,w40,w2,w0,w1,w4],[w30,w13,w2,w9,w25,w0,w4],[w30,w6,w8,w7,w0,w4,w5],[w30,w6,w52,w2,w0,w1,w5],[w30,w16,w27,w3,w0,w1,w5],[w30,w178,w2,w3,w0,w1,w5],[w30,w36,w52,w3,w0,w1,w5],[w30,w27,w15,w3,w0,w1,w5],[w30,w27,w2,w50,w3,w0,w1],[w30,w8,w52,w3,w0,w1,w5],[w30,w177,w2,w3,w0,w1,w5],[w30,w17,w21,w3,w0,w5],[w30,w63,w2,w3,w0,w1,w33],[w30,w2,w123,w3,w0,w1],[w30,w2,w99,w3,w0,w1,w33],[0xf0f0f0f0000,w2,w3,w0,w1,w18],[0x50500000f0f0,w2,w49,w3,w0,w1,w5],[w137,w6,w8,w7,w0,w4,w5],[w137,w6,w69,w2,w0,w1,w5],[w137,w2,w3,w0,w1,w157],[0xa0a00000f0f0,0x5f5f00000f0f0000,w2,w3,w0,w1,w5],[0xa0a0a0a0a0a0,w2,w3,w0,w1,w10],[0xa0a0aaaaaaaa,w14,w2,w3,w0,w1,w39],[0xa0a0f0f0f0f0,w14,w2,w3,w0,w1,w5],[0xa0f00000a0f0,w244,w2,w3,w0,w1,w5],[w45,w6,w2,w0,w1,w34],[w45,w72,w2,w3,w0,w1,w12],[w45,w2,w9,w0,w1,w34],[w45,w2,w3,w0,w42,w1,w34],[0xaaaaa0a0aaaa,w13,w2,w3,w0,w1,w38],[w77,w14,w13,w2,w3,w0,w1],[w77,w14,w2,w3,w0,w1,w12],[w77,w13,w2,w3,w0,w1,w11],[w77,w26,w2,w3,w0,w1],[w77,w26,w2,w3,w0,w1,w18],[w77,w6,w2,w0,w1,w10],[w77,w2,w9,w0,w1,w4,w12],[w77,w2,w9,w0,w1,w11,w5],[w77,w2,w9,w0,w1,w10],[0xb0b00000b0b0,w213,w2,w3,w0,w1,w5],[0xc0c0cccccccc,w14,w2,w3,w0,w1,w39],[0xccccc0c0cccc,w13,w2,w3,w0,w1,w38],[0xcccccccccccc,w26,w2,w3,w0,w1,w18],[w19,w14,w6,w8,w2,w0,w5],[w19,w14,w17,w2,w3,w0,w5],[w19,w14,w40,w2,w0,w1,w5],[w19,w14,w2,w60,w3,w0,w1],[w19,w14,w2,w9,w25,w0,w5],[w19,w6,w8,w7,w0,w4,w5],[w19,w6,w2,w0,w1,w34],[w19,w16,w72,w3,w0,w1,w5],[w19,w16,w69,w3,w0,w1,w5],[w19,w16,w2,w3,w0,w1,w34],[w19,w213,w2,w37,w3,w1,w5],[w19,w36,w2,w3,w0,w1,w34],[w19,w8,w2,w3,w0,w1,w34],[w19,w72,w15,w3,w0,w1,w5],[w19,w72,w2,w3,w0,w1,w12],[w19,w69,w15,w3,w0,w1,w5],[w19,0x5f5f55550f0f0000,w2,w3,w0,w1,w5],[w19,w17,w7,w3,w0,w4,w5],[w19,w17,w24,w3,w0,w4,w5],[w19,w15,w2,w3,w0,w1,w34],[w19,w7,w2,w3,w0,w1,w34],[w19,w7,w2,w3,w0,w1,w157],[w19,w64,w2,w3,w0,w1,w34],[w19,w31,w2,w3,w0,w1,w34],[w19,w2,w124,w3,w0,w1,w5],[w19,w2,w100,w3,w0,w1,w34],[w19,w2,w9,w3,w0,w1,w34],[w19,w2,w9,w0,w1,w34],[w19,w2,w3,w25,w0,w1,w34],[w19,w2,w3,w0,w1,0xff0fff000f0f0000,w5],[0xf0f0a0a0f0f0,w13,w2,w3,w0,w1,w4],[w35,w14,w2,w3,w0,w1,w39],[w35,w13,w2,w3,w0,w1,w38],[w35,w26,w2,w3,w0,w1],[w35,w26,w2,w3,w0,w1,w18],[w35,w26,w2,w3,w1,w18],[w35,0xf0ff0f0fffff0f0,w2,w3,w0,w1,w5],[w35,0xf0ffffff0f0f0f0,w2,w3,w0,w1,w4],[w35,w6,w8,w2,w0,w4,w5],[w35,w6,w2,w0,w1,w10],[w35,w16,w2,w3,w0,w1,w10],[w35,w249,w2,w0,w1,w4,w5],[w35,w36,w2,w3,w0,w1,w10],[w35,w8,w2,w3,w0,w1,w10],[w35,w248,w2,w3,w0,w4,w5],[w35,w17,w2,w3,w0,w4,w5],[w35,w15,w2,w3,w0,w1,w10],[w35,w40,w2,w0,w1,w4,w5],[w35,w7,w2,w3,w0,w1,w10],[w35,w31,w2,w3,w0,w1,w10],[w35,w91,w2,w3,w0,w1,w10],[w35,w2,w235,w3,w0,w1,w10],[w35,w2,w37,w3,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 631 [0xf41081df40ba02df,0x81df581dffcf371d,0xa89f4b0e540e5fb3,0xdf3d1df755d1dffb,0xfb2e5b10e5b4b1d1,0x50f144a4a114111e,0x7f4bf91df99f4451,0xa011df65a9f0c5f2,0xfc9fb9f9047f37f6,0x321df5141df13f57,0xf04f67fa241df85f,0x9d9fd5fa0fab341d,0x5b881e9f77f1353f,0xe8e5f82e5bb81df,0xdfdb0af6f9f13f11,0x7f2a1dff5fa7b91,0xf804f8a4f7a1df51,0x6feb1df70c1dfa0,0xc1df23f6ac1df13f,0x2b1af1ab6d1df4db,0x1f2bce1dfa343f1f,0xf620f6355f1df7bf,0xe585f116f5ecf23,0x302df0e52b0e524f,0xd02df0e51ab5b4f5,0x90df0ec4f1ea826f,0x53f87f153f882af2,0x5801df133f3af1ab,0xb97fa01dfaa4af5,0xb6afabd0f0b5af1,0x1fa41df520f57af9,0x100b0bc1f90b8afb,0xb1dfa0b4091df33f,0x4336633f40bd3f49,0x3f552e1d5662f1df,0xe0b1e5ecf61d1e5d,0xcc0e20e50eab0ea1,0x1df69b02dfababcc,0x81dfe61dfa7f6018,0xb0e560e5fb281df6,0x522bfd1dffba89f4,0xa4b4b89f4b0e540e,0xdf4b20b4b02ffbfb,0xe800e84b0d1df4d1,0x6db6db006001efb2,0x4be0f4b662040f06,0x2fabab63f821df4b,0xf3fb5f4b4bc31df0,0xecbfb00efb4bab4b,0xff3f0efb4002efb0,0xdf4a00690df690d,0xf690df010f041e69,0x1e4be91df3a1dfb5,0x41dfb2f36fc7fb7f,0xf41df84f911df2be,0xfab051df35fd7fdb,0xf0343f0baaf9af21,0x1df0e80d61df071d,0xe5be5f5b2e8a8,0xfa691df4291dfb2f,0xf4a1dff5fdb2c91d,0x35f8a4f6a1df2017,0xfdb1df21c1df21f7,0xdfe3f46c1dfb2f06,0xdf64f50e1dfab7c1,0xabe1dfa35304d5e1,0x80f4349f1df6b64f,0x84f016f2b74fe3f4,0xf2b2b21e524f2b02,0x2b04d2bb4f2b402d,0xf1edb826fc02df0e,0x3f882afc4f0e290d,0xb4b5904d43f87f04,0xf02fed225f4b94b0,0x5f44f0e2abab731d,0xb22992ab4b9ab887,0x29220b22eab4bab4,0x1dffb8855f10baf3,0xfbe5ffbfb880fb98,0xbd91df1e855f000e,0x5062f46a5f2f5fa4,0xa2f8f6f8a4f5a1df,0x6f46f4b2c1df44f,0xf46435314f52b55f,0x6f46a372f016f572,0x5b4f594f224f0e5f,0xf062f8702df790df,0xa5f3802df514]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w35,w2,w43,w0,w1,w4,w5],[w35,w2,w9,w3,w0,w1,w10],[w35,w2,w9,w25,w0,w4,w5],[w35,w2,w9,w0,w1,w4,w12],[w35,w2,w9,w0,w1,w11,w5],[w35,w2,w9,w0,w1,w10],[w35,w2,w3,w25,w0,w1,w10],[w35,w2,w3,w0,w48,w4,w5],[w35,w2,w3,w0,w234,w1,w10],[w35,w2,w3,w0,w1,w44],[w35,w2,w3,w102,w1,w4,w5],[w88,w13,w2,w3,w0,w1],[w88,w6,w2,w0,w1,w5],[w88,w16,w2,w3,w0,w1,w5],[w88,w36,w2,w3,w0,w1,w5],[w88,w8,w2,w3,w0,w1,w5],[w88,w15,w2,w3,w0,w1,w5],[w88,w7,w2,w3,w0,w1,w5],[w88,w31,w2,w3,w0,w1,w5],[w88,w2,w9,w3,w0,w1,w5],[w88,w2,w9,w0,w1,w5],[w88,w2,w3,w25,w0,w1,w5],[0xfafafafafafa,w2,w3,w0,w1,w10],[w29,w14,w6,w8,w2,w0,w5],[w29,w14,w28,w2,w3,w0,w1],[w29,w14,w17,w2,w3,w0,w5],[w29,w14,w40,w2,w0,w1,w5],[w29,w14,w2,w9,w25,w0,w5],[w29,w6,w8,w7,w0,w4,w5],[w29,w6,w55,w2,w0,w1,w4],[w29,w16,w28,w3,w0,w1,w4],[w29,w173,w2,w3,w0,w1,w4],[w29,w36,w55,w3,w0,w1,w4],[w29,w28,w15,w3,w0,w1,w4],[w29,w28,w2,w49,w3,w0,w1],[w29,w8,w55,w3,w0,w1,w4],[w29,w172,w2,w3,w0,w1,w4],[w29,w17,w24,w3,w0,w4],[w29,w64,w2,w3,w0,w1,w34],[w29,w2,w124,w3,w0,w1],[w29,w2,w100,w3,w0,w1,w34],[w87,w14,w2,w3,w0,w1],[w87,w6,w2,w0,w1,w4],[w87,w16,w2,w3,w0,w1,w4],[w87,w36,w2,w3,w0,w1,w4],[w87,w8,w2,w3,w0,w1,w4],[w87,w15,w2,w3,w0,w1,w4],[w87,w7,w2,w3,w0,w1,w4],[w87,w31,w2,w3,w0,w1,w4],[w87,w2,w9,w3,w0,w1,w4],[w87,w2,w9,w0,w1,w4],[w87,w2,w3,w25,w0,w1,w4],[w32,w28,w2,w3,w1,w4,w12],[w32,w28,w2,w3,w1,w65,w5],[w32,w27,w2,w3,w1,w4,w66],[w32,w27,w2,w3,w1,w11,w5],[w32,w2,w9,w0,w1,w4,w54],[w32,w2,w9,w0,w1,w53,w5],[w97,w2,w9,w0,w1,w4,w12],[w97,w2,w3,w0,w1,w33],[w95,w2,w9,w0,w1,w11,w5],[w95,w2,w3,w0,w1,w34],[w168,w2,w3,w0,w1,w4,w12],[w168,w2,w3,w0,w1,w11,w5],[w168,w2,w3,w0,w1,w10],[w14,w6,w8,w7,w0,w4,w5],[w14,w6,w8,w24,w0,w4,w5],[w14,w6,w52,w2,w0,w1,w5],[w14,w6,w2,w0,w1,w39],[w14,w16,w27,w3,w0,w1,w5],[w14,w16,w73,w3,w0,w1,w5],[w14,w16,w2,w3,w0,w1,w39],[w14,w178,w2,w3,w0,w1,w5],[w14,w36,w52,w3,w0,w1,w5],[w14,w36,w2,w3,w0,w1,w39],[w14,0x5050f0f050505050,w2,w3,w0,w1,w5],[w14,w27,w15,w3,w0,w1,w5],[w14,w27,w2,w50,w3,w0,w1],[w14,w27,w2,w3,w0,w1,w66],[w14,w8,w52,w3,w0,w1,w5],[w14,w8,w2,w3,w0,w1,w39],[w14,w177,w2,w3,w0,w1,w5],[w14,0x5555f5f50000f0f0,w2,w3,w0,w1,w5],[w14,w73,w15,w3,w0,w1,w5],[w14,w17,w21,w3,w0,w5],[w14,w15,w2,w3,w0,w1,w39],[w14,w7,w2,w3,w0,w1,w39],[w14,w64,w2,w3,w0,w1,w39],[w14,w31,w2,w3,w0,w1,w39],[w14,w2,w50,w3,w0,w1],[w14,w2,w123,w3,w0,w1,w5],[w14,w2,w100,w3,w0,w1,w39],[w14,w2,w9,w3,w0,w1,w39],[w14,w2,w9,w0,w1,w39],[w14,w2,w3,w25,w0,w1,w39],[w14,w2,w3,w216,w0,w1],[w14,w2,w3,w0,w1,w39,w44],[w14,w2,w3,w0,w1,w39,0xffffafafaaaaaaaa],[w14,w2,w3,w0,w1,w44],[w13,w6,w8,w7,w0,w4,w5],[w13,w6,w8,w21,w0,w4,w5],[w13,w6,w55,w2,w0,w1,w4],[w13,w6,w2,w0,w1,w38],[w13,w16,w28,w3,w0,w1,w4],[w13,w16,w72,w3,w0,w1,w4],[w13,w16,w2,w3,w0,w1,w38],[w13,w173,w2,w3,w0,w1,w4],[w13,w36,w55,w3,w0,w1,w4],[w13,w36,w2,w3,w0,w1,w38],[w13,0x50505050f0f05050,w2,w3,w0,w1,w4],[w13,w28,w15,w3,w0,w1,w4],[w13,w28,w2,w49,w3,w0,w1],[w13,w28,w2,w3,w0,w1,w65],[w13,w8,w55,w3,w0,w1,w4],[w13,w8,w2,w3,w0,w1,w38],[w13,w172,w2,w3,w0,w1,w4],[w13,0x55550000f5f5f0f0,w2,w3,w0,w1,w4],[w13,w72,w15,w3,w0,w1,w4],[w13,w17,w24,w3,w0,w4],[w13,w15,w2,w3,w0,w1,w38],[w13,w7,w2,w3,w0,w1,w38],[w13,w63,w2,w3,w0,w1,w38],[w13,w31,w2,w3,w0,w1,w38],[w13,w2,w49,w3,w0,w1],[w13,w2,w124,w3,w0,w1,w4],[w13,w2,w99,w3,w0,w1,w38],[w13,w2,w9,w3,w0,w1,w38],[w13,w2,w9,w0,w1,w38],[w13,w2,w3,w25,w0,w1,w38],[w13,w2,w3,w214,w0,w1],[w13,w2,w3,w0,w1,w38,w44],[w13,w2,w3,w0,w1,w38,0xffffaaaaafafaaaa],[w13,w2,w3,w0,w1,w44],[w26,w6,w8,w2,w0,w4,w5],[w26,w6,w21,w2,w0,w1,w5],[w26,w6,w24,w2,w0,w1,w4],[w26,w6,w2,w0,w1,w18],[w26,w16,w21,w3,w0,w1,w5],[w26,w16,w24,w3,w0,w1,w4],[w26,w16,w2,w3,w0,w1,w18],[w26,w36,w2,w3,w0,w1,w18],[w26,w28,w24,w2,w3,w1,w4],[w26,w28,w2,w3,w0,w1,w4],[w26,w27,w21,w2,w3,w1,w5],[w26,w27,w2,w3,w0,w1,w5],[w26,w8,w21,w3,w0,w1,w5],[w26,w8,w24,w3,w0,w1,w4],[w26,w8,w2,w3,w0,w1,w18],[w26,w17,w2,w3,w0,w4,w5],[w26,w15,w21,w3,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 632 [0x4f1922f10826f226,0xfc4f1ea290df0b0c,0x22f882afc4f95fc4,0x87fc4f75fc4fc4f0,0xb512df22754f222f,0x84b702df4b802df4,0x2dfabab4babfbfb8,0xb24b20efb95f2251,0x2efb0b0b22fd0b0,0xb2b0a01df7883af0,0x1df03af0b5b4af5,0x7f5b5b0b0b5b0b78,0x1e00b797f0bc4f09,0xd31f9451df0e8422,0x2b651df0b9551dfd,0xcaf51f751df2b80f,0x1dfc5f10e961f0b9,0x69e7f6ab1dfa9619,0xb446f1df43344c5f,0xdc60e4e7f442edc2,0xdb1e92b2b22b74f4,0x2ed992b2b20edd0e,0xf28827f112efb992,0x127f98011df85137,0xdf147f8899892a9f,0x9cea0df9247f9290,0xc8c98cda0df9c9c9,0x8f117740e711f7f8,0x3b0df002260e2000,0x504454545003b0df,0xf8b311df3b0df044,0x1f1f71df0961df18,0xe8c7fa81dfdd013,0x6fabab1e8fbe5ffb,0xdf28fe81df691df3,0xc91dff5f390df791,0xf8a4fecdb6a1dfec,0xaba0fecabd11dfd7,0xeafdaf4b1df0e1df,0xf3e1df5b1df2e1df,0xf06fc7fdb1dfaba0,0x90df5e1df1c1df36,0x66faf490df6e1df7,0xf4f1dfecf68b6633,0xaf6eaf1e62e7c6ec,0xd911dfab16f67cf,0xf4dabb4f402df24f,0x28fdaf0b0b4d4d0b,0xfc02dfaba0f41eab,0x2afdd0eab0b0b826,0x87f0babaaf88dddd,0x22abab22cc4d2aaf,0x402df2c02df24b4d,0x9babab4d1eab3e82,0xf0e71df1861df38f,0xe8c9fb81dfab10d0,0xfabab1e8fbe5ffb0,0x1df1bfd81df0af57,0xf3cb91dff5fd4f49,0xdf67f8a4f3ca7a1d,0xf1afab21f3cab721,0xdf121df421dfea1d,0x21fdd1dffa1dfcd1,0x57f06fc9feb1dfab,0xf0a0df6d1df0c1df,0x4433442bfe4f7d1d,0xe4c474f3bf74f49b,0x44c2bf4121df1e42,0xf24f6c321dfab16f,0xab0bfab4db4f302d,0x1eab1bf421df99ab,0x9826fd02dfab21f6,0x88abab2afab0edd9,0xcab2d9f87f9abd9f,0xdf24bab22abab22c,0xedd3e82302df2d02,0x4bf0148f3ddddab1,0x4bfab01cb21df5bf,0xe5ffb0e85bfab1cb,0xb21dfab88ab3e8fb,0x8f64fb8ababf3fab,0xabd31dff5f58f465,0x31df6bf8a4f3c58f,0xab10b21f0b44fabe,0xb04a0f4d09ab921f,0xf206f5bfab164bfa,0xb21dfababf31df68,0x31dff21df643aa3,0x78ff21df64131df]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w26,w15,w24,w3,w0,w1,w4],[w26,w15,w2,w3,w0,w1,w18],[w26,w247,w2,w0,w1,w4,w5],[w26,w40,w2,w0,w1,w4,w5],[w26,w80,w2,w3,w0,w1,w5],[w26,w79,w2,w3,w0,w1,w4],[w26,w7,w2,w3,w0,w1,w18],[w26,w140,w2,w3,w0,w1,w18],[w26,w46,w2,w3,w1,w4,w5],[w26,w31,w21,w3,w0,w1,w5],[w26,w31,w24,w3,w0,w1,w4],[w26,w31,w2,w3,w0,w1,w18],[w26,w78,w2,w3,w0,w1],[w26,w21,w24,w2,w3,w0,w1],[w26,w21,w2,w9,w0,w1,w5],[w26,w21,w2,w3,w23,w0,w1],[w26,w21,w2,w3,w82,w1,w5],[w26,w24,w2,w9,w0,w1,w4],[w26,w24,w2,w3,w22,w0,w1],[w26,w24,w2,w3,w81,w1,w4],[w26,w2,w133,w3,w0,w1,w5],[w26,w2,w132,w3,w0,w1,w4],[w26,w2,w61,w3,w0,w1,w5],[w26,w2,w192,w3,w0,w1,w5],[w26,w2,w60,w3,w0,w1,w4],[w26,w2,w191,w3,w0,w1,w4],[w26,w2,w232,w3,w0,w1,w18],[w26,w2,w139,w3,w0,w1,w5],[w26,w2,w138,w3,w0,w1,w4],[w26,w2,w9,w3,w0,w1,w18],[w26,w2,w9,w25,w0,w4,w5],[w26,w2,w9,w153,w0,w4,w5],[w26,w2,w9,w22,w0,w1,w5],[w26,w2,w9,w23,w0,w1,w4],[w26,w2,w9,w0,w1,w18],[w26,w2,w3,w25,w0,w1,w18],[w26,w2,w3,w153,w0,w1,w18],[w26,w2,w3,w160,w0,w1],[w26,w2,w3,w0,w1,w18,w44],[w26,w2,w3,w0,w1,w18,w220],[w26,w2,w3,w0,w1,w44],[w26,w2,w3,w1,w18,w71],[w240,w2,w3,w0,w1,w4,w33],[w240,w2,w3,w0,w1,w33],[w58,w6,w2,w0,w1,w4],[w58,w16,w2,w3,w0,w1,w4],[w58,w36,w2,w3,w0,w1,w4],[w58,w8,w2,w3,w0,w1,w4],[w58,w113,w2,w3,w0,w1,w4],[w58,w15,w2,w3,w0,w1,w4],[w58,0xa0a0a0a00a0a0a0a,w2,w3,w0,w1,w4],[w58,w7,w2,w3,w0,w1,w4],[w58,w63,w2,w3,w0,w1,w4],[w58,w31,w2,w3,w0,w1,w4],[w58,w21,w2,w3,w0,w1,w4],[w58,w2,w99,w3,w0,w1,w4],[w58,w2,0xafafafaffafafafa,w3,w0,w1,w4],[w58,w2,w9,w3,w0,w1,w4],[w58,w2,w9,w0,w1,w4],[w58,w2,w3,0xf000f0000f000f00,w0,w1,w4],[w58,w2,w3,w25,w0,w1,w4],[w58,w2,w3,w214,w0,w1],[w58,w2,w3,w214,w0,w1,w4],[w58,w2,w3,w41,w0,w1],[w58,w2,w3,w0,w105,w1,w4],[w58,w2,w3,w0,w1,w33],[w58,w2,w3,w0,w1,w250],[w75,w6,w2,w0,w1,w4],[w75,w16,w2,w3,w0,w1,w4],[w75,w36,w2,w3,w0,w1,w4],[w75,w8,w2,w3,w0,w1,w4],[w75,w15,w2,w3,w0,w1,w4],[w75,w7,w2,w3,w0,w1,w4],[w75,w63,w2,w3,w0,w1,w4],[w75,w31,w2,w3,w0,w1,w4],[w75,w21,w2,w3,w0,w1],[w75,w2,w99,w3,w0,w1,w4],[w75,w2,w9,w3,w0,w1,w4],[w75,w2,w9,w0,w1,w4],[w75,w2,w3,w25,w0,w1,w4],[w75,w2,w3,w22,w0,w1],[w75,w2,w3,w41,w0,w1],[w242,w2,w3,w0,w1,w5,w34],[w242,w2,w3,w0,w1,w34],[w59,w6,w2,w0,w1,w5],[w59,w16,w2,w3,w0,w1,w5],[w59,w36,w2,w3,w0,w1,w5],[w59,w8,w2,w3,w0,w1,w5],[w59,w112,w2,w3,w0,w1,w5],[w59,w15,w2,w3,w0,w1,w5],[w59,0xa0a00a0aa0a00a0a,w2,w3,w0,w1,w5],[w59,w7,w2,w3,w0,w1,w5],[w59,w64,w2,w3,w0,w1,w5],[w59,w31,w2,w3,w0,w1,w5],[w59,w24,w2,w3,w0,w1,w5],[w59,w2,w100,w3,w0,w1,w5],[w59,w2,0xafaffafaafaffafa,w3,w0,w1,w5],[w59,w2,w9,w3,w0,w1,w5],[w59,w2,w9,w0,w1,w5],[w59,w2,w3,0xf0000f00f0000f00,w0,w1,w5],[w59,w2,w3,w25,w0,w1,w5],[w59,w2,w3,w216,w0,w1],[w59,w2,w3,w216,w0,w1,w5],[w59,w2,w3,w0,w42,w1],[w59,w2,w3,w0,w118,w1,w5],[w59,w2,w3,w0,w1,w34],[w59,w2,w3,w0,w1,w251],[0xf0ff0f0fffff0f0,w2,w3,w0,w1,w5],[w74,w6,w2,w0,w1,w5],[w74,w16,w2,w3,w0,w1,w5],[w74,w36,w2,w3,w0,w1,w5],[w74,w8,w2,w3,w0,w1,w5],[w74,w15,w2,w3,w0,w1,w5],[w74,w7,w2,w3,w0,w1,w5],[w74,w64,w2,w3,w0,w1,w5],[w74,w31,w2,w3,w0,w1,w5],[w74,w24,w2,w3,w0,w1],[w74,w2,w100,w3,w0,w1,w5],[w74,w2,w9,w3,w0,w1,w5],[w74,w2,w9,w0,w1,w5],[w74,w2,w3,w25,w0,w1,w5],[w74,w2,w3,w23,w0,w1],[w74,w2,w3,w0,w42,w1],[0xf0ffffff0f0f0f0,w2,w3,w0,w1,w4],[w149,w2,w3,w0,w1,w39],[w148,w2,w3,w0,w1,w38],[w166,w2,w3,w22,w0,w1,w5],[w166,w2,w3,w23,w0,w1,w4],[w166,w2,w3,w0,w1,w18],[w6,w101,w2,w0,w1,w4,w5],[w6,w28,w8,w0,w4,w5],[w6,w28,w2,w49,w0,w1,w5],[w6,w28,w2,w0,w1,w4,w12],[w6,w28,w2,w0,w1,w4,w10],[w6,w28,w2,w0,w1,w65,w5],[w6,w27,w8,w0,w4,w5],[w6,w27,w2,w50,w0,w1,w4],[w6,w27,w2,w0,w1,w4,w66],[w6,w27,w2,w0,w1,w11,w5],[w6,w27,w2,w0,w1,w5,w10],[w6,w8,w69,w7,w0,w4,w5],[w6,w8,w68,w7,w0,w4,w5],[w6,w8,w80,w7,w0,w4,w5],[w6,w8,w79,w7,w0,w4,w5],[w6,w8,w7,w22,w0,w4,w5],[w6,w8,w7,w23,w0,w4,w5],[w6,w8,w7,w0,w18,w4,w5],[w6,w8,w7,w0,w4,w122,w5],[w6,w8,w7,w0,w4,w11,w5],[w6,w8,w7,w0,w4,w5,w121]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 565 [0xfab16f78f031df46,0x64331df6478f131d,0x24f6cab16ab046bf,0xf63fab202df02fab,0xbb4fab1cbab01c68,0x9abab0bfab831dfa,0xfd21df2eabe0fab9,0xab58f78fababe21d,0xabab04ab04ab641e,0x16ab044dab16ab16,0xab164d4a0fab04ab,0x331dfe02dfab621f,0x6fab16ab0445fab8,0xf40f50f07bf01982,0xab99ab10ab01a31d,0xb2afabb31dfa31df,0xf0eab7bf88b5f0ea,0xdf88f7bf87f9ab75,0x11dfab22ccab2a31,0xf2e4b2ab0e22eab3,0x82202df2e02df2e0,0x1dfabab88fabab3e,0x24b1e8b31df63f63,0x1154520eab4bab1e,0x1b9f112e5b1440e7,0xb9f341df8241df85,0x2df141df176d1df,0xf88541df641df850,0x5b541df1e2d5f1d5,0xf711271e25511722,0x118641df20e7002d,0x20e8ab5af18810e8,0x2ab8a41df870baab,0x113e57af15afabab,0xe50eabaa56af522,0xf0bab18af88aa118,0x51120eab5572118a,0x660e200260e2115,0xf41df820b7f002e8,0x25e1dfb7f051df7,0x51df82ff1dfe41df,0x79af09af88251df3,0x2b2002278251df1e,0xe2ff1df20070e200,0x220e0b28351df70,0xbdd451df08800e80,0x751df829db4d70e5,0xdf0451dfdddd74d7,0x1df0e2b003e2b651,0xb2b20edddbdb2b55,0xdd0caf88dbdb0082,0xedd2b2b2200caf9,0xe21e922002b2b002,0xeab223eab221edd1,0xf393854fab0e10f0,0xdf8bf0113e7b951d,0x7b7b0e156f300a51,0xdfcb9819bf1156f1,0xb09bfcb056f39a51,0xe066f0e03e6b8bf0,0xf06b6b11bbfabf10,0xbbfab0b90cbf0066,0xbf1c166f0b3abf19,0xebf98f0761dfdbfc,0x81df0a8f6b781df1,0xe00e10e01fbf7b8,0x1fbf600a8fb8f1]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w6,w8,w7,w0,w4,w5,w12],[w6,w8,w7,w0,w4,w5,w10],[w6,w8,w63,w0,w4,w5],[w6,w8,w64,w0,w4,w5],[w6,w8,w21,w23,w0,w4,w5],[w6,w8,w21,w0,w11,w5],[w6,w8,w21,w0,w5,w10],[w6,w8,w106,w0,w4,w5],[w6,w8,w52,w0,w4,w5],[w6,w8,w86,w0,w4,w5],[w6,w8,w24,w22,w0,w4,w5],[w6,w8,w24,w0,w4,w12],[w6,w8,w24,w0,w4,w10],[w6,w8,w107,w0,w4,w5],[w6,w8,w55,w0,w4,w5],[w6,w8,w85,w0,w4,w5],[w6,w8,w90,w0,w4,w5],[w6,w8,w2,w22,w0,w11,w5],[w6,w8,w2,w22,w0,w5,w10],[w6,w8,w2,w83,w0,w4,w5],[w6,w8,w2,w41,w0,w5],[w6,w8,w2,w23,w0,w4,w12],[w6,w8,w2,w23,w0,w4,w10],[w6,w8,w2,w84,w0,w4,w5],[w6,w8,w2,w76,w0,w4,w5],[w6,w8,w2,w0,w57,w4,w5],[w6,w8,w2,w0,w42,w4],[w6,w8,w2,w0,w56,w4,w5],[w6,w8,w2,w0,w18,w4,w12],[w6,w8,w2,w0,w18,w11,w5],[w6,w8,w2,w0,w18,w10],[w6,w8,w2,w0,w38,w5],[w6,w8,w2,w0,w4,w39],[w6,w8,w2,w0,w4,w71,w5],[w6,w8,w2,w0,w4,w54],[w6,w8,w2,w0,w4,w34],[w6,w8,w2,w0,w53,w5],[w6,w8,w2,w0,w33,w5],[w6,w89,w2,w0,w1,w4,w5],[w6,w80,w2,w0,w1,w122,w5],[w6,w108,w7,w2,w0,w1,w5],[w6,w79,w2,w0,w1,w4,w121],[w6,w165,w2,w0,w1,w4,w5],[w6,w7,w109,w2,w0,w1,w4],[w6,w7,w52,w0,w1,w4,w5],[w6,w7,w55,w0,w1,w4,w5],[w6,w7,w90,w0,w1,w4,w5],[w6,w7,w2,w41,w0,w1,w5],[w6,w7,w2,w0,w42,w1,w4],[w6,w7,w2,w0,w1,w18,w10],[w6,w7,w2,w0,w1,w38,w5],[w6,w7,w2,w0,w1,w156,w5],[w6,w7,w2,w0,w1,w4,w39],[w6,w7,w2,w0,w1,w4,w158],[w6,w7,w2,w0,w1,w4,w211],[w6,w7,w2,w0,w1,w4,w54],[w6,w7,w2,w0,w1,w4,w34],[w6,w7,w2,w0,w1,w4,w157],[w6,w7,w2,w0,w1,w210,w5],[w6,w7,w2,w0,w1,w53,w5],[w6,w7,w2,w0,w1,w33,w5],[w6,w7,w2,w0,w1,w155,w5],[w6,w7,w0,0xf5a0f5a0f5a0f5a0,w4,w5],[w6,w140,w2,w0,w1,w4,w5],[w6,w164,w2,w0,w1,w4,w5],[w6,w163,w2,w0,w1,w4,w5],[w6,w21,w2,w23,w0,w1,w10],[w6,w91,w2,w0,w1,w4,w5],[w6,w167,w2,w0,w1,w4,w5],[w6,w24,w2,w22,w0,w1,w10],[w6,w2,w123,w0,w1,w4,w5],[w6,w2,w124,w0,w1,w4,w5],[w180,0x80a080a080a080a0,w0,w1,w4,w5],[w180,w7,w0,w1,w4,w5],[w180,w2,w0,w1,w18,w4,w5],[w202,w2,w3,w0,w1,w39],[w201,w2,w3,w0,w1,w38],[0x3f3f3f3f3f3f0000,w2,w3,w0,w1,w18],[0x404040404040f0f0,w2,w3,w0,w1,w4,w5],[w187,w2,0xbfbf00000f0f0000,w3,w0,w1,w5],[w187,w2,w3,w0,w1,w4,w12],[w187,w2,w3,w0,w1,w4,w10],[w187,w2,w3,w0,w1,0xffff4040fffff0f0,w5],[w188,w2,0xbfbf0f0f00000000,w3,w0,w1,w4],[w188,w2,w3,w0,w1,w4,0xffffffff4040f0f0],[w188,w2,w3,w0,w1,w11,w5],[w188,w2,w3,w0,w1,w5,w10],[w16,w101,w3,w0,w1,w4,w5],[w16,w28,w49,w3,w0,w1,w5],[w16,w28,w3,w0,w1,w4,w12],[w16,w28,w3,w0,w1,w4,w10],[w16,w28,w3,w0,w1,w65,w5],[w16,w27,w50,w3,w0,w1,w4],[w16,w27,w3,w0,w1,w4,w66],[w16,w27,w3,w0,w1,w11,w5],[w16,w27,w3,w0,w1,w5,w10],[w16,w92,w3,w0,w1,w4,w5],[w16,w72,w3,w0,w1,w4,w12],[w16,w142,w3,w0,w1,w4,w5],[w16,w73,w3,w0,w1,w11,w5],[w16,w141,w3,w0,w1,w4,w5],[w16,w89,w3,w0,w1,w4,w5],[w16,w80,w3,w0,w1,w11,w5],[w16,w182,w3,w0,w1,w4,w5],[w16,w108,w3,w0,w1,w5],[w16,w79,w3,w0,w1,w4,w12],[w16,w7,w3,w0,w1,w4,w54],[w16,w7,w3,w0,w1,w53,w5],[w16,w181,w3,w0,w1,w4,w5],[w16,w109,w3,w0,w1,w4],[w16,w78,w3,w0,w1,w4,w12],[w16,w78,w3,w0,w1,w11,w5],[w16,w78,w3,w0,w1,w10],[w16,w21,w3,w0,w57,w1,w5],[w16,w21,w3,w0,w1,w4,w66],[w16,w21,w3,w0,w1,w34],[w16,w171,w3,w0,w1,w4,w5],[w16,w24,w3,w0,w56,w1,w4],[w16,w24,w3,w0,w1,w33],[w16,w24,w3,w0,w1,w65,w5],[w16,w176,w3,w0,w1,w4,w5],[w16,w49,w3,w0,w1,w5],[w16,w50,w3,w0,w1,w4],[w173,w7,w3,w0,w1,w4,w5],[w178,w7,w3,w0,w1,w4,w5],[0x4444f4f4f4f4f4f4,w2,w3,w0,w1,w4,w5],[0x4f4f4f4f4f4f0000,w2,w3,w0,w1,w4,w5],[0x4f4f4f4f4f4f4444,w2,w3,w0,w1,w4,w5],[0x500050005000f0f0,w2,w3,w0,w1,w4,w5],[w183,w2,0xafff00000f0f0000,w3,w0,w1,w5],[w183,w2,w3,w0,w1,w4,w12],[w183,w2,w3,w0,w1,w4,w10],[w183,w2,w3,w0,w1,0xffff5000fffff0f0,w5],[w184,w2,0xafff0f0f00000000,w3,w0,w1,w4],[w184,w2,w3,w0,w1,w4,0xffffffff5000f0f0],[w184,w2,w3,w0,w1,w11,w5],[w184,w2,w3,w0,w1,w5,w10],[0x50500000f0f00000,w2,w3,w0,w1,w65,w5],[0x50500000ffff0000,w27,w2,w50,w3,w0,w1],[w36,w91,w3,w0,w1,w4,w5],[w101,w8,w3,w0,w1,w4,w5],[w101,w15,w3,w0,w1,w4,w5],[w101,w31,w3,w0,w1,w4,w5],[w101,w2,w61,w3,w0,w1,w5],[w101,w2,w60,w3,w0,w1,w4],[w101,w2,w9,w0,w1,w4,w5],[w28,0x5050ffff00000000,w2,w49,w3,w0,w1],[w28,w189,w2,w3,w0,w1,w4],[w28,w8,w49,w3,w0,w1,w5],[w28,w8,w3,w0,w1,w4,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 650 [0xcb8f261dfc8f1041,0x302e7c11003312e4,0xe8b0cf0d0f2e1003,0x9000b0d0f066f002,0x1e0cbf0eb904eeb9,0xedc994bf990cf401,0xe6b0e9d0f1e04912,0xfc7fd0f111e00b2,0x111e30b2e8b33fd,0xf112e9b76f131f0e,0xeb0b0b1131f19156,0x101e19bf1ebeb14e,0xd0b0b5bf0b0b76f6,0xb31f330e60b02e1,0x31f33001192e7b0e,0x3392e9bc5f31fc9f,0x51dfc8f92eeb3300,0xdf076f0b7f033999,0xdf003e91f8c99451,0xf10cf1b9f10e4861,0x71df3c8f9c0b0b5a,0x1f961df3e81f0038,0x7f0e13971df00118,0x7e10fd0f3af0d0f2,0xd0f440010f10fb8f,0xb21dfd0f55f0d0f,0x70fe9f3e70fd0f,0xe90f031f57f0e31f,0xf11abab90fd61df3,0xe9c3d8f1d0f36fd0,0xf0b0b999c071df3,0x660040f40f18f7e4,0x8c31f0b2f031f31f,0x50f0b0b998c77f3e,0xe1d0fd0f50f38f7e,0x1df01d0f413f0e40,0xa8f681df481df26,0x30fbf581dfebf91f,0xb6b3761df81f0c8f,0xf91f0ebeb87b7b36,0xf0961df81f0861d,0xf0b8f481dffbfb01,0x1df970f0e9fdd970,0x61dfab890f1fcf38,0xe61df281df890f1d,0xf0071df9c9a7f9c9,0xbffb040f018f8040,0x177f8c9371df8c9d,0xfb150f138f5b150f,0x48f301e3a2e398f,0xcf0971df30871df3,0xdfbaf303f02dfab0,0xdfdd76f0d8f30981,0xdd00f71dfab11e71,0x3881e3bc0e3882e3,0xe62280e42283bc0e,0x9237320e82e42280,0xb31940b70b060396,0xe631cf61cf33410,0x91df349c4a91df8c,0x8c39cf81df46344a,0xe486f08f691dfa3,0xc2f7f0af0e91f4cb,0x81f4cb0e4e8f8c29,0xd4f291dfd4ff9f0e,0xecbf81df1ecb2e4,0xf58fd4f0e10f4d4f,0xcbe81dfcbcb2e62c,0xe43cf0e40f6390df,0x4d4f1cd81df1c1c2,0x70f62ecb0e60e50f,0x42e1c0e41bf1cf0e,0xdf428fa91df0e90f,0x237320a1df013d91,0x31940b70b0603969,0x4a40b0bb02df410b,0xe3951df335a1df3,0xb30b7392339a1df,0xa51df69921f69393,0x56f39]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w28,w8,w3,w0,w1,w4,w10],[w28,w8,w3,w0,w1,w65,w5],[w28,w110,w2,w3,w0,w1,w4],[w28,w17,w24,w3,w0,w4,w5],[w28,w17,w3,w0,w4,w5],[w28,w15,w49,w3,w0,w1,w5],[w28,w15,w3,w0,w1,w4,w12],[w28,w15,w3,w0,w1,w4,w10],[w28,w15,w3,w0,w1,w65,w5],[w28,w7,w2,w3,w1,w4,w12],[w28,w7,w2,w3,w1,w65,w5],[w28,w31,w49,w3,w0,w1,w5],[w28,w31,w3,w0,w1,w4,w12],[w28,w31,w3,w0,w1,w4,w10],[w28,w31,w3,w0,w1,w65,w5],[w28,w21,w2,w3,w0,w1,w10],[w28,w2,w49,w60,w3,w0,w1],[w28,w2,w49,w9,w0,w1,w5],[w28,w2,w49,w3,w0,w1,w5],[w28,w2,w49,w3,w0,w1,w34],[w28,w2,w49,w3,w0,w1,w12],[w28,w2,w49,w3,w0,w1,w10],[w28,w2,w60,w3,w0,w1,w65],[w28,w2,w191,w3,w0,w1,w4],[w28,w2,w9,w0,w1,w4,w12],[w28,w2,w9,w0,w1,w4,w10],[w28,w2,w9,w0,w1,w65,w5],[w28,w2,w3,w22,w0,w1,w10],[w28,w2,w3,w0,w56,w1,w4],[w28,w2,w3,w0,w1,w33],[w28,w2,w3,w0,w1,w65,w5],[w28,w2,w3,w0,w1,w65,w12],[0x50505555f0f0f0f0,w2,w3,w0,w56,w1,w4],[0x5050f0f000000000,w2,w3,w0,w1,w4,w66],[w27,w190,w2,w3,w0,w1,w5],[w27,w8,w50,w3,w0,w1,w4],[w27,w8,w3,w0,w1,w4,w66],[w27,w8,w3,w0,w1,w11,w5],[w27,w8,w3,w0,w1,w5,w10],[w27,w111,w2,w3,w0,w1,w5],[w27,w17,w21,w3,w0,w4,w5],[w27,w17,w3,w0,w4,w5],[w27,w15,w50,w3,w0,w1,w4],[w27,w15,w3,w0,w1,w4,w66],[w27,w15,w3,w0,w1,w11,w5],[w27,w15,w3,w0,w1,w5,w10],[w27,w7,w2,w3,w1,w4,w66],[w27,w7,w2,w3,w1,w11,w5],[w27,w31,w50,w3,w0,w1,w4],[w27,w31,w3,w0,w1,w4,w66],[w27,w31,w3,w0,w1,w11,w5],[w27,w31,w3,w0,w1,w5,w10],[w27,w24,w2,w3,w0,w1,w10],[w27,w2,w61,w50,w3,w0,w1],[w27,w2,w61,w3,w0,w1,w66],[w27,w2,w50,w9,w0,w1,w4],[w27,w2,w50,w3,w0,w1,w4],[w27,w2,w50,w3,w0,w1,w33],[w27,w2,w50,w3,w0,w1,w11],[w27,w2,w50,w3,w0,w1,w10],[w27,w2,w192,w3,w0,w1,w5],[w27,w2,w9,w0,w1,w4,w66],[w27,w2,w9,w0,w1,w11,w5],[w27,w2,w9,w0,w1,w5,w10],[w27,w2,w3,w23,w0,w1,w10],[w27,w2,w3,w0,w57,w1,w5],[w27,w2,w3,w0,w1,w4,w66],[w27,w2,w3,w0,w1,w11,w66],[w27,w2,w3,w0,w1,w34],[0x5050f0f05555f0f0,w2,w3,w0,w57,w1,w5],[w92,w15,w3,w0,w1,w4,w5],[w92,w2,w3,w0,w1,w4,w12],[w92,w2,w3,w0,w1,w11,w5],[w92,w2,w3,w0,w1,w10],[w190,w2,w3,w0,w1,w5],[w189,w2,w3,w0,w1,w4],[w8,w89,w3,w0,w1,w4,w5],[w8,w80,w3,w0,w1,w122,w5],[w8,w108,w7,w3,w0,w1,w5],[w8,w79,w3,w0,w1,w4,w121],[w8,w165,w3,w0,w1,w4,w5],[w8,w7,w109,w3,w0,w1,w4],[w8,w7,w3,w41,w0,w1,w5],[w8,w7,w3,w0,w42,w1,w4],[w8,w7,w3,w0,w1,w18,w10],[w8,w7,w3,w0,w1,w38,w5],[w8,w7,w3,w0,w1,w156,w5],[w8,w7,w3,w0,w1,w4,w39],[w8,w7,w3,w0,w1,w4,w158],[w8,w7,w3,w0,w1,w4,w211],[w8,w7,w3,w0,w1,w4,w54],[w8,w7,w3,w0,w1,w4,w34],[w8,w7,w3,w0,w1,w4,w157],[w8,w7,w3,w0,w1,w210,w5],[w8,w7,w3,w0,w1,w53,w5],[w8,w7,w3,w0,w1,w33,w5],[w8,w7,w3,w0,w1,w155,w5],[w8,w140,w3,w0,w1,w4,w5],[w8,w164,w3,w0,w1,w4,w5],[w8,w163,w3,w0,w1,w4,w5],[w8,w21,w3,w23,w0,w1,w10],[w8,w91,w3,w0,w1,w4,w5],[w8,w167,w3,w0,w1,w4,w5],[w8,w24,w3,w22,w0,w1,w10],[w8,w123,w3,w0,w1,w4,w5],[w8,w124,w3,w0,w1,w4,w5],[0x55005500f5a0f5a0,w7,w3,w0,w1,w4,w5],[w172,w7,w3,w0,w1,w4,w5],[0x5500f5a05500f5a0,w7,w3,w0,w1,w4,w5],[w177,w7,w3,w0,w1,w4,w5],[0x5500f5f0f5f0f5f0,w2,w3,w0,w1,w4,w5],[w72,w17,w3,w0,w4,w5],[w72,w15,w3,w0,w1,w4,w12],[w142,w15,w3,w0,w1,w4,w5],[w142,w21,w2,w3,w0,w1,w5],[w142,w2,w3,w22,w0,w1,w5],[w142,w2,w3,w0,w1,w4,w12],[w174,0xaaaa00000f0f0000,w24,w2,w3,w0,w1],[w174,w24,w2,w3,w0,w1,0xffff5555fffff0f0],[w174,w2,w3,w0,w81,w1,w4],[w174,w2,w3,w0,w1,w4,w204],[0x55555555ffff0000,w2,w3,w0,w81,w1,w4],[w179,w21,0xaaaa0f0f00000000,w2,w3,w0,w1],[w179,w21,w2,w3,w0,w1,0xffffffff5555f0f0],[w179,w2,w3,w0,w82,w1,w5],[w179,w2,w3,w0,w1,w5,w206],[w194,w2,w3,w0,w1,w5],[w73,w17,w3,w0,w4,w5],[w73,w15,w3,w0,w1,w11,w5],[w141,w15,w3,w0,w1,w4,w5],[w141,w24,w2,w3,w0,w1,w4],[w141,w2,w3,w23,w0,w1,w4],[w141,w2,w3,w0,w1,w11,w5],[0x5555ffff55550000,w2,w3,w0,w82,w1,w5],[w193,w2,w3,w0,w1,w4],[0x5a5a00005a5a0000,w93,w3,w0,w1,w4,w5],[0x5a5a5a5a00000000,w93,w3,w0,w1,w4,w5],[w93,w69,w3,w0,w1,w4,w5],[w93,w68,w3,w0,w1,w4,w5],[w93,w80,w3,w0,w1,w4,w5],[w93,w79,w3,w0,w1,w4,w5],[w93,0xa5a50000a5a50000,w3,w0,w1,w4,w5],[w93,0xa5a5a5a500000000,w3,w0,w1,w4,w5],[w93,w3,w0,w1,w18,w4,w5],[0x5a5a5a5afafafafa,w7,w3,w0,w1,w4,w5],[0x5a5afafa5a5afafa,w7,w3,w0,w1,w4,w5],[0x5f0f5f0f5f0f0000,w2,w3,w0,w1,w4,w5],[0x5f0f5f0f5f0f5500,w2,w3,w0,w1,w4,w5],[w69,w17,w3,w0,w4,w5],[w69,w2,w3,w0,w1,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 461 [0xdd1df8bf0b09bf60,0xb8f1df4321fcd1df,0x4ad0e7b44ad9b9b2,0x1df6aa1dfda1df64,0xf8f4ad3e7bf8f6af,0x670fe7f4cf4121df,0xdf1dfaa1df6df1df,0x1df8c684cf66f8f3,0x600b0cb039cb92da,0x696692692690b90b,0xdf600b06039621f6,0xdf21f21f1e591551,0xdfea1df0bf21ffa1,0x990b90b01e155d81,0xbbf40b0ba0fa02df,0xcbf4166f0b3abf19,0xb63a0f2e1df3e1df,0x665b0df53f1df8b8,0xb5cf0e65b0df0e6b,0xf40b1df1b1df40e6,0xcf65b0df0e6bbf1d,0x90fd3f3b1df6eaf5,0xf49c5b0b1df46cf4,0x1df445cf6cf31b1d,0x11c10b319ab0b73b,0xb740b740b9490b4,0x410b3194a0f40b44,0xe2b0b9190b06af40,0xfa0f5b1dfa0fa0f1,0x2b2be81df4b1df0b,0x1df6b1df4630b1e0,0x1e5a0f0b0a0f197b,0xbfa0f8b1dfa0fa0f,0x1e055f81df7b1df0,0xdfa0fd21dfa0fa0f,0x91df9b1df0b0be21,0xb1df990ba0f1e0b0,0x1df921f1e9191dfa,0xffbfebf5a8f7cf26,0x1df861df761df5c8,0xcfe9fddb8f7cf096,0xa7fe61dfd61dfabf,0xfdbf018f09c071df,0x8f138f18c77f371d,0xf0971df871df48f9,0xf0d8f46fbaf0ab0c,0x1df0abe71df1dd76,0x34181df081dfddf7,0xde1df61d1d2c1df3,0xdfe3f662e1d332e6,0xc1df9c40e62bf3c1,0xb90b30b225c1df33,0x291df6c1df0b0b90,0x4dcdc0b7c1df1e0b,0xedc0e4330e48e1df,0x4423f4faf8c1df41,0x79c1df38c1df8c46,0x1e9f9fac1df99399,0x6fc1df7bb39bc1df,0xc1df764ec1df2bb3,0x13324646cc1df24d,0xdf42e61e7c2d1df0,0x225664f662e7cee1,0xeab1eacccc5ab]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w69,w2,w3,w0,w1,w158],[w215,w2,w3,w0,w1,w4],[w68,w17,w3,w0,w4,w5],[w68,w2,w3,w0,w1,w38],[w68,w2,w3,w0,w1,w156],[w89,w15,w3,w0,w1,w4,w5],[w89,w31,w3,w0,w1,w4,w5],[w89,w2,w9,w0,w1,w4,w5],[w89,w2,w3,w22,w0,w1,w5],[w89,w2,w3,w23,w0,w1,w4],[w89,w2,w3,w0,w1,w18],[0x5f5f5f5fa0a0a0a0,w2,w3,w0,w1,w4],[w110,w7,w2,w3,w0,w1,w4],[w110,w2,w3,w0,w1,w4],[0x5f5f5f5fffff0000,w2,w3,w0,w1,w4],[0x5f5fa0a05f5fa0a0,w2,w3,w0,w1,w5],[w111,w7,w2,w3,w0,w1,w5],[w111,w2,w3,w0,w1,w5],[w217,w2,w3,w0,w1,w5],[0x5f5fffff5f5f0000,w2,w3,w0,w1,w5],[w17,w80,w3,w0,w4,w5],[w17,w79,w3,w0,w4,w5],[w17,w7,w3,w0,w4,w11,w5],[w17,w7,w3,w0,w4,w5,w12],[w17,w7,w3,w0,w4,w5,w10],[w17,w63,w3,w0,w4,w5],[w17,w64,w3,w0,w4,w5],[w17,w78,w3,w0,w4,w5],[w17,w21,w3,w0,w82,w4,w5],[w17,w21,w3,w0,w4,w5,w12],[w17,w21,w3,w0,w11,w5],[w17,w21,w3,w0,w5,w10],[w17,w106,w3,w0,w4,w5],[w17,w52,w3,w0,w4,w5],[w17,w86,w3,w0,w4,w5],[w17,w24,w3,w0,w81,w4,w5],[w17,w24,w3,w0,w4,w11,w5],[w17,w24,w3,w0,w4,w12],[w17,w24,w3,w0,w4,w10],[w17,w107,w3,w0,w4,w5],[w17,w55,w3,w0,w4,w5],[w17,w85,w3,w0,w4,w5],[w17,w90,w3,w0,w4,w5],[w17,w2,w3,w22,w0,w11,w5],[w17,w2,w3,w22,w0,w5,w10],[w17,w2,w3,w83,w0,w4,w5],[w17,w2,w3,w41,w0,w5],[w17,w2,w3,w23,w0,w4,w12],[w17,w2,w3,w23,w0,w4,w10],[w17,w2,w3,w84,w0,w4,w5],[w17,w2,w3,w76,w0,w4,w5],[w17,w2,w3,w0,w57,w4,w5],[w17,w2,w3,w0,w42,w4],[w17,w2,w3,w0,w56,w4,w5],[w17,w2,w3,w0,w18,w4,w12],[w17,w2,w3,w0,w18,w11,w5],[w17,w2,w3,w0,w18,w10],[w17,w2,w3,w0,w38,w5],[w17,w2,w3,w0,w4,w39],[w17,w2,w3,w0,w4,w71,w5],[w17,w2,w3,w0,w4,w54],[w17,w2,w3,w0,w4,w34],[w17,w2,w3,w0,w53,w5],[w17,w2,w3,w0,w33,w5],[w15,w80,w3,w0,w1,w11,w5],[w15,w182,w3,w0,w1,w4,w5],[w15,w108,w3,w0,w1,w5],[w15,w79,w3,w0,w1,w4,w12],[w15,w7,w3,w0,w1,w4,w54],[w15,w7,w3,w0,w1,w53,w5],[w15,w181,w3,w0,w1,w4,w5],[w15,w109,w3,w0,w1,w4],[w15,w78,w3,w0,w1,w4,w12],[w15,w78,w3,w0,w1,w11,w5],[w15,w78,w3,w0,w1,w10],[w15,w21,w3,w0,w57,w1,w5],[w15,w21,w3,w0,w1,w4,w66],[w15,w21,w3,w0,w1,w34],[w15,w171,w3,w0,w1,w4,w5],[w15,w24,w3,w0,w56,w1,w4],[w15,w24,w3,w0,w1,w33],[w15,w24,w3,w0,w1,w65,w5],[w15,w176,w3,w0,w1,w4,w5],[w15,w49,w3,w0,w1,w5],[w15,w50,w3,w0,w1,w4],[w40,w52,w0,w1,w4,w5],[w40,w55,w0,w1,w4,w5],[w40,w90,w0,w1,w4,w5],[w40,w2,w22,w0,w1,w11,w5],[w40,w2,w22,w0,w1,w5,w10],[w40,w2,w83,w0,w1,w4,w5],[w40,w2,w41,w0,w1,w5],[w40,w2,w23,w0,w1,w4,w12],[w40,w2,w23,w0,w1,w4,w10],[w40,w2,w84,w0,w1,w4,w5],[w40,w2,w76,w0,w1,w4,w5],[w40,w2,w0,w57,w1,w4,w5],[w40,w2,w0,w42,w1,w4],[w40,w2,w0,w56,w1,w4,w5],[w40,w2,w0,w1,w18,w4,w12],[w40,w2,w0,w1,w18,w11,w5],[w40,w2,w0,w1,w18,w10],[w40,w2,w0,w1,w38,w5],[w40,w2,w0,w1,w4,w39],[w40,w2,w0,w1,w4,w71,w5],[w40,w2,w0,w1,w4,w54],[w40,w2,w0,w1,w4,w34],[w40,w2,w0,w1,w53,w5],[w40,w2,w0,w1,w33,w5],[0x8c8c8c8c8c8ccccc,w2,w76,w0,w1,w4,w5],[0xa0a00000aaaaaaaa,w2,w3,w0,w1,w11,w5],[0xa0a00000f0f00000,w2,w3,w0,w1,0xffffa0a0fffff0f0,w5],[w182,w2,w3,w0,w1,w11,w5],[w108,w7,w3,w0,w51,w1,w5],[w7,w109,w3,w0,w51,w1,w4],[w7,w31,w3,w0,w1,w4,w54],[w7,w31,w3,w0,w1,w53,w5],[w7,w2,w9,w0,w1,w4,w54],[w7,w2,w9,w0,w1,w53,w5],[w7,0xaaffaaffaaff0000,w3,w0,w1,w4,w5],[w7,0xbbbbbbbbbbbb0000,w3,w0,w1,w4,w5],[w7,w43,w0,w116,w4,w5],[w7,w3,w0,0xf5a05500f5a05500,w1,w4,w5],[w7,w3,w0,0xf5a0f5a055005500,w1,w4,w5],[w63,w43,w0,w1,w4,w5],[w63,w3,w0,w48,w4,w5],[0xa0a0aaaa0000aaaa,w2,w3,w0,w1,w4,w12],[w64,w43,w0,w1,w4,w5],[w64,w3,w0,w48,w4,w5],[0xa0a0f0f000000000,w2,w3,w0,w1,w4,0xffffffffa0a0f0f0],[w181,w2,w3,w0,w1,w4,w12],[0xa0f00000a0f00000,w2,w3,w0,w1,0xffffa0f0ffffa0f0,w5],[0xa0f00000ffff0000,w46,w2,w3,w0,w1,w5],[0xa0f0a0f000000000,w2,w3,w0,w1,w4,0xffffffffa0f0a0f0],[0xa0f0a0f0a0f00000,w2,w3,w0,w1,w4,w5],[w46,0xa0f0ffff00000000,w2,w3,w0,w1,w4],[w46,w52,w3,w0,w1,w4,w5],[w46,w55,w3,w0,w1,w4,w5],[w46,w90,w3,w0,w1,w4,w5],[w46,w2,w3,w41,w0,w1,w5],[w46,w2,w3,w76,w1,w4,w5],[w46,w2,w3,w0,w42,w1,w4],[w46,w2,w3,w0,w1,w18,w10],[w46,w2,w3,w0,w1,w38,w5],[w46,w2,w3,w0,w1,0xffff00005f0f0000,w5],[w46,w2,w3,w0,w1,w4,w39],[w46,w2,w3,w0,w1,w4,0xffff5f0f00000000],[w46,w2,w3,w0,w1,w4,0xffffffff0000a0f0],[w46,w2,w3,w0,w1,w4,w54],[w46,w2,w3,w0,w1,w4,w34]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 808 [0x281dfa5589f52b22,0x5511491df7d1df11,0xdf60e41e4c0bab11,0x4f1f441e4c0e49e1,0x1edb2d2d2b4d222b,0x2b2b89f2b5770edd,0x1a015509f381dfa,0x589f59d1df225105,0xa481df0ea7cfaa0e,0xed1df581df0ea94f,0xdb3e10af1afbd1df,0xa2b2b0b2b115510e,0xf1e1df4e1df681df,0xe1df3e0691df0e1d,0xdd002b2b00791df6,0xe3d9500ea00ea009,0x619f63d40e66b552,0xc40e2b7b442efc55,0x8b619f2b2b429f4f,0x3a09f2b2b59b429f,0x44c40e2b3552e4c5,0xd67c40e2b3552e7c,0x46b1df445d5d1e45,0x46496f639f45d466,0xf8b8b666b6b44a6f,0xe8b0eecf9c1df596,0xf6b5cf19fdb0df2,0xdb0df8b8c1df39f2,0xdf554eebecfecf66,0xaaeb40e5a6f553b1,0xcff21dfecfecf5eb,0xc44334552edcecfe,0xb552e6b442b20f4d,0xb552b20fa6b440e6,0xb7ba8b440e3552e8,0x5c1df439f9b9b447,0x9fbb0df2e9b0e74f,0xf7b3c1df96ff8f2,0x74f74f44bb0df9b8,0xf2b2b4cf2b2b4eeb,0xbebdbdbeb60e2ba6,0xf74f031df74f74f2,0x61d330e6552e1d74,0x2b7b552e7b66580f,0x9b2b2b580fa7b30e,0xeeba9b30e2b3552e,0xfaeb0e359a1df552,0xb2b5e41dfed0df19,0xc4d0df4335651df2,0xf0e40e2b3e3a0df8,0x1dfcd0df29f43a0d,0xdf43357af552b14,0xf2f1df3543359c5d,0xe453e4a0df4ad0d,0xf6f1df3544a0df66,0x9f20fa9f96f48d0d,0x455e10f20f801df3,0xf4410f4544a6f0e,0xf4131df20f72f41,0xf62b0e62b3e70f2,0xf680f321df80f67,0x20f490f0e45453e9,0xf3e9c35420f911df,0xf80f20f20f9cbe1d,0xe62b5e40fc2f9c80,0x6640f62b664f1df0,0xf3e8c80f684f640f,0xf80f20f20f8cce1d,0x45455e50f73f8c80,0x450f4450f443bf0e,0xf0e1df19f20f485f,0xf2e486f8e1dfdd0d,0xfb6f4491f9e1dfb6,0xbe1df2bd0df1af29,0xfde1df8cce1df29c,0x81fee1dfb6f2e4e8,0xe4fac1df96fb6f44,0xf4e4e4f6c1df39f,0xe47b1df4410fa6f1,0xe4f410f4410fe4f0,0x9d0df2f1df78fe4f,0x1df40f4e63f1df5b,0xdf64b1df6640f4f,0xdf40f640f6640f49,0x4e47d0df6f1df5f1,0xea1df4450f3bf50f,0xdf6d0df4450fe4f4,0xf1df8f1df850f6d0,0xf66af1df70f2e69,0x421dfdf1df70f667,0x90f44bf1df90f2e4,0x1f6badaf6cf90f44,0xdbdba51f7b0eadbb,0x8c751df4f41dfeba,0x9ca41df4241dfcb4,0x4af51f011df4cb44,0x1ff6f44a0ecb451f,0x7f51fcb651f46bf5,0x1fd7fb1f1c4651f6,0x5f66db1ecb9c9c4b,0x1e4a1c48c8c51f63,0xdf4dfd1dfb1f404f,0xe38c9c22dc1dfcc1,0x8433881df781df80,0xd1df8a3386338a33,0xb033d1df4d1dfab5,0xf74d768f2d1df4b4,0x200d1df2ab21d1d]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w46,w2,w3,w0,w1,w4,0xffffffff5f0f0000],[w46,w2,w3,w0,w1,0xffff0000ffffa0f0,w5],[w46,w2,w3,w0,w1,w53,w5],[w46,w2,w3,w0,w1,w33,w5],[w46,w2,w3,w0,w1,0xffff5f0fffff0000,w5],[0xa0f0a0f0aaffa0f0,w2,w3,w0,w1,w4,w5],[0xa0f0aaffa0f0a0f0,w2,w3,w0,w1,w4,w5],[w78,w2,w3,w0,w1,w11,w12],[w21,w85,w3,w0,w1,w11,w5],[w21,w2,w50,w3,w0,w1,w11],[w21,w2,w192,w3,w0,w1,w5],[w21,w2,w3,w0,w1,w241,w5],[w21,w2,w3,w0,w1,w11,w66],[w21,0xbbbbbbbbb0b0b0b0,w3,w0,w1,w4,w5],[w171,w2,w3,w0,w1,w11,w5],[w91,w2,w3,w0,w1,w4,w12],[w91,w2,w3,w0,w1,w11,w5],[w91,w2,w3,w0,w1,w10],[w52,w2,w3,w0,w57,w1,w5],[w52,w2,w3,w0,w1,w4,w66],[w52,w2,w3,w0,w1,w34],[w52,w37,w3,w0,w1,w4,w5],[w86,w24,w3,w0,w1,w4,w12],[w86,w43,w0,w1,w4,w5],[w86,w3,w0,w48,w4,w5],[0xaaaaa0a0fffff0f0,w2,w3,w22,w0,w1,w5],[w24,w2,w49,w3,w0,w1,w12],[w24,w2,w191,w3,w0,w1,w4],[w24,w2,w3,w0,w1,w4,w239],[w24,w2,w3,w0,w1,w65,w12],[w24,0xbbbbb0b0bbbbb0b0,w3,w0,w1,w4,w5],[w55,w2,w3,w0,w56,w1,w4],[w55,w2,w3,w0,w1,w33],[w55,w2,w3,w0,w1,w65,w5],[w55,w37,w3,w0,w1,w4,w5],[w85,w43,w0,w1,w4,w5],[w85,w3,w0,w48,w4,w5],[w90,w37,w3,w0,w1,w4,w5],[w2,w176,w3,w0,w1,w4,w12],[w2,0xaaaaffffa0a0f0f0,w3,w23,w0,w1,w4],[w2,w133,w3,w23,w0,w1,w10],[w2,0xaaffa0f0a0f0a0f0,w3,w0,w1,w4,w5],[w2,w132,w3,w22,w0,w1,w10],[w2,w49,w60,w3,w0,w1],[w2,w49,w3,w0,w81,w1,w5],[w2,w49,w3,w0,w1,w65,w5],[w2,w49,w3,w0,w1,w12],[w2,w61,w50,w3,w0,w1],[w2,w61,w192,w3,w0,w1,w5],[w2,w61,w3,w23,w0,w1,0xffffffffafaf0000],[w2,w61,w3,w23,w0,w1,w12],[w2,w61,w3,w23,w0,w1,w10],[w2,w61,w3,0xf0f0f0f0a0a00000,w0,w1,w5],[w2,w61,w3,w76,w0,w1,w5],[w2,w61,w3,w0,w1,w39],[w2,w61,w3,w0,w1,0xfffff0f0afaf0000,w5],[w2,w61,w3,w0,w1,w54],[w2,w61,w3,w0,w1,w66],[w2,0xafaf0000afafa0a0,w3,w0,w1,w5],[w2,0xafaf0000fffff0f0,w3,w0,w1,w5],[w2,w50,w3,w0,w82,w1,w4],[w2,w50,w3,w0,w1,w4,w66],[w2,w50,w3,w0,w1,w11],[w2,w123,w3,w0,w1,w11,w5],[w2,w192,w3,w0,w1,w5],[w2,w124,w3,w0,w1,w4,w12],[w2,w60,w191,w3,w0,w1,w4],[w2,w60,w3,w22,w0,w1,0xffffafafffff0000],[w2,w60,w3,w22,w0,w1,w11],[w2,w60,w3,w22,w0,w1,w10],[w2,w60,w3,0xf0f0a0a0f0f00000,w0,w1,w4],[w2,w60,w3,w76,w0,w1,w4],[w2,w60,w3,w0,w1,w38],[w2,w60,w3,w0,w1,w4,0xffffafaff0f00000],[w2,w60,w3,w0,w1,w53],[w2,w60,w3,w0,w1,w65],[w2,0xafafafaf0000a0a0,w3,w0,w1,w4],[w2,w191,w3,w0,w1,w4],[w2,w154,w3,w22,w0,w1,w5],[w2,w154,w3,w23,w0,w1,w4],[w2,w154,w3,w0,w1,w18],[w2,0xafafffff0000f0f0,w3,w0,w1,w4],[w2,0xafff0f0faaff0000,w3,w0,w1,w4,w5],[w2,0xafffaaff0f0f0000,w3,w0,w1,w4,w5],[w2,w246,w37,w3,w1,w11,w5],[w2,w246,w3,w0,w1,0xffffb0b0ffffb0b0,w5],[w2,0xb0b00000ffff0000,w37,w3,w0,w1,w5],[w2,w245,w37,w3,w1,w4,w12],[w2,w245,w3,w0,w1,w4,0xffffffffb0b0b0b0],[w2,0xb0b0b0b0b0b00000,w3,w0,w1,w4,w5],[w2,w37,0xb0b0ffff00000000,w3,w0,w1,w4],[w2,w37,w3,w22,w1,w11,w5],[w2,w37,w3,w83,w1,w4,w5],[w2,w37,w3,w41,w0,w1,w5],[w2,w37,w3,w23,w1,w4,w12],[w2,w37,w3,w84,w1,w4,w5],[w2,w37,w3,w0,w42,w1,w4],[w2,w37,w3,w0,w1,w18,w10],[w2,w37,w3,w0,w1,w38,w5],[w2,w37,w3,w0,w1,0xffff00004f4f0000,w5],[w2,w37,w3,w0,w1,w4,w39],[w2,w37,w3,w0,w1,w4,0xffff4f4f00000000],[w2,w37,w3,w0,w1,w4,0xffffffff0000b0b0],[w2,w37,w3,w0,w1,w4,w54],[w2,w37,w3,w0,w1,w4,w34],[w2,w37,w3,w0,w1,w4,0xffffffff4f4f0000],[w2,w37,w3,w0,w1,0xffff0000ffffb0b0,w5],[w2,w37,w3,w0,w1,w53,w5],[w2,w37,w3,w0,w1,w33,w5],[w2,w37,w3,w0,w1,0xffff4f4fffff0000,w5],[w2,w37,w3,w57,w1,w4,w5],[w2,w37,w3,w56,w1,w4,w5],[w2,w37,w3,w1,w18,w4,w12],[w2,w37,w3,w1,w18,w11,w5],[w2,w37,w3,w1,w4,w71,w5],[w2,w37,w3,w1,w4,w54],[w2,w37,w3,w1,w53,w5],[w2,0xb0b0b0b0bbbbb0b0,w3,w0,w1,w4,w5],[w2,0xb0b0bbbbb0b0b0b0,w3,w0,w1,w4,w5],[w2,w139,w3,w23,w0,w1,w10],[w2,0xbbbbb0b0b0b0b0b0,w3,w0,w1,w4,w5],[w2,w138,w3,w22,w0,w1,w10],[w2,0xbfbf0f0fbbbb0000,w3,w0,w1,w4,w5],[w2,0xbfbfbbbb0f0f0000,w3,w0,w1,w4,w5],[w2,w43,w41,w0,w1,w5],[w2,w43,w0,w42,w1,w4],[w2,w43,w0,w170,w1,w5],[w2,w43,w0,w175,w1,w4],[w2,w43,w0,w1,w18,w10],[w2,w43,w0,w1,w38,w5],[w2,w43,w0,w1,w4,w39],[w2,w43,w0,w1,w4,w54],[w2,w43,w0,w1,w4,w186],[w2,w43,w0,w1,w4,w34],[w2,w43,w0,w1,w53,w5],[w2,w43,w0,w1,w185,w5],[w2,w43,w0,w1,w33,w5],[w2,0xc4c4c4c4cececece,w0,w1,w4,w5],[w2,0xc4c4cecec4c4cece,w0,w1,w4,w5],[w2,w9,w25,w22,w0,w11,w5],[w2,w9,w25,w22,w0,w5,w10],[w2,w9,w25,w22,w11,w5],[w2,w9,w25,w83,w0,w4,w5],[w2,w9,w25,w83,w4,w5],[w2,w9,w25,w41,w0,w5],[w2,w9,w25,w23,w0,w4,w12],[w2,w9,w25,w23,w0,w4,w10],[w2,w9,w25,w23,w4,w12],[w2,w9,w25,w84,w0,w4,w5],[w2,w9,w25,w84,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 379 [0x1df7c1df4b1714b0,0xdf790df04dab49bc,0xa790df0e502e50a0,0x81dfa46fa5a1df0e,0xb0022731df790df9,0xb6a1df0edb790df2,0xd1fa81dfdbdb1dfd,0x51ab4d628a338a33,0xa1df0ea0a0df510e,0x32fb81dfaeb1dfa7,0x64d0ab078a338a33,0x69294d0edd91ecb6,0x44d4d3e91cfdf1df,0xabab40eab0b1e1c4,0xbab44ab0341dfab0,0x9e8c9e9cab0e422a,0xa91df6cf40b70bab,0x50fa0f0babab3e0b,0x1f9a0f1c1c4ab43e,0xd0051df4d14d4d62,0x8ccb0e622cbcb664,0xb64d63e40f3e9c9e,0xe10f47742221fcbc,0x2fcbcb4465f44223,0x1df4d00ab113e9ca,0x399f2a1df3a1df4a,0xf0a1df4b4b09c38c,0x91df732f4d7d1fa5,0xe91df2d1fab232ff,0x4b17117f4b020d1f,0x1fa01dfd1f37f07f,0x14d0ab08c8c9c9cd,0x2842284224d00ab1,0x42e80e4228422842,0x41e840e21e5b6772,0xe62286229c9c80e2,0x4228c8c80e22e5b0,0x9af01e32e80e4228,0x1f001e08f099caf0,0x86f9c1fc1f990b0c,0xe1003e890df1e95e,0xf7f10b0b8af0d5f0,0x1f0b61f61f19111e,0x1e0b5ee8f0b61f6]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w2,w9,w25,w76,w0,w4,w5],[w2,w9,w25,w0,w57,w4,w5],[w2,w9,w25,w0,w42,w4],[w2,w9,w25,w0,w56,w4,w5],[w2,w9,w25,w0,w18,w4,w12],[w2,w9,w25,w0,w18,w11,w5],[w2,w9,w25,w0,w18,w10],[w2,w9,w25,w0,w38,w5],[w2,w9,w25,w0,w4,w39],[w2,w9,w25,w0,w4,w71,w5],[w2,w9,w25,w0,w4,w54],[w2,w9,w25,w0,w4,w34],[w2,w9,w25,w0,w53,w5],[w2,w9,w25,w0,w33,w5],[w2,w9,w25,w57,w4,w5],[w2,w9,w25,w56,w4,w5],[w2,w9,w22,w23,w0,w1,w10],[w2,w9,w0,0xf5f5f5f5f5f50000,w1,w4,w5],[w2,w9,w0,w233,w1,w4,w5],[w2,w9,w0,0xff00f000f000f000,w4,w71,w5],[w2,w9,w0,w1,w18,w11,w12],[w2,w9,w0,w1,w4,w239,w5],[w2,w9,w0,w1,w4,w241,w5],[w2,w3,w41,w0,w48,w5],[w2,w3,w209,w0,w1,w18,w10],[w2,w3,w209,w0,w1,w38,w5],[w2,w3,w209,w0,w1,w4,w39],[w2,w3,w120,w0,w1,w38,w5],[w2,w3,w169,w0,w1,w4,w12],[w2,w3,w169,w0,w1,w11,w5],[w2,w3,w169,w0,w1,w10],[w2,w3,w96,w0,w1,w34],[w2,w3,0xf0f05050ffff5050,w0,w1,w5],[w2,w3,w119,w0,w1,w4,w39],[w2,w3,w98,w0,w1,w33],[w2,w3,w0,w57,w1,w39],[w2,w3,w0,w42,w48,w4],[w2,w3,w0,0xf0f0ffff50505050,w1,w4],[w2,w3,w0,w56,w1,w38],[w2,w3,w0,0xf0f0fffffffff0f0,w1,w18],[w2,w3,w0,w48,w170,w5],[w2,w3,w0,w48,w175,w4],[w2,w3,w0,w48,w18,w10],[w2,w3,w0,w48,w38,w5],[w2,w3,w0,w48,w4,w39],[w2,w3,w0,w48,w4,w54],[w2,w3,w0,w48,w4,w186],[w2,w3,w0,w48,w4,w34],[w2,w3,w0,w48,w53,w5],[w2,w3,w0,w48,w185,w5],[w2,w3,w0,w48,w33,w5],[w2,w3,w0,0xf5f50a0af5f50a0a,w1,w5],[w2,w3,w0,0xf5f5f5f50a0a0a0a,w1,w4],[w2,w3,w0,w1,w18,w44],[w2,w3,w0,w1,w38,w39],[w2,w3,w0,w1,w38,w44],[w2,w3,w0,w1,w4,0xffff0f0f50500000],[w2,w3,w0,w1,w4,0xffff5f5f50505050],[w2,w3,w0,w1,0xffff0a0a0a0a0a0a,w10],[w2,w3,w0,w1,w185,w134],[w2,w3,w0,w1,w135,w186],[w2,w3,w0,w1,0xffff0c0c0c0c0c0c,w10],[w2,w3,w0,w1,0xffff0f000f000f00,w10],[w2,w3,w0,w1,w39,w44],[w2,w3,w0,w1,w44],[w2,w3,w0,w1,w238,w10],[w2,w3,w0,w1,0xffff50500f0f0000,w5],[w2,w3,w0,w1,w237,w10],[w2,w3,w0,w1,0xffff50505f5f5050,w5],[w2,w3,w0,w1,w236,w10],[w2,w3,w0,0xff0af500ff0af500,w4,w5],[w2,w3,w0,0xff0aff0af500f500,w4,w5],[w2,w3,w102,w1,w4,w54],[w2,w3,w102,w1,w53,w5],[w2,0xcecec4c4cecec4c4,w0,w1,w4,w5],[w2,0xcecececec4c4c4c4,w0,w1,w4,w5],[w2,w94,w0,w170,w1,w5],[w2,w94,w0,w175,w1,w4],[w2,w94,w0,w1,w4,w186],[w2,w94,w0,w1,w185,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 308) (nx := stop_x_5) (decHints stop_P 457 [0x113e2a0df00b00,0xb0061f47f9110911,0xf03e10f061f97f0,0xf07bf61f22f010f1,0xf70f70f3e990df61,0x3ea90df061fd9f61,0x1c1faafc1f90f90f,0x40f00b0b0e94e9c0,0x94e8c61f043f003e,0x3f113e50f10b0b0e,0xe0b003e2cf0c1f15,0xbdd00e9113e3cf10,0xdf290dfc4f003aa,0xdf290df0abab129,0x4bc41df2008a2229,0x50e24b7214b2704b,0x44001a0df2b1a0df,0xbcb0e41a0df1a0df,0xf1a0df1a0df0e45c,0x84260e80e600c31d,0xb82740e5b2e40e7,0x82948a223e0b220b,0x3e92299823e92299,0x2e80ea228a228a22,0xe8a0e21e5bdb7725,0x2b228a229c9c2251,0xc8c221e740f40f2b,0xa8a2e80ea228a228,0xfbfb81eab4b4bab8,0xbab22eab0e24b2ab,0xb4b4bab21ecc1e2a,0xb1e2d2abfbfb81ea,0xbfb0e47fbfb422ea,0x4e80eafbfbd11dff,0x21e0554e80e48a8a,0xbfb81edd4b4b4d1e,0x16f22edd1ecc2abf,0xb4fa4f8824ff5f88,0x4b4b602df06fabab,0xb82af26f1e84c1df,0x2ab287f1efbe5f8a,0xab4b4b8cfcccc2ab,0xf4b4bcbcb44a0e40,0x662fbfb64b4bd31d,0xdf4b5cbcb44b4b00,0x21dffbfb61e4be31,0xb4004b4b1e0fbfb7,0x998a4b4bf31df4b4,0x8c8c20e9c1e29c9c,0xa8a8a1e320e8c1e2,0x8a8]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ (stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)))))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1130 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[0xa0a0a0a,w2,w43,w0,w1,w4,w5],[0xa0a0a0a,w2,w3,w0,w48,w4,w5],[0xa0a0a0a,w2,w3,w0,w103,w1,w4],[0xa0a0a0a,w2,w3,w0,w116,w4,w5],[0xa0a0a0a,w2,w94,w0,w1,w4,w5],[0x5050f0f0,w27,w2,w3,w0,w1,w4,w5],[w136,w6,w7,w2,w0,w1,w4,w5],[w136,w8,w7,w3,w0,w1,w4,w5],[w136,w68,w2,w3,w0,w1,w4],[0xa0a0f0f0,w115,w2,w3,w0,w1,w4,w5],[0xa0f0a0f0,w46,w2,w3,w0,w1,w4,w5],[w47,w19,w13,w2,w3,w0,w1,w4],[w47,w19,w2,w9,w0,w1,w4,w5],[w47,w29,w14,w2,w3,w0,w1],[w47,w29,w6,w2,w0,w1,w4],[w47,w29,w2,w9,w0,w1,w4],[w47,w13,w6,w2,w0,w1,w4],[w47,w13,w2,w9,w0,w1,w4],[w47,w13,w2,w3,w22,w0,w1,w4],[w47,w13,w2,w3,w41,w0,w1],[w47,w13,w2,w3,w41,w0,w1,w4],[w47,w13,w2,w3,w0,w1,w4,w33],[w47,w13,w2,w3,w0,w1,w33],[w47,w147,w2,w3,w0,w1,w4],[w47,w27,w2,w3,w0,w1,w4,w5],[w47,w73,w2,w3,w0,w1,w4],[w47,w68,w2,w3,w0,w1,w4],[w47,w21,w2,w3,w0,w1,w11,w5],[w47,w2,w9,w0,w1,w4,w11,w5],[w47,w2,w3,w96,w0,w1,w4,w5],[w47,w2,w3,w0,w42,w1,w4],[w47,w2,w3,w0,w56,w1,w4],[w47,w2,w3,w0,w103,w1,w4],[w47,w2,w3,w0,w1,w4,w39],[w47,w2,w3,w0,w1,w4,w205],[w47,w2,w3,w0,w1,w33],[0xb0b0b0b0,w2,w37,w3,w0,w1,w4,w5],[w127,w2,w3,w0,w42,w1,w4],[w127,w2,w3,w0,w1,w4,w39],[0xf0f03030,w2,w3,w120,w0,w1,w4,w5],[w20,w45,w14,w2,w3,w0,w1,w5],[w20,w45,w2,w9,w0,w1,w4,w5],[w20,w19,w2,w9,w0,w1,w4,w5],[w20,w29,w14,w2,w3,w0,w1],[w20,w29,w6,w2,w0,w1,w4],[w20,w29,w16,w2,w3,w0,w1,w4],[w20,w29,w36,w2,w3,w0,w1,w4],[w20,w29,w8,w2,w3,w0,w1,w4],[w20,w29,w15,w2,w3,w0,w1,w4],[w20,w29,w7,w2,w3,w0,w1,w4],[w20,w29,w31,w2,w3,w0,w1,w4],[w20,w29,w2,w9,w3,w0,w1,w4],[w20,w29,w2,w9,w0,w1,w4],[w20,w29,w2,w3,w25,w0,w1,w4],[w20,w222,w2,w3,w0,w1,w4,w5],[w20,0xffffff00000000,w2,w3,w0,w1,w4],[w20,w32,w2,w9,w0,w1,w4,w5],[w20,w95,w2,w3,w0,w1,w4,w5],[w20,w13,w6,w2,w0,w1,w4],[w20,w13,w16,w2,w3,w0,w1,w4],[w20,w13,w36,w2,w3,w0,w1,w4],[w20,w13,w8,w2,w3,w0,w1,w4],[w20,w13,w113,w2,w3,w0,w1,w4],[w20,w13,w15,w2,w3,w0,w1,w4],[w20,w13,w7,w2,w3,w0,w1,w4],[w20,w13,w63,w2,w3,w0,w1,w4],[w20,w13,w31,w2,w3,w0,w1,w4],[w20,w13,w21,w2,w3,w0,w1,w4],[w20,w13,w2,w99,w3,w0,w1,w4],[w20,w13,w2,w9,w3,w0,w1,w4],[w20,w13,w2,w9,w0,w1,w4],[w20,w13,w2,w3,w25,w0,w1,w4],[w20,w13,w2,w3,w41,w0,w1],[w20,w13,w2,w3,w0,w105,w1,w4],[w20,w13,w2,w3,w0,w1,w33],[w20,w147,w2,w3,w0,w1,w4],[w20,w148,w2,w3,w0,w1,w4],[w20,w6,w8,w2,w0,w4,w5],[w20,w6,w7,w2,w0,w1,w4,w5],[w20,0x3333ffff00000000,w2,w3,w0,w1,w4],[w20,w201,w2,w3,w0,w1,w4],[w20,w16,w7,w3,w0,w1,w4,w5],[w20,w16,w21,w3,w0,w1,w4,w5],[w20,w27,w2,w3,w0,w1,w4,w5],[w20,w8,w7,w3,w0,w1,w4,w5],[w20,w73,w2,w3,w0,w1,w4],[w20,w68,w7,w2,w3,w0,w1,w4],[w20,w68,w2,w3,w0,w1,w4],[w20,w17,w2,w3,w0,w4,w5],[w20,w15,w7,w3,w0,w1,w4,w5],[w20,w15,w21,w3,w0,w1,w4,w5],[w20,w40,w2,w0,w1,w4,w5],[w20,w7,w31,w3,w0,w1,w4,w5],[w20,w7,w2,w9,w0,w1,w4,w5],[w20,w64,w2,w3,w0,w1,w4,w5],[w20,w115,w2,w3,w0,w1,w4,w5],[w20,w46,w2,w3,w0,w1,w4,w5],[w20,w21,w2,w3,w0,w1,w11,w5],[w20,w52,w2,w3,w0,w1,w4,w5],[w20,w86,w2,w3,w0,w1,w4,w5],[w20,w2,w151,w3,w0,w1,w4],[w20,w2,w61,w3,w0,w1,w5],[w20,w2,w60,w3,w0,w1,w4],[w20,w2,w37,w3,w0,w1,w4,w5],[w20,w2,w37,w3,w1,w4,w5],[w20,w2,w43,w0,w1,w4,w5],[w20,w2,w9,w25,w0,w4,w5],[w20,w2,w9,w0,w1,w4,w11,w5],[w20,w2,w3,w120,w0,w1,w4,w5],[w20,w2,w3,w120,w1,w4,w5],[w20,w2,w3,w96,w0,w1,w4,w5],[w20,w2,w3,w230,w0,w1,w4,w5],[w20,w2,w3,w0,w42,w1,w4],[w20,w2,w3,w0,w56,w1,w4],[w20,w2,w3,w0,w48,w4,w5],[w20,w2,w3,w0,w1,w4,w39],[w20,w2,w3,w0,w1,w33],[w20,w2,w3,w0,w1,w162,w5],[w20,w2,w3,w227,w1,w4,w5],[w20,w2,w3,w102,w1,w4,w5],[w30,w45,w13,w2,w3,w0,w1],[w30,w45,w6,w2,w0,w1,w5],[w30,w45,w2,w9,w0,w1,w5],[w30,w19,w13,w2,w3,w0,w1],[w30,w19,w6,w2,w0,w1,w5],[w30,w19,w16,w2,w3,w0,w1,w5],[w30,w19,w36,w2,w3,w0,w1,w5],[w30,w19,w8,w2,w3,w0,w1,w5],[w30,w19,w15,w2,w3,w0,w1,w5],[w30,w19,w7,w2,w3,w0,w1,w5],[w30,w19,w31,w2,w3,w0,w1,w5],[w30,w19,w2,w9,w3,w0,w1,w5],[w30,w19,w2,w9,w0,w1,w5],[w30,w19,w2,w3,w25,w0,w1,w5],[w30,w95,w2,w3,w0,w1,w5],[w30,w13,w6,w2,w0,w1,w4],[w30,w13,w16,w2,w3,w0,w1,w4],[w30,w13,w36,w2,w3,w0,w1,w4],[w30,w13,w8,w2,w3,w0,w1,w4],[w30,w13,w15,w2,w3,w0,w1,w4],[w30,w13,w7,w2,w3,w0,w1,w4],[w30,w13,w63,w2,w3,w0,w1,w4],[w30,w13,w31,w2,w3,w0,w1,w4],[w30,w13,w21,w2,w3,w0,w1],[w30,w13,w2,w99,w3,w0,w1,w4],[w30,w13,w2,w9,w3,w0,w1,w4],[w30,w13,w2,w9,w0,w1,w4],[w30,w13,w2,w3,w25,w0,w1,w4],[w30,w13,w2,w3,w22,w0,w1],[w30,w13,w2,w3,w41,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 1867 [0xe80f4df85a84df52,0x8a0e72e23320ebc1,0xac820e355b84df52,0xe58a0e72e219b0e2,0xa8a2255135df5222,0x45df90e2ac82332e,0xe2a845df1ea5e94,0xd518aa2e23320ebc,0x2df113f99d73df00,0xd2dffd2df30cfc2d,0x5a3df23ff1f97b98,0x523f193df893df41,0xf2b0e540e5cd3df5,0x2b2b85f2b5775d3d,0xf3104f70ec41f1fa,0x7164df864df4a54d,0xdf194a4a4b95407f,0x7ed9972b2b2e9ca0,0x3000e1c912efb997,0x1e45b5b3edc1e5b3,0x1dbdb1194433004a,0x5b12e5b9ca0df1dc,0xb53ffb5b5b1e1c2e,0x93e4a4a1e43e4c1f,0xca0dfd3fca0df0e1,0x2e5e1f4b4514c141,0xb1171cc02f0e4774,0x545932df02f4b1ea,0x744a32df4402f0e4,0x51102f1e1777e40e,0x2771e11e7330042e,0x30042e5a0f174454,0x2b42e5933f3e9773,0xe1e1fe1f2b1771e,0x4a4a00b933f4403b,0x17442200eca0df13,0x71135e94e73e4e1f,0x997225df5e70e10e,0x1e7113e911995b73,0x53e42b2b33113322,0x1e71134e4b2e1c22,0x4b12e41e20e11ecc,0x5df6ecc2e1313776,0xc5451e4e1f6eccf1,0xd3f45b77445452e1,0x150f0efb453f5b11,0xf41984df35ee1f71,0x32f63f7ac4df1d4d,0x24e41135e93e74e4,0x3113e4b1e1e15df2,0xe2815df240e1773,0xdf00ba66a4b0b26,0x99c4f1900b100969,0x2772b2bfd992a1df,0x9883a1df1e922ed2,0x14e800e9019691df,0xa9f5f4a1df88f3f1,0x61cf515a1df45f26,0x1df6a1df9865f819,0xa1dff3f0c91df9d9,0x92b0e5a4fb5f1657,0xaa1df059a1df921,0x900e900ea9f8f998,0xf9290df1b2f88911,0x10e7b92b2f91904c,0xe90332ea0e91700b,0xdfdb5cf4111e200,0x20226427b7b17b09,0x1df0e5bb32df5b5b,0xf1e8fd1df82e5bed,0xfc32dfe3f112e844,0xdf54f2e1dfa73e1d,0xc5e1df4e1df51d32,0x32df35f884f862f3,0xfbe1df29f7ce1dfe,0x7de1dff32dfe3f14,0x9f5042df2d1f6fab,0xe5242df64f195f3,0xe5342df3af6ca6f,0xdf5442df4af2f1df,0xb55542dfa01df3f1,0xf0e5642df2d197fa,0xf3bf842dfc5f6f1d,0x5c1ea942df15c8e7,0xdf0e1918f1dfab0e,0x7f881290df27f290,0xa9f99f1dfb42df11,0x272257e42df7717f,0xf1121cc20e1af1df,0x772d1011dfabf42d,0x1df27220e57052df,0xe13e824af2c5f2df,0xe59a82df991121,0xa1f0f22113e20992,0xc82dfab0ef0f333e,0xdf7b31fae7b111e2,0xc2dfd0f31f0113b2,0x31f4c2df031fd0f9,0xe1997b43f3e7b31f,0xf3f31f31fe3f31f0,0xe2df2d2df310e7b,0xe943f197b17d2df,0xe5b111e200e902ea,0xe21f2df65b882ea0,0x13df433023df111,0x7d6913df7b25f7db,0xd1007390df75f6,0xdf1336a3dfa0f199,0x997b43f1093df993,0x2200e900e591c3df,0x72f1e175f94f1221,0x1df72b0e5dd3df9,0x3c2b1e5ed3df13c8,0xd2d21224d3df2b3c,0x5e7b31e125fa2f12,0xead2e7b9f3df580f,0xff04df20f80f6440,0xf80fa04df680f20,0xf7b22f7ba5f3e7b8,0x64f80f4ad7b80f80,0xfa34353b5f80f80f,0xf7ba2fa5f72b614d,0x22f5b630f635f14d,0xa51f6e7b490df94f,0x51f60e7b3aa724df,0xf651fb1fc34dfb1f,0xf47b7b51f51f734d,0x1365f51f51f84f51,0xe7b112b544df30c,0x657b19db744dfa31,0x70ec10e7b0ec5656,0x64dfa54df310e7b1,0xdf0574df17064df9,0xd2b3b5740972f274,0x172b3b58b58b8b52,0x1e10e4330e91e7b,0x21e7b09900f00f99,0x2a4df9901e7b111e,0x993003441e7b00e9,0xc1e7b935f3e91e7b,0xdf0b6c63e11e7b16,0xe7bfa4df66c0b1b4,0xe7b984df3111e21,0x32f179c4df2d4df1,0x4410e332f32f0e7b,0xfbd4dfd1f32f7b7b,0xb7b32f55f2e32fd1,0xbc3445ead45f32f7,0xdf672de4df2773bc,0x7b22e70e7b2e78e4,0x905dfc1f61f0119e,0xf61f405df061fc1f,0x1f1997b7b14e7b61,0xbb2f61f61f17f6,0x70e290df17b315df,0x3ead0e2815df2441,0x20efbad0e4b1e2d1,0xb214b4b621216221,0x5baa445222b210e7,0x7099fdfd9901005e,0xdf71e90e1220e15b,0x325df992201e7684,0xe75e7b3e9119982,0x2b72d25df2770e7b,0x22e77b7b1e7825df,0xe2d1e10e488aa445,0x114b4b335df4b4b2,0xdf2ecc1cccc121e7,0xdf2d8ecc13ecc784,0x883af54f8895fd35,0xe2d14f11a01df62f,0x44f81827fe7f1e81,0xb1e2d2e218a9f1e8,0x4b2e2d0e7b3445e7,0x47b7b4b4bf35df4b,0xd0e71e2d1e422422,0x277b7b1e4332efba,0x1e77b7b0e72645df,0xfd0b0b4421e70e7b,0x1e80ecb08a0e22e5,0xe1d110ecb0b00efb,0x1161ea000b3e6883,0x1df27a690df01d06,0xb1e252ed22fd7748,0xb000b581df0b00b0,0xb10e0b10fbaaf1ef,0xf681df8837f000e5,0xb781dfc7f7aa0bc9,0xb311df5b457f5000,0xf0b321df881df0b5,0x7f055981df37f12b,0xf0b71e500ba81df4,0xf0b05b1e5f55b81d,0xedb0b0b000bd81d,0x4f036f5b5b10e0b1,0x6f10b00be81df0bc,0x51165001e2000b73,0xb252df0b0b22066,0xd6d0e80e1880b5b8,0xe8ab28f18810e816,0xaab27da70b352df0,0x1df80d3c70b452df,0xf0b70b552dfab891,0x5652df28fabab260,0xc55752df5faf130f,0x67f0e5852df55ec6,0xf5ab501f5952df55,0x5d9f550b0b11a52d,0xeabaa5eaf52290e,0xf55721df0e5b52df,0xd52df0b0b82cc52d,0xe2c0e191e0babaa,0x2df0bab1daf88aa1,0x2df77dafb0f90be5,0xeab5522cc22e7f5,0xb1e20e57062df772,0x221155213]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w30,w13,w2,w3,w0,w1,w33],[w30,w148,w2,w3,w0,w1,w4],[w30,w6,w8,w2,w0,w4,w5],[w30,w6,w7,w2,w0,w1,w4,w5],[w30,w201,w2,w3,w0,w1,w4],[w30,w16,w21,w3,w0,w1,w5],[w30,w27,w2,w3,w0,w1,w5],[w30,w8,w7,w3,w0,w1,w4,w5],[w30,w68,w2,w3,w0,w1,w4],[w30,w17,w2,w3,w0,w4,w5],[w30,w15,w21,w3,w0,w1,w5],[w30,w40,w2,w0,w1,w4,w5],[w30,w46,w2,w3,w0,w1,w4,w5],[w30,w52,w2,w3,w0,w1,w5],[w30,w2,w60,w3,w0,w1,w4],[w30,w2,w37,w3,w0,w1,w4,w5],[w30,w2,w43,w0,w1,w4,w5],[w30,w2,w9,w25,w0,w4,w5],[w30,w2,w3,w96,w0,w1,w5],[w30,w2,w3,w0,w48,w4,w5],[w30,w2,w3,w0,w1,w39],[w152,w2,w43,w0,w1,w4,w5],[w152,w2,w3,w0,w48,w4,w5],[w152,w2,w3,w0,w104,w1,w5],[w152,w2,w3,w0,w116,w4,w5],[w152,w2,w94,w0,w1,w4,w5],[0xa0a0a0a0a0a,w2,w3,w0,w1,w4,w5],[0xa0aaaaaaaaa,w2,w3,w0,w1,w4,w5],[0x50500000f0f0,w28,w2,w3,w0,w1,w4,w5],[0x5050f0f0f0f0,w2,w3,w0,w1,w4,w5],[w137,w6,w7,w2,w0,w1,w4,w5],[w137,w8,w7,w3,w0,w1,w4,w5],[w137,w69,w2,w3,w0,w1,w5],[0xa0a00000f0f0,w114,w2,w3,w0,w1,w4,w5],[0xa0a0a0a0a0a0,w2,w3,w0,w1,w4,w5],[0xa0a0aaaaaaaa,w2,w3,w0,w1,w4,w39],[0xa0a0aaaaaaaa,w2,w3,w0,w1,w4,w5],[0xa0a0f0f0f0f0,w2,w3,w0,w1,w4,w5],[0xa0f00000a0f0,w46,w2,w3,w0,w1,w4,w5],[w45,w14,w6,w2,w0,w1,w5],[w45,w14,w2,w9,w0,w1,w5],[w45,w14,w2,w3,w23,w0,w1,w5],[w45,w14,w2,w3,w0,w42,w1],[w45,w14,w2,w3,w0,w42,w1,w5],[w45,w14,w2,w3,w0,w1,w5,w34],[w45,w14,w2,w3,w0,w1,w34],[w45,w145,w2,w3,w0,w1,w5],[w45,w28,w2,w3,w0,w1,w4,w5],[w45,w72,w2,w3,w0,w1,w5],[w45,w69,w2,w3,w0,w1,w5],[w45,w24,w2,w3,w0,w1,w4,w12],[w45,w2,w9,w0,w1,w4,w5,w12],[w45,w2,w3,w41,w0,w1,w5],[w45,w2,w3,w98,w0,w1,w4,w5],[w45,w2,w3,w0,w57,w1,w5],[w45,w2,w3,w0,w104,w1,w5],[w45,w2,w3,w0,w1,w38,w5],[w45,w2,w3,w0,w1,w203,w5],[w45,w2,w3,w0,w1,w34],[0xaaaa0a0aaaaa,w2,w3,w0,w1,w4,w5],[0xaaaaa0a0aaaa,w2,w3,w0,w1,w38,w5],[0xaaaaa0a0aaaa,w2,w3,w0,w1,w4,w5],[w77,w14,w2,w3,w0,w1,w5],[w77,w13,w2,w3,w0,w1,w4],[w77,w6,w2,w0,w1,w4,w5],[w77,w2,w9,w0,w1,w4,w5],[w77,w2,w3,w0,w1,w18,w10],[w77,w2,w3,w0,w1,w4,w5],[w77,w2,w3,w0,w1,w4,w12],[w77,w2,w3,w0,w1,w11,w5],[w77,w2,w3,w0,w1,w10],[0xaaaaf0f0fafa,w2,w3,w0,w1,w4,w5],[0xb0b00000b0b0,w2,w37,w3,w0,w1,w4,w5],[0xc0c0cccccccc,w2,w3,w0,w1,w4,w39],[0xc0c0f0f0f0f0,w2,w3,w0,w1,w4,w5],[w117,w2,w3,w41,w0,w1,w5],[w117,w2,w3,w0,w1,w38,w5],[0xccccc0c0cccc,w2,w3,w0,w1,w38,w5],[0xcccccccccccc,w2,w3,w0,w1,w18,w10],[0xccccf0f0fcfc,w2,w3,w0,w1,w4,w5],[0xf000f0f0f0f0,w2,w3,w0,w1,w4,w5],[0xf0f000003030,w2,w3,w119,w0,w1,w4,w5],[w19,w221,w2,w3,w0,w1,w4,w5],[w19,0xff0000ffff0000,w2,w3,w0,w1,w5],[w19,w32,w2,w9,w0,w1,w4,w5],[w19,w97,w2,w3,w0,w1,w4,w5],[w19,w14,w6,w2,w0,w1,w5],[w19,w14,w16,w2,w3,w0,w1,w5],[w19,w14,w36,w2,w3,w0,w1,w5],[w19,w14,w8,w2,w3,w0,w1,w5],[w19,w14,w112,w2,w3,w0,w1,w5],[w19,w14,w15,w2,w3,w0,w1,w5],[w19,w14,w7,w2,w3,w0,w1,w5],[w19,w14,w64,w2,w3,w0,w1,w5],[w19,w14,w31,w2,w3,w0,w1,w5],[w19,w14,w24,w2,w3,w0,w1,w5],[w19,w14,w2,w100,w3,w0,w1,w5],[w19,w14,w2,w9,w3,w0,w1,w5],[w19,w14,w2,w9,w0,w1,w5],[w19,w14,w2,w3,w25,w0,w1,w5],[w19,w14,w2,w3,w0,w42,w1],[w19,w14,w2,w3,w0,w118,w1,w5],[w19,w14,w2,w3,w0,w1,w34],[w19,w145,w2,w3,w0,w1,w5],[w19,w149,w2,w3,w0,w1,w5],[w19,w6,w8,w2,w0,w4,w5],[w19,w6,w7,w2,w0,w1,w4,w5],[w19,0x33330000ffff0000,w2,w3,w0,w1,w5],[w19,w202,w2,w3,w0,w1,w5],[w19,w16,w7,w3,w0,w1,w4,w5],[w19,w16,w24,w3,w0,w1,w4,w5],[w19,w28,w2,w3,w0,w1,w4,w5],[w19,w8,w7,w3,w0,w1,w4,w5],[w19,w72,w2,w3,w0,w1,w5],[w19,w69,w7,w2,w3,w0,w1,w5],[w19,w69,w2,w3,w0,w1,w5],[w19,w17,w2,w3,w0,w4,w5],[w19,w15,w7,w3,w0,w1,w4,w5],[w19,w15,w24,w3,w0,w1,w4,w5],[w19,w40,w2,w0,w1,w4,w5],[w19,w7,w31,w3,w0,w1,w4,w5],[w19,w7,w2,w9,w0,w1,w4,w5],[w19,w63,w2,w3,w0,w1,w4,w5],[w19,w114,w2,w3,w0,w1,w4,w5],[w19,w46,w2,w3,w0,w1,w4,w5],[w19,w150,w2,w3,w0,w1,w5],[w19,w24,w2,w3,w0,w1,w4,w12],[w19,w55,w2,w3,w0,w1,w4,w5],[w19,w85,w2,w3,w0,w1,w4,w5],[w19,w2,w61,w3,w0,w1,w5],[w19,w2,w60,w3,w0,w1,w4],[w19,w2,w37,w3,w0,w1,w4,w5],[w19,w2,w37,w3,w1,w4,w5],[w19,w2,w43,w0,w1,w4,w5],[w19,w2,w9,w25,w0,w4,w5],[w19,w2,w9,w0,w1,w4,w5,w12],[w19,w2,w3,w41,w0,w1,w5],[w19,w2,w3,w119,w0,w1,w4,w5],[w19,w2,w3,w119,w1,w4,w5],[w19,w2,w3,w98,w0,w1,w4,w5],[w19,w2,w3,w229,w0,w1,w4,w5],[w19,w2,w3,w0,w57,w1,w5],[w19,w2,w3,w0,w48,w4,w5],[w19,w2,w3,w0,w1,w38,w5],[w19,w2,w3,w0,w1,w4,w161],[w19,w2,w3,w0,w1,w34],[w19,w2,w3,w225,w1,w4,w5],[w19,w2,w3,w102,w1,w4,w5],[0xf0f05050f0f0,w2,w3,w0,w1,w4,w5],[0xf0f0a0a0f0f0,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2367 [0x721df0e12255fd77,0x115521e13e8167f1,0x22e0bab1ea0b0b22,0x60ae1d0bab11551e,0xb2df6eb2df62b2df,0xd1dd7f7e1deb0e6c,0x8f31f37f01166001,0xb0b00b01031f31f2,0xe5bd7f1fbfb01d0,0x8810e61e20e0b1e6,0x3ea66613df4331e6,0xd640ecbd11dfcbcb,0xfd53df0a390df0e1,0xd0d00c73df00583d,0x1a0f121dfa0f1e50,0xa0f1e055d11df1bf,0xb0bd7f100b0beaf,0x1220e0b2b55fd3df,0xb115510edb13b3b2,0x68f3df665e1d30b2,0xe6204df6404df2e,0x421df0e62b5e1deb,0xf80f47f661d62b66,0x4333e64680f80ffa,0x21df1d5ea66c14df,0xd661d1e51bf551d4,0x6134df6e65490df1,0x2ecbeb3ecb6f24df,0x51f911df51f311df,0x4b4b00b00b04651f,0xe52b2b974df1e2b1,0xfa2bfa57f0ea1101,0xb2e612e65790dfaa,0x3e0b223e1d4e0b60,0xdf5d4df0b00b00b6,0x632fc7f14b4b06c4,0x61e7443bcbc1e76e,0xdf009e1d424e5b0e,0xfbf4df00b05dfef4,0xd03e1d0eb0e0cf4d,0x61fdaf61f36f01d1,0x20e6d15df661061f,0x255cbcb0e6002662,0x50e1d1e76edb2212,0xc523e71d1d551e75,0x1e416ecc025df7ec,0x4fe11e5b6e1c545,0xe81f4df85e74df52,0x8a2e70e23320ebc1,0xac820e355f74df52,0xe58a2e70e208b0e2,0xa80ea22035df0e22,0x5df0b0e2ac82332e,0x2a745df1ea5e0b34,0x81ea0e23320ebc0e,0x20e01e2bb42332ea,0x2e73e481ea2e233,0xf2b010e7117e4b30,0xe7b0b4bf216c953d,0x2304b4b1e2d03e15,0xb1d2df0221224e12,0xbad2dfbd2df30cc,0x7a3df5bfb21df86b,0x55bf393df493df60,0xf1e560e2b0e3df2b,0xfa5558f52b221d3d,0xad21df213c60b21d,0x3e502e2b0300344e,0xdf52b54b2bfbfba1,0xb2e1c2253e455e21,0x14bf21df4b1e15e4,0xc2253e411e1f4b4b,0xb4b11e4117e4b2e1,0xa33511e1f12b14b2,0x202e4b01e10e433a,0x4b4b031df4b3e10e,0x6954df30112d1211,0x131df2364df464df,0xffb881ecb2e802e8,0xb6db1e63e7c0fb78,0xbf690df0e00b3e6d,0x4b6207c880690df6,0xf221e60e200e2e0f,0xf68f4b6262002d68,0xf2268f0e6262162d,0xe0227e60e202262d,0x2331162e2b0068f1,0x1f3026260e21e01e,0x1ea022331162e2b2,0x21e562e2b5331df0,0x611b0e0e0fe0f502,0x36a6a190b331df6,0xe02e25e60e690df,0xf302477100e204ea,0xb0b2d15df5e200e0,0x3e0b000b0b8230,0x1e60e023302ea1e2,0x20e02e4b4ecb772b,0x2e4b771e02d2d01e,0xd1e0330e44b220e0,0x6e0f6e2dc15df6e2,0x81ee0f2ecb222b1e,0x1efb78f8006bf61e,0x6e8005ee0f20040f,0x60e00e20e02e54e0,0xe03e4b4ecb772b1e,0xf4b4b631df4b04b1,0xecb222ea0e0e0fe0,0x5054b04b0e04e508,0xb66262b2e0e0fe0f,0x1df0662b00ee0f04,0xb445451e1731df83,0xf7bf144510ee1f14,0xcb88fb01efb3731d,0xe5d1e11e0334001e,0x1df101fb0fb11003,0xe16ecba4a3e411c3,0xe31df05d0411001,0x411f31df101d31df,0xe01e4b4ecb2253e,0xb04b4b1e400441e5,0x253e44b2e0b31df4,0x4b1e1001e16ecb2,0x4b110e0fe0f1014b,0xfbd31df5e4b915df,0x4b1ee0f11831dffb,0x1df5e4ba15df4b00,0xf4b4b7bf4b00fbe3,0xdf51e40e04be0fe0,0x51ecbb15df454e21,0xf2ecb5451e42ee0f,0xdf10f10f4fb43ee0,0xfb4c31df0e10ff31,0xf2ee0f10f0010f0e,0xb2215e61ee0fa31d,0xfbfb660e4b2108ec,0xc74df320ee0f0e26,0xb9f2cc4dfdc4df60,0x1e1715df224e4d1f,0x4b0e41144fb44efb,0x3e15ead4b4b141df,0x21224e10e202e4b0,0xe604e40e01e26e62,0x3e4b1e0815df774,0x15df774e60022330,0x60066fb64efb1e06,0x4e44b4b241df4b0e,0xe44efb1e0515df22,0xb4b04b1e40044fb0,0x8ead4b004b341df4,0xd172102e4b030031,0xb4e05e7b0e21efba,0x1221003e122302e4,0x3320e7e15df760e0,0x1332edb0e0b02190,0xb1df60e00e210e0b,0x426b6b06b190dfa1,0xf0e8362df8871774,0x1e5bdb1df5b2e846,0xdfd5f002e5ba41df,0xc1dfdb21c1df462,0xf2c1df20562dfb7f,0x41df8f41dfec3c1d,0x2ac1df662df5af76,0xf051df9c1df8c1df,0xf4d2bc1df762dfd5,0xdf2b862dfcc0451d,0xdf541df0751dfec1,0xaf0dfc1df2b02a62,0xd1df2b2b2b62dfc,0xd1df2bc62dfa51df,0xbf4d2b2d62df56f1,0x1df0e2be62dfcc09,0xf5d1df072df8bf4d,0xc1edb172df02c8bb,0xe00b06d1dfdd0e2,0x6af880c4fabfc4f,0xf66f0b7d1df372df,0xe20e2b2672df226a,0x72df00cc1e709f70,0x872df22cc0cbf4d7,0xf7bd1df70e20e2b2,0x71e03e87a51df78b,0xe2b0ba72df0b0b00,0xf22003e710e0b10,0xfdd0eb0f333edb0b,0xd0fae6b001e7b82d,0x1f1ed0f00da2df6b,0x2df1d0f31f7c2df3,0xb0b006b7af3e6b5c,0x7fd0fd0fd5fd0f00,0xd2df1d2df300e6b3,0xb7af086b09d2dfc,0xe210e0b12edb0e,0x2df40e82edb0e80e,0xf633123df001e70f,0x3df6bc41df2af03d,0x102d4f8af49d4d1,0x38a3df21f0b0216c,0x7af0293df593df03,0xe2b0b9b3df0b0b6b,0x9af00202210e0b10,0x3df0b251df1e08af,0xdf0ec951df21e51e,0x3df5ecec51e2b2e3,0x351df0cccc70220d,0x20f5e6b31e0c41df,0xbb420f2e6b2f3df5,0xfd04df80f1e20f66,0xf3e6bb04df420f80,0x51df20f20f6b551d,0xdf20f69a0df6b6b6,0x535347f20f20f541,0xdf551df2a514dfa3,0x4bd434324df6b351,0x6e6be4f9af651df8,0xe6b366624dfab1f,0x51fa34df51f1eb1f,0x1f66b6b834df4b1f,0x11dfb1fb1f641dfb,0x6b005444df30c033,0x6b00ba644dfa300e,0x13c033213c545442,0x64df954df3033202,0x6b330e0b02264df5,0xc0fc0f0b0b13e02e,0x4df3e6b00e210b0b,0x10b251df384df1d8,0x9b59b9b2cc51b526,0xe6b00d1e6b0251b5,0xd9f94df90d43e01,0xb001e71e6bd94df4,0xe0b8b4df0b0b11e6,0xb0b3113661e6b10,0xdf30b5af3e0b1e6b,0xc4dfec4df0332c74,0xd1fd1f0e6bd1f02b,0xf0ed1f6b6b4400e3,0xf0ed1f32fad4df32,0x7fd1f6b6bd1fe41d,0x3bcbc1e833aa332c,0xe4df427ae4df71e2,0x9e6b72e20e6b0e29,0xf705df61f1ec1f00,0x4e6b505df1c1f61,0xbc1f6afc1f06b6b,0xb215df1936fc1f0b,0x5e8aa4420ec4f06,0xe082112eded7210e,0xdf70202920e01e20,0x4b00e1b0440e7e15,0x70efb11f4b1b1b1e,0x2cccc02470202770,0x1e2974df20257033,0xb0b87025df70e20,0xe6b0e25e6b3e0b00,0x5df527a25df71e20,0x662b72e26b6b2292,0xb1b2e4b2e02efb2b,0x1e200335df4b4b1,0xe6b3665e6b0cccc7,0x5df4b4b1b1b2e4b0,0x2d20e4b7766b6b53,0x8e2d03e2db74df1e,0x7f88751dfd35dfcc,0x56ff41df88cafb,0xfbbf1e81ecc051df,0x6f1e5ba41df808ab,0x1b4e81ecc2e705b6,0xb1e63371e811f20e,0x6b27545df70e26b6,0xe6b71e20e6b1e26b,0x4b1ecc132e4b4e05,0xaa335770770e014b,0x4b102e4b2e00e433,0x261df4b0770e012e,0xcccc4b4b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[0xf0f0aaaafafa,w2,w3,w0,w1,w4,w5],[0xf0f0c0c0f0f0,w2,w3,w0,w1,w4,w5],[0xf0f0ccccfcfc,w2,w3,w0,w1,w4,w5],[0xf0f0f000f0f0,w2,w3,w0,w1,w4,w5],[w35,w32,w2,w3,w0,w1,w4,w5],[w35,w70,w2,w3,w0,w1,w4,w5],[w35,w62,w2,w3,w0,w1,w4,w5],[w35,w14,w2,w3,w0,w1,w5],[w35,w13,w2,w3,w0,w1,w4],[w35,w6,w2,w0,w1,w4,w5],[w35,w16,w2,w3,w0,w1,w4,w5],[w35,w36,w2,w3,w0,w1,w4,w5],[w35,w8,w2,w3,w0,w1,w4,w5],[w35,w15,w2,w3,w0,w1,w4,w5],[w35,w7,w2,w3,w0,w1,w4,w5],[w35,w31,w2,w3,w0,w1,w4,w5],[w35,w91,w2,w3,w0,w1,w4,w5],[w35,w2,w235,w3,w0,w1,w4,w5],[w35,w2,w67,w3,w0,w1,w4,w5],[w35,w2,w9,w3,w0,w1,w4,w5],[w35,w2,w9,w0,w1,w4,w5],[w35,w2,w3,w25,w0,w1,w4,w5],[w35,w2,w3,w0,w51,w1,w4,w5],[w35,w2,w3,w0,w234,w1,w4,w5],[w35,w2,w3,w0,w1,w18,w10],[w35,w2,w3,w0,w1,w38,w5],[w35,w2,w3,w0,w1,w4,w39],[w35,w2,w3,w0,w1,w4,w5],[w35,w2,w3,w0,w1,w4,w12],[w35,w2,w3,w0,w1,w11,w5],[w35,w2,w3,w0,w1,w10],[w88,w2,w3,w0,w1,w18,w5],[w88,w2,w3,w0,w1,w5],[0xfafafafafafa,w2,w3,w0,w1,w4,w5],[w29,w97,w2,w3,w0,w1,w4],[w29,w14,w6,w2,w0,w1,w5],[w29,w14,w16,w2,w3,w0,w1,w5],[w29,w14,w36,w2,w3,w0,w1,w5],[w29,w14,w8,w2,w3,w0,w1,w5],[w29,w14,w15,w2,w3,w0,w1,w5],[w29,w14,w7,w2,w3,w0,w1,w5],[w29,w14,w64,w2,w3,w0,w1,w5],[w29,w14,w31,w2,w3,w0,w1,w5],[w29,w14,w24,w2,w3,w0,w1],[w29,w14,w2,w100,w3,w0,w1,w5],[w29,w14,w2,w9,w3,w0,w1,w5],[w29,w14,w2,w9,w0,w1,w5],[w29,w14,w2,w3,w25,w0,w1,w5],[w29,w14,w2,w3,w23,w0,w1],[w29,w14,w2,w3,w0,w42,w1],[w29,w14,w2,w3,w0,w1,w34],[w29,w149,w2,w3,w0,w1,w5],[w29,w6,w8,w2,w0,w4,w5],[w29,w6,w7,w2,w0,w1,w4,w5],[w29,w202,w2,w3,w0,w1,w5],[w29,w16,w24,w3,w0,w1,w4],[w29,w28,w2,w3,w0,w1,w4],[w29,w8,w7,w3,w0,w1,w4,w5],[w29,w69,w2,w3,w0,w1,w5],[w29,w17,w2,w3,w0,w4,w5],[w29,w15,w24,w3,w0,w1,w4],[w29,w40,w2,w0,w1,w4,w5],[w29,w46,w2,w3,w0,w1,w4,w5],[w29,w55,w2,w3,w0,w1,w4],[w29,w2,w61,w3,w0,w1,w5],[w29,w2,w37,w3,w0,w1,w4,w5],[w29,w2,w43,w0,w1,w4,w5],[w29,w2,w9,w25,w0,w4,w5],[w29,w2,w3,w98,w0,w1,w4],[w29,w2,w3,w0,w48,w4,w5],[w29,w2,w3,w0,w1,w38],[w87,w2,w3,w0,w1,w18,w4],[w87,w2,w3,w0,w1,w4],[0xffffffff0000,w2,w3,w0,w1,w18],[w221,w2,w3,w0,w1,w4,w11,w5],[w222,w2,w3,w0,w1,w4,w5,w12],[0xff00f0fffff0f0,w2,w3,w0,w1,w4,w5],[0xffffff00f0f0f0,w2,w3,w0,w1,w4,w5],[w146,w2,w43,w0,w1,w4,w5],[w146,w2,w3,w0,w48,w4,w5],[w146,w2,w3,w0,w1,w135,w5],[w146,w2,w94,w0,w1,w4,w5],[0xa0a00000a0a0a0a,w2,w3,w0,w1,w4,w5],[0xa0a0000aaaaaaaa,w2,w3,w0,w42,w1,w4],[0xa0a0000aaaaaaaa,w2,w3,w0,w1,w4,w5],[w144,w2,w43,w0,w1,w4,w5],[w144,w2,w3,w0,w48,w4,w5],[w144,w2,w3,w0,w1,w4,w134],[w144,w2,w94,w0,w1,w4,w5],[0xa0a0a0a00000a0a,w2,w3,w0,w1,w4,w5],[0xa0a0a0a0a0a0000,w2,w3,w0,w1,w4,w5],[w32,w6,w7,w0,w1,w4,w5],[w32,w6,w2,w0,w1,w18,w4,w5],[w32,w180,w2,w0,w1,w4,w5],[w32,w36,w3,w0,w1,w18,w4,w5],[w32,w28,w2,w3,w0,w1,w4,w5],[w32,w28,w2,w3,w1,w4,w5],[w32,w27,w2,w3,w0,w1,w4,w5],[w32,w27,w2,w3,w1,w4,w5],[w32,w93,w3,w0,w1,w4,w5],[w32,w7,w43,w0,w1,w4,w5],[w32,w7,w9,w0,w1,w4,w5],[w32,w7,w3,w0,w48,w4,w5],[w32,w7,w3,w0,w1,w4,w5],[w32,w7,w3,w0,w116,w4,w5],[w32,w7,w94,w0,w1,w4,w5],[w32,w63,w3,w0,w1,w4,w5],[w32,w64,w3,w0,w1,w4,w5],[w32,w21,w2,w3,w0,w1,w11,w5],[w32,w86,w3,w0,w1,w4,w5],[w32,w24,w2,w3,w0,w1,w4,w12],[w32,w85,w3,w0,w1,w4,w5],[w32,w2,w43,w0,w116,w4,w5],[w32,w2,w9,w0,w1,w4,w11,w5],[w32,w2,w9,w0,w1,w4,w5,w12],[w32,w2,w9,w0,w1,w4,w5,w10],[w32,w2,w3,w41,w0,w1,w5],[w32,w2,w3,w96,w1,w4,w5],[w32,w2,w3,w98,w1,w4,w5],[w32,w2,w3,w0,w42,w1,w4],[w32,w2,w3,w0,w170,w1,w5],[w32,w2,w3,w0,w175,w1,w4],[w32,w2,w3,w0,w1,w18,w10],[w32,w2,w3,w0,w1,w38,w5],[w32,w2,w3,w0,w1,w4,w39],[w32,w2,w3,w0,w1,w4,w54],[w32,w2,w3,w0,w1,w4,w186],[w32,w2,w3,w0,w1,w4,w34],[w32,w2,w3,w0,w1,w53,w5],[w32,w2,w3,w0,w1,w185,w5],[w32,w2,w3,w0,w1,w33,w5],[w32,w2,w3,w130,w1,w4,w5],[w32,w2,w3,w131,w1,w4,w5],[w32,w2,w3,w82,w1,w4,w5],[w32,w2,w3,w81,w1,w4,w5],[0xa0a0a0a0a0aaaaa,w2,w3,w0,w1,w4,w5],[0xa0a0a0aaaaa0a0a,w2,w3,w0,w1,w4,w5],[w97,w13,w2,w3,w0,w1,w4],[w97,w6,w2,w0,w1,w4,w5],[w97,w36,w3,w0,w1,w4,w5],[w97,w7,w3,w0,w1,w4,w5],[w97,w2,w9,w0,w1,w4,w5],[w97,w2,w3,w0,w1,w4,w5],[w97,w2,w3,w0,w1,w4,w12],[w97,w2,w3,w0,w1,w4,w10],[0xa0a0a0afafafafa,w2,w3,w0,w1,w4,w5],[0xa0a0a0affff0a0a,w2,w3,w0,w1,w4,w5],[0xa0aaaaa0000aaaa,w2,w3,w41,w0,w1,w5],[0xa0aaaaa0000aaaa,w2,w3,w0,w1,w4,w5],[0xa0aaaaa0a0a0a0a,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2554 [0x17e4b300302205e4,0x41ecc44b7fbfb0e4,0x2e4b4e02e11f335,0x35770770e012e4b1,0x17e4b300305e11f3,0xe05e6b0e71efb11f,0x700e12e4b132e4b4,0x971dffb2741e107,0x226342c0df2081df,0xba72df0861df2100,0xc0e703b7a8f221e2,0xf1961df1e70e0ccc,0x21b2ebf221e5a82d,0xefb31e20e12d2d1e,0x2efb4e08e2df331,0xb8f000efb12efb1,0x11e9f10188105b5b,0xf463aa334b223df3,0x5503fcf871df381d,0xb371dffb46033df3,0x9a3df3e61df14b0f,0xb8f10030a3df334b,0x8f04643544334a7f,0x4b52b530335dbf1,0x10533cbcb377f14b,0xdf2b774df4b5338f,0x71df0d61dffb5674,0x3448f4654b4b98f0,0xbc30e85b5b464303,0x3a0cffb1043343bc,0xe076f4e03bcbcaa3,0xbaffbfb2e1d8f12,0xdf1011d8f10076f0,0x4bbaf1032e011e71,0x302265f71df14b0,0xe488aa445181df10,0xdf4b4b2ecc221e00,0xfbfb81e04b4b0235,0xf4bc8f4b4b0220e0,0xb2b662b4b2e0761d,0x4b1b1b2e4b2e02ef,0xb4b0770e0335df4b,0x4450cccc0e4bebf4,0x4b2e2d1e10e488aa,0xb4b114b4b335df4b,0x112d12110e4ba8f4,0xe4b2e00e433aa335,0x122107703e10e202,0x4b674df4b0cccc10,0x6e8d8f0e10ecc0e2,0xe04b774df4b2cccc,0xcc6e5b76f0e2d221,0xf4b48fe21df4b2cc,0xe0fb884b874df98,0x1df3ecc181df004b,0xcf88dbfd35dfcc28,0x38fe61df8877ff,0x1df0cf1e81ecca7f,0xf71df1e8e9f808e7,0x2eccfbf2ecc2208,0xefb1e04b4b04e3b0,0xb4b4e0b4b04b700,0xb3e0b0772efb0b4b,0x81df5b5b981df1e3,0xf781df5b5ba81df6,0xb1ecc881df00b81d,0x5b05bd81dfe5f1e5,0x5be81df1e5b581df,0xecc481df0ecc0e70,0xfb2e46ecb2205e41,0x1144f81df40e26fb,0x87714450045111e7,0x8000e890e8b72df8,0x1df08800e800e8d8,0xb29c72df0e5bdd09,0xc29d72dfdb4d79dd,0x9e72df4d7f9f86ce,0xdf091dfdddd7cd92,0xf2b291df0bd2bf72,0xf2b2b3c0d2b2082d,0x2bf91df2b2b2182d,0x4d2b41f2b282df2b,0xf2b2b9900382df2b,0xdf0e2b0b0e2b0a1d,0x2df0edddbdb2b191,0x2df2b2b99f0e2b48,0xdbdb682df9985c58,0xb00e5c0e00b1e92c,0xdf9dd0491df88dbd,0x22491dff0f0b9782,0xb2b222d72e2882df,0x2b2982df0e20edd2,0x2b2b1b722000e2,0x99f000e22b2ed1e2,0x2b71e03e80f91df0,0xe9dd1edb9922002b,0x1aedc9dd1edc1e72,0x2df40c2df4ca2df4,0xaf7edc0d0fd0f48b,0x1dfd0f440e100dc0,0xc991911011f3f109,0xe91e40e80af9108d,0x4331e48400e41e70,0xf1c1c3edb44a13df,0x4f0edc460e1c791d,0x11683df833df1dbd,0xf00e56c6c11753df,0xa91df021fb91df21,0x1df21f1e155791df,0x4e3df050af10e919,0xa01b1b50220e90e5,0x445edc39500ea00e,0xdf4604df2e41f3df,0x4edc4420f20f4ef3,0x4dc44e91df0e4545,0x4644b5f4291df20f,0x5edb44024df4334e,0xa91df44dce91dfdc,0x42be4fdc44dc60e4,0x1c4b24df4334df6e,0x1f0edc44b1fb1f1e,0x9191464465f4f9fb,0x2b55684df1e59102,0x91dfa1cf0ea0011e,0xe42b0a0df691dfac,0x223edc4e9492e402,0xf6d4df9191942e90,0xe445fd1f91023c4d,0xe4550e23bcbc1e26,0x5df119edc45e81,0xf4df5f4df11c05df,0xc03edc10c1fc1f16,0x1b2f1491dfc1fdcd,0x4770e4225df44101,0x77044051c1c2e474,0x2550e20edc1e26ea,0x325df7e2d55e80ea,0x6ecb222b1e606e2d,0x12e1b1e204fe01e8,0x4b21fbfb81e14b4b,0x2efb94b94b4e94b1,0x887a1df1e1b4e922,0xf5a1df88a4f4a1df,0x81e2d6a1df119a1d,0x1df818f8faa1df1e,0xe2d0e2184cf1e83a,0xbaa4451e2d2a1df0,0x821df4b425df91ef,0xecb5451e41b1b3e9,0x4c7c04fe0fb4fb46,0xb91e8bae0b07e8b,0xb1e9bae917e9b0e,0x45df65054df520e9,0x51e23320ebc0e267,0x6256e4df0e5be4df,0xc820e355154df528,0xf51e2345df7c0e2a,0x8a25625df0e5b25d,0x5df52035df2e22e5,0x2a1f4df1ea8a5593,0x5df51e23320ebc0e,0x32ea8aa45df0e5b4,0xe93320e01e2bb423,0x1e16e94e73e49907,0xe40ae92e73e410e7,0xf44d44df4410e712,0x23320ebc0e24845d,0x25e4df0e2ee4df0e,0xe355e44df52840e7,0x2445df4c0e2ac820,0x2525df0e2e25df0e,0x835df2e22e58a0e7,0xdf1ea8a135df50e2,0xe23320ebc0e2a0f4,0xa2945df0e2c45df0,0xe01e2bb42332ea8a,0x32ea82ea03e23320,0x203320e01e2bb423,0xe8a1e70e01e2112,0x5e3882e30e8ee2df,0xfb05d0fbfe2df30c,0xe3ee2df380e380fb,0x35e5b2e80e31ebc0,0xb425d4ac3df1e388,0x1df532b27b7b1ad7,0xf2bea1df7e5445da,0xf6b62b2b7baada1d,0xb0b1df5570e6b011,0xdf2b0b1df7e2b662,0x3eac4e3556baafa1,0x30e72e20e30c0c32,0xca44dfac25e34eac,0x30ea4e31e52e21ea,0xac325e30c6e3aa1e,0xeac5e31e52e2320e,0x8a44df80e26e3223,0x223eac0e38a1e30e,0xd44df40e230e14e3,0x34e5e44df4c0e244,0x54df60e230e038a,0x53e2154df7c0e266,0xe8b071f8b03b8a3,0xdf82e23538b0b1df,0x2e2f74df8b2e8e74,0xb1a1f9b11b8a31e5,0x2e23539bda1df0e9,0xb84df9b2e8a84df8,0xa44df528a33e50e2,0xdf8323e52e24e35,0x3a3a3000b8b08bc9,0x9b19bb90df0c8b8b,0xdf0c9b9b3a3a3119,0x99a1900beb0ebe90,0x42f4ff4f3eae05df,0xf91f20e05e23e4df,0x3e22e58a24e5415d,0x5b433e73e521ecb3,0xdf4205f05f2ea41e,0x81f20e02e50e44e4,0xf2ea8a243e2125df,0x4e2a5e4df0ea945d,0x24e5525df91f20e0,0x4df0eaa45df2ea8a,0x5df81f20e04e7a6e,0xfc6f2ea8a243e262,0xe022447e4df42c6,0x35df520725df10f2,0x2e80ea243e200e57,0x67d6fd6f5b1e2b25,0x70f70e077668e4df,0xb762e71e2b0825df,0x2e6fe6f2ea21e5bd,0xf20e122449e4df4,0xe8a23e52e2925df9,0xdf380df8223c251,0x80df1e8ae4df8238,0xe72e2a25df9c20e8,0x9c9c81b1df8229c2,0xbe4df0eab45df2ea,0xb25df40f20e00e2a,0x24e500e2935df220,0xf6249f49f81e2b8a,0xf40f20e02266ce4d,0xe70222d2d220c25d,0x3c22e5bdb2b2b263,0xf82180df180df822,0xc20e580df1e8de4d,0x228c2e72e2d25df8,0x45df2ea8c8c85cf8,0xe10e2aee4df0eac,0x5df53e2e25df50f2,0xf2ea8a242210e583,0x2244fe4df4259f59,0x53e2f25df50f20e1,0xe80ea2422112cccc,0x24e58446e5324e52,0x5e2004e586235e23,0xa8a26e5114e58a23,0xa2e72e230022334e,0x7022030030334ea8,0xe40e71e151e5ba3e,0xdf4b1df9c0df771,0xe5b11e5b3117719c,0xfc1e108803340e03,0x410e5b11415b5b1e,0x5b413e450e40e32e,0xa0e435e5b0e3141e,0xfc0e7b3e451e5b1e,0xc11e4a1331edb02e,0x73e4dbdb13b1df1f,0x111e72e42203002e,0xf5b4e790e70e10e7,0xf711f7ff7f5b3b1d,0x551e7002e7119c0d,0x2e75e4112e5bdb77,0x1e5b4772e4220300,0xb0b55ae0b336edb2,0x4e50e02e25e61e20,0x21e06e80e00e20e0,0x4ea00e20e04e502e,0x8a21e52e23003133,0x51e]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w95,w14,w2,w3,w0,w1,w5],[w95,w6,w2,w0,w1,w4,w5],[w95,w36,w3,w0,w1,w4,w5],[w95,w7,w3,w0,w1,w4,w5],[w95,w2,w9,w0,w1,w4,w5],[w95,w2,w3,w0,w1,w4,w5],[w95,w2,w3,w0,w1,w11,w5],[w95,w2,w3,w0,w1,w5,w10],[w168,w2,w3,w0,w1,w4,w5],[0xa0afafa0a0afafa,w2,w3,w0,w1,w4,w5],[0xa0affff0a0a0a0a,w2,w3,w0,w1,w4,w5],[0xc0c0000cccccccc,w2,w3,w0,w42,w1,w4],[w70,w2,w3,w41,w0,w1,w5],[w70,w2,w3,w0,w42,w1,w4],[w70,w2,w3,w0,w1,w18,w10],[w70,w2,w3,w0,w1,w38,w5],[w70,w2,w3,w0,w1,w4,w39],[w70,w2,w3,w0,w1,w4,w54],[w70,w2,w3,w0,w1,w4,w34],[w70,w2,w3,w0,w1,w53,w5],[w70,w2,w3,w0,w1,w33,w5],[0xc0c0c0cffff0c0c,w2,w3,w0,w1,w4,w5],[0xc0ccccc0000cccc,w2,w3,w41,w0,w1,w5],[0xc0cffff0c0c0c0c,w2,w3,w0,w1,w4,w5],[w62,w2,w3,w22,w1,w11,w5],[w62,w2,w3,w83,w1,w4,w5],[w62,w2,w3,w41,w0,w1,w5],[w62,w2,w3,w23,w1,w4,w12],[w62,w2,w3,w84,w1,w4,w5],[w62,w2,w3,w0,w42,w1,w4],[w62,w2,w3,w0,w1,w18,w10],[w62,w2,w3,w0,w1,w38,w5],[w62,w2,w3,w0,w1,w4,w39],[w62,w2,w3,w0,w1,w4,w54],[w62,w2,w3,w0,w1,w4,w34],[w62,w2,w3,w0,w1,w53,w5],[w62,w2,w3,w0,w1,w33,w5],[w62,w2,w3,w57,w1,w4,w5],[w62,w2,w3,w56,w1,w4,w5],[0xf000f00ffff0f00,w2,w3,w0,w1,w4,w5],[0xf00ffff0f000f00,w2,w3,w0,w1,w4,w5],[w14,w13,w21,w2,w3,w0,w1,w5],[w14,w13,w24,w2,w3,w0,w1,w4],[w14,w13,w2,w9,w0,w1,w4,w5],[w14,w13,w2,w3,w0,w1,w18],[w14,w242,w2,w3,w0,w1,w5],[w14,w59,w2,w3,w0,w1,w5],[w14,w147,w2,w3,w0,w1,w5],[w14,w74,w2,w3,w0,w1,w5],[w14,w148,w2,w3,w0,w1,w4,w5],[w14,w197,w2,w3,w1,w4,w5],[w14,w6,w8,w2,w0,w4,w5],[w14,w6,w7,w2,w0,w1,w4,w5],[w14,w6,w24,w2,w0,w1,w4,w5],[w14,w16,w21,w3,w0,w1,w5],[w14,w28,w2,w3,w0,w1,w4,w5],[w14,w27,w2,w3,w0,w1,w5],[w14,w8,w7,w3,w0,w1,w4,w5],[w14,w8,w24,w3,w0,w1,w4,w5],[w14,w73,w2,w3,w0,w1,w5],[w14,w68,w2,w3,w0,w1,w4,w5],[w14,w17,w2,w3,w0,w4,w5],[w14,w15,w21,w3,w0,w1,w5],[w14,w40,w2,w0,w1,w4,w5],[w14,w114,w2,w3,w0,w1,w4,w5],[w14,w46,w2,w3,w0,w1,w4,w5],[w14,w21,w2,w3,w23,w0,w1,w5],[w14,w106,w2,w3,w0,w1,w5],[w14,w52,w2,w3,w0,w1,w5],[w14,w24,w2,w3,w0,w1,w4,w12],[w14,w2,w132,w3,w0,w1,w4,w5],[w14,w2,w60,w3,w0,w1,w4],[w14,w2,w60,w3,w0,w1,w4,w5],[w14,w2,w37,w3,w0,w1,w4,w5],[w14,w2,w138,w3,w0,w1,w4,w5],[w14,w2,w43,w0,w1,w4,w5],[w14,w2,w9,w25,w0,w4,w5],[w14,w2,w9,w23,w0,w1,w4,w5],[w14,w2,w3,w83,w0,w1,w5],[w14,w2,w3,w96,w0,w1,w5],[w14,w2,w3,w0,w48,w4,w5],[w14,w2,w3,w0,w1,w18,w12],[w14,w2,w3,w0,w1,w4,w161],[w14,w2,w3,w0,w1,w39],[w14,w2,w3,w0,w1,w39,w5],[w14,w2,w3,w0,w1,w205,w5],[w14,w2,w3,w226,w1,w4,w5],[0xf0f0000afafaaaa,w2,w3,w0,w1,w4,w5],[0xf0f0000cfcfcccc,w2,w3,w0,w1,w4,w5],[w145,w13,w2,w3,w0,w1,w4],[w145,w2,w3,w0,w1,w4,w12],[0xf0f0000fffff0f0,w2,w3,w0,w1,w4,w5],[0xf0f0a0affffaaaa,w2,w3,w0,w1,w4,w5],[w13,w240,w2,w3,w0,w1,w4],[w13,w58,w2,w3,w0,w1,w4],[w13,w75,w2,w3,w0,w1,w4],[w13,w149,w2,w3,w0,w1,w4,w5],[w13,w198,w2,w3,w1,w4,w5],[w13,w6,w8,w2,w0,w4,w5],[w13,w6,w7,w2,w0,w1,w4,w5],[w13,w6,w21,w2,w0,w1,w4,w5],[w13,w16,w24,w3,w0,w1,w4],[w13,w28,w2,w3,w0,w1,w4],[w13,w27,w2,w3,w0,w1,w4,w5],[w13,w8,w7,w3,w0,w1,w4,w5],[w13,w8,w21,w3,w0,w1,w4,w5],[w13,w72,w2,w3,w0,w1,w4],[w13,w69,w2,w3,w0,w1,w4,w5],[w13,w17,w2,w3,w0,w4,w5],[w13,w15,w24,w3,w0,w1,w4],[w13,w40,w2,w0,w1,w4,w5],[w13,w115,w2,w3,w0,w1,w4,w5],[w13,w46,w2,w3,w0,w1,w4,w5],[w13,w21,w2,w3,w0,w1,w11,w5],[w13,w24,w2,w3,w22,w0,w1,w4],[w13,w107,w2,w3,w0,w1,w4],[w13,w55,w2,w3,w0,w1,w4],[w13,w2,w133,w3,w0,w1,w4,w5],[w13,w2,w61,w3,w0,w1,w4,w5],[w13,w2,w61,w3,w0,w1,w5],[w13,w2,w37,w3,w0,w1,w4,w5],[w13,w2,w139,w3,w0,w1,w4,w5],[w13,w2,w43,w0,w1,w4,w5],[w13,w2,w9,w25,w0,w4,w5],[w13,w2,w9,w22,w0,w1,w4,w5],[w13,w2,w3,w84,w0,w1,w4],[w13,w2,w3,w98,w0,w1,w4],[w13,w2,w3,w0,w48,w4,w5],[w13,w2,w3,w0,w1,w18,w11],[w13,w2,w3,w0,w1,w38],[w13,w2,w3,w0,w1,w38,w4],[w13,w2,w3,w0,w1,w203,w4],[w13,w2,w3,w0,w1,w162,w5],[w13,w2,w3,w228,w1,w4,w5],[w26,w6,w2,w0,w1,w4,w5],[w26,w16,w2,w3,w0,w1,w4,w5],[w26,w36,w2,w3,w0,w1,w4,w5],[w26,w8,w2,w3,w0,w1,w4,w5],[w26,w15,w2,w3,w0,w1,w4,w5],[w26,w7,w2,w3,w0,w1,w4,w5],[w26,w140,w2,w3,w0,w1,w4,w5],[w26,w31,w2,w3,w0,w1,w4,w5],[w26,w21,w2,w3,w0,w1,w5],[w26,w24,w2,w3,w0,w1,w4],[w26,w2,w232,w3,w0,w1,w4,w5],[w26,w2,w9,w3,w0,w1,w4,w5],[w26,w2,w9,w0,w1,w4,w5],[w26,w2,w3,w25,w0,w1,w4,w5],[w26,w2,w3,w153,w0,w1,w4,w5],[w26,w2,w3,w22,w0,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2530 [0x3b0df221e60e21e0,0x3002203b0df6b1df,0x1e03360e03e801e8,0xe800608800e81991,0x660e20e60e32e600,0x35e80e3061e80e60,0xea30051e8a0520e6,0x3d01e62ea6ecb331,0xe06e800aa05b1df0,0x20e00e2000e22e54,0x8f85b1df82e20b2e,0xe2003b0df20008f0,0x2e8a20e51e2112,0x4451e16ecb3353e4,0xb1df08b1df1e10e0,0xe25e6119b1df1017,0x1e86221772e23002,0x51e80eaae9336ea6,0x2ae61e16e93e74e4,0x74e48426e491f002,0x4e48426e681f003e,0x4a35df44010f0022,0x24488424e41e200e,0x6070f00774e6240e,0x265b5b672e60e71e,0x2e290f11224e4662,0xec2f40e2488425e4,0xc2f0e72e29c99224,0xf00224e68c2f22e,0xe61e70222d2d2204,0x99224e73f2e5b624,0x3f22e73f0e72e28c,0x43e250f11224e487,0x62e8424e4144cccc,0x21e5b0e6ae0b336e,0x40e04e40e01e26e6,0xe841e80e4ae9338e,0xe92e84e70e021e02,0x4e122e05e91f2a,0xe171e12e5b0e10e2,0x1f2ae0b2e5b23e70,0xe2114e022e15e8,0x5df0200206e10f0e,0xe02e10f01e21e0b3,0x2e0706e70f200e20,0x90f002200e7001e7,0x210e22e12e21216e,0x1e29c9c226e9c10e,0x40f770e923e9c0e7,0x70e02d2d2200206e,0x8c0e7000e200201e,0x8c0e71e28c8c226e,0x1216e50f770e923e,0x2e50f1e1cccc13e2,0xe200203e80e20e1,0x2e21203e88e0b077,0xe0b39e05e1d8e911,0xe27e95e15edc1e22,0xb03d1dfc0f403b10,0xab00f615f1df11ba,0xc7c015c4c115c5c0,0xe1b1e21b1b22ab02,0x731dfab20e3b1e20,0x2df221e60ab21eab,0x660e200e2262df16,0x2b62df2e62df2200,0xf0e7872df72e03e8,0x9f70e21e02b2672d,0xded7220e03b20e00,0x2002b2b00e22b20e,0x2182df2482df2202,0x2df70eded72e03e8,0x2002b2b02e22b298,0xab01f0f10f80df02,0xe5b2e6115e60e5b,0xe08b68a2df60ae7c,0xdf1031f8c2df31f1,0x7c7cab1df7e7cfb2,0xf66d5f0e67cf6600,0x5d2dfdd2df8b091d,0xce2df0ab1df807c0,0x6dd7cf807c018d10,0xf390df68b1e6331e,0x1ecb3e6390df813d,0xb0e7c606fcbeb1df,0x3df0191df60216c0,0xdfa0f00d02e3df26,0x1df4d1e2b0a0ff73,0xdf2d1df4d6c1df7c,0xb1e02b2beb1df5c1,0xf0e83df693df30c8,0x1cd3114a3dfab1d,0xb0e93e3df90dd7cf,0x94d2b20c0fc0f900,0x2b2b9906fcc1df0e,0x213c13c3c094d00,0xe6be3df665e7c32b,0xfe04df80f1e68b2,0xe62b5e7c504df468,0xe67c62b66dc1df0,0x33e6291df66541df,0xe14df490df68b663,0xcdc1df7c5e6490df,0xccc1df65c1df1e67,0x4ecb8b8b6e67c667,0x4df4651fb34df51f,0xfcbcb641df3ecb23,0x664df8b2013c0bf9,0xc0f274df420e54df,0xc0f993b2e2b4d4d0,0xb02b4c1df1e2bc0f,0xdf2b3b2e2b2e90ed,0xe2b790dfb74df790,0xb2c1df0edb4d2b01,0x8a4df46fdb8c1dfd,0x10ab4df000f910b1,0xf9a4df3e64d201cd,0x18b8b2e611664b4d,0xf1ecb4d2ecb1e631,0x16c6c116c6c0cb5a,0xdffc4df8b8b4d620,0x19d102e4df0207c4,0x54df520e3224d20,0x4df71e23bcbc3e83,0x80e6774e4df0e7ce,0xf83f02e7c330772e,0x805df61f1e08b083,0x3e7c0ff4df1061f,0xdf491df09906af0e,0x22dddd015cfc1315,0x22b2b2eded720e3b,0xe23221e90e70e98,0x63d0dfc15df3d0df,0xdf520e30e260e83e,0xdf71e20e7c4e8154,0xe7c77125df0e7c25,0xe20e1b0e2771e21,0x3e982831df921b1b,0x776e62a1df992292,0xcb225df771b1b5e9,0x1df24d1df276673e,0xf1eab23b3b1e820d,0xdfc35dfbd1df9d1d,0xc1df09f4dccabd35,0xf88fc1df0c1df88e,0x1dfabab1d1df3c1d,0xe84df21df1af4d9c,0xf8ab86d1df5d1df1,0x1df8141df84ddb1d,0xedd2a8f2ab2ab87d,0xc72cc1e70ecc0e71,0x5b1edd774d2b2b7c,0xfe0f660b63edd6e,0xfcbcb3e60ee0f66e,0x12e2114e61e2031d,0x92e75e4772e80e61,0xe76e641e5b2e40ae,0xb1b770e60e90ae91,0xfdfd0e20e1225511,0xe7f44df72211551,0xe22e98229fd770e2,0x3e5b33aa335fd4,0x70b905e91b1b9903,0x75e4fd722e72e95b,0xe421e5b0e48e0b2e,0xe7a32df932df772,0x7642df7711440e71,0x2df22e13e87342df,0x21e155e42df0e205,0x2df770e1af1df272,0x22e13e87852df7b5,0x1e255062df21fdfd,0xb0fb0f022115511,0x4003e40e8ab10b0f,0x7a2df41ae4c0e84e,0xd0fac2dfd0f109b4,0x1df7e4c119b2df01,0x4114c4cdd1df4ccd,0xe2df9b28f44e3f1e,0xd1df5b14c14d2df1,0x14c106d01be2df0c,0xe4331e4abdd1df5b,0x4d4fb13dfd4f49b1,0x1df1c0e1df1e1c3e,0x3dfd33df10e4c41e,0x1f853df21f16c1ed,0xe1df9e1dfab1e512,0xe1df19f4f1dfab8,0xbeaf17400d91e155,0xf1d83dfa93df30c9,0x60f3003a3dfcd1d,0x2d3df0b1abdd1df1,0x5100f00f0b190e0b,0xe1dfee1df0e0bab5,0xec00bab11550b0b1,0x445e4c35170ec0ec,0xf20f449b2e4ae3df,0xe4ff3df6420f014d,0x4496f0e45454e4c0,0x3e4faf4464f0e44c,0xf124dfe4f49b4433,0xf1e44c96f4c5e4e4,0xe44c444cee1df419,0x34dfb1f2e1c9b9b6,0xf5e1cc24df64b1fd,0x10ec9911df1c1c84,0xf71c54dfa64df9b7,0x4df6c0f0b0906a4d,0x51b2e5abab100f38,0x6e1df1e500f00f0b,0xf51b2e52e0b0ea15,0xe50a0df784df0a0d,0x9fa4e1df0eaab511,0xf019b4df0ed1dfa2,0xd000d0d0ab71060,0x794df3e4ab47100d,0x9b9b2e400447a4df,0xe1c4ab2e1c1e4300,0xf3d4df9b9b1c35f0,0x7d011e4df0714c4d,0x44df44330e4ab710,0xdf0e23bcbc222e4d,0x40e723e4df0e2fe4,0xd2f15e4c2441e80e,0xa05dfc1f109b1d2f,0xe4c0e17f4df01c1f,0xdaf1117f110b0b13,0xabab102c3d0215df,0xb82552fdfd222e1b,0xf42e1b1e0b0e20e0,0xe41a0dff15df1a0d,0xdf520e322740e5b3,0xe20e4c1e8335e44,0xe72415df0e2f25df,0xe3b1e2551e80ea0,0xb827bf0b23b3b0e2,0x81df0b0b220b23e0,0xe822f1df26f1df24,0xfbf1df1edd21b1b1,0xddd35df435dfdf1d,0xdf8839faf1dfab2d,0x1df5e1df88a6f2e1,0x16fabbe1dfabab3f,0x1df3bf1e8ab631df,0xdf8abfd1df8ab88f,0x2ab2ab89f1df8241,0x20e2d0e21eab2ebf,0xb22ab5522d222d1e,0x1f44943eab6e81ea,0xab3e40ee1f44e1fe,0xb226e41e7261dfab,0x42d15df223b3b3e0,0xe20e04e42441e81e,0xf331e834efb2e400,0x8118803000e84e2d,0xdf1e82c4e5b0e01e,0x2df8ff1df6cff80,0xb24f5b891e81e5b0,0x443a332423df35b5,0x2dfb22df7a22df26,0x223c402df302df20,0x2df7522df887f864,0xdf332ec3df3b4f72,0xdf2712df20130c93,0xdfa02df422df7322,0x44332c02df6cfb02,0xfd02dff80df643aa,0x226c26ff02dfe02d,0x512df78cf288f2b5,0x9f78cf288f2b5223,0x812df05533cbcb38,0xf622dfa12df912df,0x94488f47a4df174d,0x88f22e12df1ec0f9,0xdab0bf802dff12df,0x2dfc0fc0fb12df4,0xa02df812df202dfe,0x1dfd12dfc0fc12df,0x22df0ec0fe12dfff,0x68cf64b4df284df8,0x7122df1e00f0b0b6,0xdf602df222df8cf7,0xf00fb12dfab4d702,0x12df302dff02df00,0xdf00fc12dfb02df9,0xf122df002df022,0x522df82af645220e,0xcbc3922df7722df8,0xc22df8013043343b,0xdf3993bcbcaa33a,0x3f80dfe22df1ef8,0x1e5c12cf22df1e2c,0xdf2cd12df5c032df,0x80dfd22df885c022,0xc032df0e2cf22dff,0x5c5c132df5cab0e5,0x232dfd22df01039,0x2dfe22df40f50f23,0x288f20e00e212233,0xf71e8f22df7122df,0x3e7432d]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w26,w2,w3,w23,w0,w1,w4],[w26,w2,w3,w0,w1,w18],[w58,w2,w3,w23,w0,w1,w4],[w58,w2,w3,w0,w1,w4],[w75,w2,w3,w23,w0,w1,w4],[w75,w2,w3,w0,w1,w4],[0xf0fafaf0000aaaa,w2,w3,w0,w1,w4,w5],[0xf0fcfcf0000cccc,w2,w3,w0,w1,w4,w5],[w59,w2,w3,w22,w0,w1,w5],[w59,w2,w3,w0,w1,w5],[w147,w2,w3,w0,w1,w11,w5],[0xf0fffff0000f0f0,w2,w3,w0,w1,w4,w5],[0xf0fffff0a0aaaaa,w2,w3,w0,w1,w4,w5],[w74,w2,w3,w22,w0,w1,w5],[w74,w2,w3,w0,w1,w5],[w149,w2,w3,w23,w0,w1,w4,w5],[w148,w2,w3,w22,w0,w1,w4,w5],[w166,w2,w3,w0,w1,w4,w5],[w197,w2,w3,w22,w0,w1,w4,w5],[w197,w2,w3,w22,w1,w4,w5],[w198,w2,w3,w23,w0,w1,w4,w5],[w198,w2,w3,w23,w1,w4,w5],[w6,w28,w2,w0,w1,w4,w5],[w6,w27,w2,w0,w1,w4,w5],[w6,w8,w7,w0,w4,w5],[w6,w8,w21,w0,w4,w5],[w6,w8,w24,w0,w4,w5],[w6,w8,w2,w22,w0,w4,w5],[w6,w8,w2,w23,w0,w4,w5],[w6,w8,w2,w0,w18,w4,w5],[w6,w8,w2,w0,w4,w11,w5],[w6,w8,w2,w0,w4,w5,w12],[w6,w8,w2,w0,w4,w5,w10],[w6,w69,w7,w2,w0,w1,w4,w5],[w6,w68,w7,w2,w0,w1,w4,w5],[w6,w80,w7,w2,w0,w1,w4,w5],[w6,w79,w7,w2,w0,w1,w4,w5],[w6,w7,w2,w22,w0,w1,w4,w5],[w6,w7,w2,w23,w0,w1,w4,w5],[w6,w7,w2,w0,w1,w18,w4,w5],[w6,w7,w2,w0,w1,w4,w122,w5],[w6,w7,w2,w0,w1,w4,w11,w5],[w6,w7,w2,w0,w1,w4,w5,w121],[w6,w7,w2,w0,w1,w4,w5,w12],[w6,w7,w2,w0,w1,w4,w5,w10],[w6,w63,w2,w0,w1,w4,w5],[w6,w64,w2,w0,w1,w4,w5],[w6,w21,w2,w23,w0,w1,w4,w5],[w6,w21,w2,w0,w1,w11,w5],[w6,w21,w2,w0,w1,w5,w10],[w6,w106,w2,w0,w1,w4,w5],[w6,w52,w2,w0,w1,w4,w5],[w6,w86,w2,w0,w1,w4,w5],[w6,w24,w2,w22,w0,w1,w4,w5],[w6,w24,w2,w0,w1,w4,w12],[w6,w24,w2,w0,w1,w4,w10],[w6,w107,w2,w0,w1,w4,w5],[w6,w55,w2,w0,w1,w4,w5],[w6,w85,w2,w0,w1,w4,w5],[w6,w90,w2,w0,w1,w4,w5],[w6,w2,w22,w23,w0,w1,w4,w5],[w6,w2,w22,w0,w1,w11,w5],[w6,w2,w22,w0,w1,w5,w10],[w6,w2,w83,w0,w1,w4,w5],[w6,w2,w41,w0,w1,w5],[w6,w2,w96,w0,w1,w4,w5],[w6,w2,w23,w0,w1,w4,w12],[w6,w2,w23,w0,w1,w4,w10],[w6,w2,w84,w0,w1,w4,w5],[w6,w2,w98,w0,w1,w4,w5],[w6,w2,w76,w0,w1,w4,w5],[w6,w2,w0,w130,w1,w4,w5],[w6,w2,w0,w57,w1,w4,w5],[w6,w2,w0,w131,w1,w4,w5],[w6,w2,w0,w42,w1,w4],[w6,w2,w0,w56,w1,w4,w5],[w6,w2,w0,w82,w1,w4,w5],[w6,w2,w0,w81,w1,w4,w5],[w6,w2,w0,w1,w18,w4,w12],[w6,w2,w0,w1,w18,w11,w5],[w6,w2,w0,w1,w18,w10],[w6,w2,w0,w1,w38,w5],[w6,w2,w0,w1,w4,w39],[w6,w2,w0,w1,w4,w71,w5],[w6,w2,w0,w1,w4,w54],[w6,w2,w0,w1,w4,w34],[w6,w2,w0,w1,w53,w5],[w6,w2,w0,w1,w33,w5],[0x33333030fffff0f0,w2,w3,w0,w1,w4,w5],[0x3333ffff3030f0f0,w2,w3,w0,w1,w4,w5],[w180,w2,w0,w1,w4,w5],[0x3f3f3f3f3f3f0000,w2,w3,w0,w1,w4,w5],[w187,w2,w3,w0,w1,w4,w5],[w188,w2,w3,w0,w1,w4,w5],[w16,w28,w24,w3,w0,w1,w4,w5],[w16,w28,w3,w0,w1,w4,w5],[w16,w27,w21,w3,w0,w1,w4,w5],[w16,w27,w3,w0,w1,w4,w5],[w16,w72,w3,w0,w1,w4,w5],[w16,w73,w3,w0,w1,w4,w5],[w16,w69,w3,w0,w1,w4,w5],[w16,w68,w3,w0,w1,w4,w5],[w16,w80,w3,w0,w1,w4,w5],[w16,w79,w3,w0,w1,w4,w5],[w16,w7,w3,w0,w1,w4,w11,w5],[w16,w7,w3,w0,w1,w4,w5,w12],[w16,w7,w3,w0,w1,w4,w5,w10],[w16,w63,w3,w0,w1,w4,w5],[w16,w64,w3,w0,w1,w4,w5],[w16,w78,w3,w0,w1,w4,w5],[w16,w21,w3,w0,w82,w1,w4,w5],[w16,w21,w3,w0,w1,w4,w5,w12],[w16,w21,w3,w0,w1,w11,w5],[w16,w21,w3,w0,w1,w5,w10],[w16,w106,w3,w0,w1,w4,w5],[w16,w52,w3,w0,w1,w4,w5],[w16,w86,w3,w0,w1,w4,w5],[w16,w24,w3,w0,w81,w1,w4,w5],[w16,w24,w3,w0,w1,w4,w11,w5],[w16,w24,w3,w0,w1,w4,w12],[w16,w24,w3,w0,w1,w4,w10],[w16,w107,w3,w0,w1,w4,w5],[w16,w55,w3,w0,w1,w4,w5],[w16,w85,w3,w0,w1,w4,w5],[w16,w90,w3,w0,w1,w4,w5],[w16,w2,w3,w22,w0,w1,w11,w5],[w16,w2,w3,w22,w0,w1,w5,w10],[w16,w2,w3,w83,w0,w1,w4,w5],[w16,w2,w3,w41,w0,w1,w5],[w16,w2,w3,w23,w0,w1,w4,w12],[w16,w2,w3,w23,w0,w1,w4,w10],[w16,w2,w3,w84,w0,w1,w4,w5],[w16,w2,w3,w76,w0,w1,w4,w5],[w16,w2,w3,w0,w57,w1,w4,w5],[w16,w2,w3,w0,w42,w1,w4],[w16,w2,w3,w0,w56,w1,w4,w5],[w16,w2,w3,w0,w1,w18,w4,w12],[w16,w2,w3,w0,w1,w18,w11,w5],[w16,w2,w3,w0,w1,w18,w10],[w16,w2,w3,w0,w1,w38,w5],[w16,w2,w3,w0,w1,w4,w39],[w16,w2,w3,w0,w1,w4,w71,w5],[w16,w2,w3,w0,w1,w4,w54],[w16,w2,w3,w0,w1,w4,w34],[w16,w2,w3,w0,w1,w53,w5],[w16,w2,w3,w0,w1,w33,w5],[w173,w2,w3,w0,w1,w4,w5],[0x44444444ffff4444,w2,w3,w0,w1,w4,w5],[w178,w2,w3,w0,w1,w4,w5],[0x4444ffff44444444,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2931 [0x2df78cf211222e1b,0x2df21e5b032df2e1,0x8289f2922df4e243,0x332dfabab21b1b1e,0x35df732df532dfab,0xdfab821df2d35df2,0x2df402df8826f432,0xababa12dfb4f8851,0x32dfb12dfabc02df,0x1e8aba31dfb31df6,0x4f8ab8132dfc22df,0x8232df8341df8ab2,0x832df2432dfab2ab,0x1eab2761dffbfc8f,0x5b117717fdfd24e7,0xf7117222e170e12e,0x15e5b7142df7742d,0xdf2152df27a42df1,0xf88042dfc42dfd42,0xd32df88242dfc32d,0x42dfe32df11442df,0x842df1e8f32df225,0x1e8b32df818942df,0x2f42df2e218b42df,0x771551773e11e212,0x70b1e71124e171e1,0xefd0e0b116e5b0b,0x2df352df88652df1,0x11952df452df8875,0xfd22a52dfab552df,0x8d52dfc52df1e8fd,0x8e52df1e8252df81,0xea3efd22f52df221,0x51e86ea06e0b1e26,0xe82e406e0b1e26e4,0x2202eded74e241,0x2002022e020e02e8,0x5e82962df2f62df,0xdf7972df72272df0,0xf88862df472df572,0x562df88a62df462d,0x62df662df00c62df,0x72df1e8762df77d,0xe5b362df808172df,0x72df2e705b372df1,0xed3e2f34df20777,0xed74e21e0b8770b0,0x2006e93e833aa332,0x22e0b8290b020e1b,0xe6ae9336eaed73e,0xb2b0222e02e251e8,0xe20224e021e02202,0xeed0e9006e89291,0x2dfc72df88f72df0,0x282dfd72df8808,0xed77382df4de72df,0x8682df582df1e8ed,0x782df1e5bb72df80,0x3eed77882df7205b,0x220dddd01711770,0x2205eebabab1020,0x3eeb300331133003,0xf0fe82dfb0fd82df,0xb0fb0ff82dfddab,0x3efb1215b5b02021,0x9015b5b10e6fb2e6,0xb2e43efb04088179,0xdf03e19e7b1e80ef,0x300292df6d6d8592,0x92df3e7b2e1392df,0xb1492df11392df11,0xf12e0992df4e09e6,0xb11792df0e8d892d,0x992df0692df3e6,0x3e2df08fe30a92df,0xbf2a2df0d92dfce3,0x2df1e92df0b92df5,0xf92df1c92df23f4a,0x2dfab1df7af3a2df,0xfcd1df43f5a2df0a,0x30afd7f6a2df1a2d,0x692df2e09e3008fe,0xa2df0e09cf0015e0,0x9ba2df99dd1df999,0xdf2e19e3108fe300,0xbfa2df0e302e1192,0xe10b2df10b7cf0b0,0x300ce3d0e11b2df2,0xa2df0e6f92df30e6,0xf131f31f0e06b66f,0xefc07b2df0e06b2d,0xdf40a2df30e4311c,0xd0fd0f07b1e49a2,0x1bb2df0e1ab2df11,0x3005d5d1a2dfbe5d,0x8f6c2df0e10e00e4,0x111c2df02c2df1b,0xfe8b113c2df1010,0x8b9cf08b8b3a2df0,0xd0fd0fea2dfd0f0e,0xf06b2df0b0b8b8b3,0xc2dfd0f6b00d0fd0,0xfe9b131f31f1d0f2,0xdf19b999b5a2df00,0xf4b2df31f0e9b0b2,0x1ab2df9b9b331f31,0x31f1c2df1131f31f,0xb31f7bd0f31f31f0,0xf0ebeb6a2df04fee,0xeb1b2df10eebba2d,0xd0fd0f5b2dfd0f0e,0x2dfd0f7b2dfebeb3,0x31f31fdb2df31fbb,0xe103c2df106cf,0xf07c00d2dfed2df8,0xf2e2df9b92dfb21d,0xc92dff1f14c1dc2d,0xcc2df3d030c6b88,0xc130c7b5b5bd92df,0x3830e92df1ec2dff,0x7b31f92df83083d0,0xa2df5b315bfc17b,0xdf1900b0fbfb05d0,0xc2df8b0b6d2df1a2,0xfcb808b02a2df08c,0xdf19ec2df9b93a2d,0x5a2df4c919b14a2,0x2df99fc2df9180eb,0x2df33d2df6a2dfbc,0xe133883114e4c36d,0x411881e108803341,0x3004e7c3117a2df1,0x9911e03361e03388,0xb0e08a2df0600881,0xd9a2df15bfc115b5,0xdf0803e8b7e2df06,0xb8b000b06d0e0992,0x5eeb99008b8b9cf8,0xe9013e0a92df080,0x2df1eebba2dfebeb,0x4edc399ff1df997e,0x92edc001e1c88911,0xe96d1e9ca2df145e,0xdf30330884e6b30,0xdf1991382e6b1e78,0xd86bda2df2e6b1d2,0x884e8b3aaf6d46f6,0x2e8b1e980df33003,0xa2df1e8b88199138,0x83d008800e0b8be,0xe9bae2df18dfa2df,0x8d190e1392df1913,0x19b9b0b2df9b9b11,0x92df1915eeb0b0b1,0xdfebeb0e0b103e14,0xb0bae2df1eeb1b2,0x4e1d30b0b002df,0x1e0336001ecb880b,0x99002b2df062e0b3,0x331994e7b30e0b8d,0x8800e7b1e480df31,0xdf2e7b2d2df39930,0xf8ded1df8d97b3b2,0x33113884e9b3691d,0x308800e9b1e280df,0xe94b2df1e9b88399,0xf88fc2df884eeb31,0x312eeb1eacf3092d,0x2df2eeb3d2df3003,0x800e81080998eb5b,0xf0e806b2df08005e,0x802e8991e080362d,0x99ae2df7b2df0808,0x1e8b72df8010e088,0x8b2df1383916e800,0x1e85e96d6d8803e1,0xdf1e02e1def4f1e1,0xb2df0e00ecb884d2,0x88de3d5e1de01e19,0xe899188338803003,0xab2df15b114e8cb3,0xe81e1b32df810e81,0x2dfbb2df15b18814,0x252df8101e18187e,0xf035b30b06e5b3e8,0x3e0b1e8d17e0cb2d,0x300399defc02e5b,0xe81c4e5b1efc1088,0xd90df383fc2df2c6,0x10110300388db2df,0x31e9de4c90e8100,0x8806e813310e8030,0x80eb2df03885e2df,0xc6e0b007e0b1e00e,0xb1033030031e8de7,0x5d2df2e0de05f0e5,0xe0fb2df0e04e1c88,0x2df8816e8de05e11,0xe5b10c2df13886e,0xde8b3e90ae90e811,0x5e1de9b0e5b19e0,0x2df18810e81e10e8,0xa1df0e913e8fb11c,0xb5b00e5b88d8d993,0x2e5b0fb02c2df05,0x88d8d1e0b581df0b,0x5ec6f0e07ec6fcb8,0xdf0e00ecb886d2df,0x1e6d0c31df1e03c2,0xe024f2e6d0e9f5e0,0xf1e5b2e09ed6f6d7,0xf0e00ecb5b5b7d2d,0x8d5e01e8d1e04c2d,0x19ee6fbe0fd1df2e,0x10e1c889d2df5efb,0x6d5e11e6d5c2df0e,0xe800fe1db1df2e,0x39e2df6c2df00e83,0xc81e11e03e11e038,0xdf5efb2c7e380df9,0xe880df0e9c88cd2,0xdf1e8d1e6d7c2df,0xb89e91e5b1e81e88,0xdf5e49f0e07e49fc,0xc2df0e00ecb88dd2,0xf5e01e8d078f1e08,0xc88dae01e5b0a41d,0xdf5efb2c7e180df8,0xe580df0e8c880e2,0xdf1e8d1e6d9c2df,0xc89e91e5b1e81e58,0x1e59f12e817e59f1,0xdf0e10e1c881e2df,0x2e153f1e11e6dac2,0x6d6dae144f1e11e8,0xf8e0b3e5b33aa335,0xa3352e0b5b5b0e71,0x880ea1f8e93e833a,0xbc4e3de2df2e32e9,0xe2df30e5b2e8330e,0x5e31e5b1e804fe3e,0x33aa33585b8fe2df,0xaa100101103003e8,0x2f2df43e882fdbdb,0x27f2df03e15e7b88,0xf2df3004f2df3b3b,0x6f2df115f2df5e15,0x2e0af2df4e05e6b1,0x18f2df0e1b9f2df1,0xbf2df00af2df0e01,0x7b449b9bdbc13df0,0x2df003df0ecb447e,0xef2dfcbe13dfcbdf,0xdfef2df40e7b1ead,0x8b791dfff2df40e1,0xcb7e6b6aa713df8b,0x3df40e6b303df2e,0xb0dff13df4103df2,0xeb1df303df60e6b5,0x67e1dd11df403df6,0xe1d6334ecb113df,0xe61e1df603df8af6,0x2e1cc03df47edc40,0x6f803df0edc0e433,0x3668e7c464475f40,0x60e7c6213df44ecb,0x1c3448e4ca6c41df,0x40e4c0e4d03df62e,0x6b60e3d2e6db425f,0x6b03df0e3d642ecb,0x1ecb7b40efc2e4aa,0xbdb4e03df0efc0e4,0x3df23a8b6b03df2d,0xdba944df33a9b4e0,0x1c221e4dba03dfdb,0xe4c441edb40e34e,0x1ecb0e34ecb221e6,0x442e5d2e40e7c644,0xd441e60e0c4503df,0x64313df6413df0e5,0xb8b6366b44513df4,0x3df6313df474df38,0xe8b880e390df3690,0xf7d6b303dfb03df3,0x8bdb0df803df413d,0xdf390df667d7d0e,0xa403dfa0eeb2ea39,0xa0eeba40ea513dfa,0xf202df390df390df,0x22dc2e4390df390d,0xedc441edb44a3311,0xac74df2ea44db7d0,0xe6ba442e6b61e86b,0xa228ba223eadb7d0,0xad0e8ba441e8b34e,0xdf584df39b9b43ad,0xed4f34703df4413,0x2dfe03df3e9b5b5b,0x9d7b603df313dfef,0xf449d9d0e9bbb0df,0xfdb0eeb2edbd4fd4,0xedb513dfdbdbff2d,0xd4fd4fdb0eebdb60,0xcb2e6d4fd4f302df,0xe1d6332ecb2ea0e,0x7ba984df2ea66a9d,0xe7ba33660e7b2ea,0xe9b221eadbdba9d,0x9ba331ecb32ea0e9,0xa22ebac84df2ea0e,0xeeba3eebcf2df2e,0x8fb03df2c4df202,0xdba0e4df702462df,0xc4df29223c72dfdb,0x4df226e68c86f3a3,0xf1ea44a0e68e1c4c,0x3df5c4df2170e91,0xd4df217c32dff7fe,0x70b773352dfaadbe,0xf2239ce8f3a6c4df,0xf2235d4df23a0c4d,0x2cf613df3a02cd4d,0x6e1c7c4df223e434,0xe81f1edb1e4a4e6,0x17dd4df2236d4df2,0xdf24343cfa13df3a,0x4a1df313df14b7d4,0x413df04b8d4df77d,0xc4df222e47d681df,0x400ecbe35df4ecb8,0x3df0ea44a1e47d22,0xcf441e10f440ea51,0x772e67d4402df7df,0x1e64d776ecb9c4df,0x61e70f66db2ecbdb,0xf222e469d2e1df9d,0xa5e4ab222e1cbc4d,0xf7d41e90f1e4aa44,0x2239d4df247d0c1d,0xdf23e9c343afd4df,0xad4dfec4df9c2545,0xf1e9c1e9d9222e9c,0x9d9d7d7d0e9cf03d,0xc4df222e60e9cc2f,0x1e9d0662d2d4ecbf,0xcb813df2ecbdb1e6,0x6b7f60e40f66dbcb,0xf8c2645df23e8c9d,0x9222e8cbd4df2d4d,0xe8c013df1e8c1e9d,0xe8c73f9d9d7d7d0,0x222e1c3d4df222e4,0xa1e4144cccc4417d,0xf0e4b13df0e4aa44,0x18e7b7d454f40e50,0xdf1e7b2302203003,0x1df9d0e7bad7b023,0xee0b226e6f5f9d3e,0x3300308e6b0e0b9d,0x123df6b6b1771322,0x1df7d0e6b9a0df6b,0xdee9226e4c9f7d1c,0xe97]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w213,w2,w37,w3,w0,w1,w4,w5],[0x4f4f44444f4f4444,w2,w3,w0,w1,w4,w5],[w212,w2,w37,w3,w0,w1,w4,w5],[0x4f4f4f4f44444444,w2,w3,w0,w1,w4,w5],[w183,w2,w3,w0,w1,w4,w5],[w184,w2,w3,w0,w1,w4,w5],[0x50500000f0f00000,w28,w2,w3,w0,w1,w4,w5],[0x50500000f0f0f0f0,w2,w151,w3,w0,w1,w4],[0x50500000f0f0f0f0,w2,w3,w0,w1,w4,w5],[0x50500000ffff0000,w2,w60,w3,w0,w1,w4],[0x5050505050500000,w2,w3,w76,w0,w1,w4,w5],[w36,w52,w3,w0,w1,w4,w5],[w36,w55,w3,w0,w1,w4,w5],[w36,w90,w3,w0,w1,w4,w5],[w36,w2,w3,w22,w0,w1,w11,w5],[w36,w2,w3,w22,w0,w1,w5,w10],[w36,w2,w3,w83,w0,w1,w4,w5],[w36,w2,w3,w41,w0,w1,w5],[w36,w2,w3,w23,w0,w1,w4,w12],[w36,w2,w3,w23,w0,w1,w4,w10],[w36,w2,w3,w84,w0,w1,w4,w5],[w36,w2,w3,w76,w0,w1,w4,w5],[w36,w2,w3,w0,w57,w1,w4,w5],[w36,w2,w3,w0,w42,w1,w4],[w36,w2,w3,w0,w56,w1,w4,w5],[w36,w2,w3,w0,w1,w18,w4,w12],[w36,w2,w3,w0,w1,w18,w11,w5],[w36,w2,w3,w0,w1,w18,w10],[w36,w2,w3,w0,w1,w38,w5],[w36,w2,w3,w0,w1,w4,w39],[w36,w2,w3,w0,w1,w4,w71,w5],[w36,w2,w3,w0,w1,w4,w54],[w36,w2,w3,w0,w1,w4,w34],[w36,w2,w3,w0,w1,w53,w5],[w36,w2,w3,w0,w1,w33,w5],[w101,w90,w2,w3,w0,w1,w4,w5],[w101,w2,w3,w0,w1,w4,w5],[0x5050505055555050,w2,w3,w0,w57,w1,w4,w5],[0x50505050f0f05050,w2,w3,w0,w1,w4,w5],[w28,w8,w3,w0,w1,w4,w5],[w28,w72,w2,w3,w0,w1,w4,w5],[w28,w15,w24,w3,w0,w1,w4,w5],[w28,w15,w3,w0,w1,w4,w5],[w28,w7,w2,w3,w0,w1,w4,w5],[w28,w7,w2,w3,w1,w4,w5],[w28,w31,w3,w0,w1,w4,w5],[w28,w21,w2,w3,w0,w1,w4,w5],[w28,w24,w2,w49,w3,w0,w1,w5],[w28,w24,w2,w3,w0,w1,w4,w12],[w28,w24,w2,w3,w0,w1,w4,w10],[w28,w24,w2,w3,w0,w1,w65,w5],[w28,w55,w2,w3,w0,w1,w4,w5],[w28,w2,w49,w3,w0,w1,w4,w5],[w28,w2,w49,w3,w0,w1,w5],[w28,w2,w60,w3,w0,w1,w4],[w28,w2,w9,w0,w1,w4,w5],[w28,w2,w3,w22,w0,w1,w4,w5],[w28,w2,w3,w0,w81,w1,w4,w5],[w28,w2,w3,w0,w1,w4,w65,w5],[w28,w2,w3,w0,w1,w4,w204,w5],[w28,w2,w3,w0,w1,w4,w11,w5],[w28,w2,w3,w0,w1,w4,w5],[w28,w2,w3,w0,w1,w4,w12],[w28,w2,w3,w0,w1,w4,w10],[w28,w2,w3,w0,w1,w65,w5],[0x50505050ffff5050,w2,w3,w0,w1,w4,w5],[0x5050555550505050,w2,w3,w0,w56,w1,w4,w5],[0x5050f0f000000000,w27,w2,w3,w0,w1,w4,w5],[0x5050f0f00000f0f0,w150,w2,w3,w0,w1,w5],[0x5050f0f00000f0f0,w2,w3,w0,w1,w4,w5],[0x5050f0f050505050,w2,w3,w0,w1,w4,w5],[w27,w8,w3,w0,w1,w4,w5],[w27,w73,w2,w3,w0,w1,w4,w5],[w27,w15,w21,w3,w0,w1,w4,w5],[w27,w15,w3,w0,w1,w4,w5],[w27,w7,w2,w3,w0,w1,w4,w5],[w27,w7,w2,w3,w1,w4,w5],[w27,w31,w3,w0,w1,w4,w5],[w27,w21,w2,w50,w3,w0,w1,w4],[w27,w21,w2,w3,w0,w1,w4,w66],[w27,w21,w2,w3,w0,w1,w11,w5],[w27,w21,w2,w3,w0,w1,w5,w10],[w27,w52,w2,w3,w0,w1,w4,w5],[w27,w24,w2,w3,w0,w1,w4,w5],[w27,w2,w61,w3,w0,w1,w5],[w27,w2,w50,w3,w0,w1,w4],[w27,w2,w50,w3,w0,w1,w4,w5],[w27,w2,w9,w0,w1,w4,w5],[w27,w2,w3,w23,w0,w1,w4,w5],[w27,w2,w3,w0,w82,w1,w4,w5],[w27,w2,w3,w0,w1,w4,w5],[w27,w2,w3,w0,w1,w4,w5,w66],[w27,w2,w3,w0,w1,w4,w5,w206],[w27,w2,w3,w0,w1,w4,w5,w12],[w27,w2,w3,w0,w1,w4,w66],[w27,w2,w3,w0,w1,w11,w5],[w27,w2,w3,w0,w1,w5,w10],[w92,w2,w3,w0,w1,w4,w5],[0x5050ffff00000000,w2,w61,w3,w0,w1,w5],[0x5050ffff50505050,w2,w3,w0,w1,w4,w5],[w8,w69,w7,w3,w0,w1,w4,w5],[w8,w68,w7,w3,w0,w1,w4,w5],[w8,w80,w7,w3,w0,w1,w4,w5],[w8,w79,w7,w3,w0,w1,w4,w5],[w8,w7,w3,w22,w0,w1,w4,w5],[w8,w7,w3,w23,w0,w1,w4,w5],[w8,w7,w3,w0,w1,w18,w4,w5],[w8,w7,w3,w0,w1,w4,w122,w5],[w8,w7,w3,w0,w1,w4,w11,w5],[w8,w7,w3,w0,w1,w4,w5,w121],[w8,w7,w3,w0,w1,w4,w5,w12],[w8,w7,w3,w0,w1,w4,w5,w10],[w8,w63,w3,w0,w1,w4,w5],[w8,w64,w3,w0,w1,w4,w5],[w8,w21,w3,w23,w0,w1,w4,w5],[w8,w21,w3,w0,w1,w11,w5],[w8,w21,w3,w0,w1,w5,w10],[w8,w106,w3,w0,w1,w4,w5],[w8,w52,w3,w0,w1,w4,w5],[w8,w86,w3,w0,w1,w4,w5],[w8,w24,w3,w22,w0,w1,w4,w5],[w8,w24,w3,w0,w1,w4,w12],[w8,w24,w3,w0,w1,w4,w10],[w8,w107,w3,w0,w1,w4,w5],[w8,w55,w3,w0,w1,w4,w5],[w8,w85,w3,w0,w1,w4,w5],[w8,w90,w3,w0,w1,w4,w5],[w8,w2,w3,w22,w0,w1,w11,w5],[w8,w2,w3,w22,w0,w1,w5,w10],[w8,w2,w3,w83,w0,w1,w4,w5],[w8,w2,w3,w41,w0,w1,w5],[w8,w2,w3,w23,w0,w1,w4,w12],[w8,w2,w3,w23,w0,w1,w4,w10],[w8,w2,w3,w84,w0,w1,w4,w5],[w8,w2,w3,w76,w0,w1,w4,w5],[w8,w2,w3,w0,w57,w1,w4,w5],[w8,w2,w3,w0,w42,w1,w4],[w8,w2,w3,w0,w56,w1,w4,w5],[w8,w2,w3,w0,w1,w18,w4,w12],[w8,w2,w3,w0,w1,w18,w11,w5],[w8,w2,w3,w0,w1,w18,w10],[w8,w2,w3,w0,w1,w38,w5],[w8,w2,w3,w0,w1,w4,w39],[w8,w2,w3,w0,w1,w4,w71,w5],[w8,w2,w3,w0,w1,w4,w54],[w8,w2,w3,w0,w1,w4,w34],[w8,w2,w3,w0,w1,w53,w5],[w8,w2,w3,w0,w1,w33,w5],[w172,w2,w3,w0,w1,w4,w5],[0x55005500ffff5500,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2496 [0x1c4df0d4df8b8b2,0x33226e6e41dfb9f,0x9b3ecb1771033030,0x63f1db4df4d4df0e,0x22030033226e455f,0x3e15e7b0e1c4e40,0x623df3b3b2923df,0xf0e1552e1723df30,0x5e6b1823df11723d,0x23df12e0c23df4e0,0x1e6b11a23df0e1bb,0xb20d23df00c23df0,0x90e23df16cd43df0,0x1e10e4330e91e7b6,0x1e7b09900f00f990,0x903e15e7b1e91991,0xe7b32e900991b1b9,0xb2e612e69911913,0xb64e0b93e1d4e0b6,0x94dfecec5e34df80,0xf1e6b2277ea4df7c,0x3b3b20e6b56b624d,0x57f0d2c1df0d8e6b,0x7b57b724df1e7b77,0xe1df6c6e7b0e1b2e,0x24df1eeb221cf6c4,0xbeb3b3b20eeb5eb8,0xbeb33220eeb0e1be,0xa4df72b08924df8e,0x708a24df8562df2b,0x2df425b4df7ca4df,0x19925113b24df8d7,0xf44f4ff4f2e48c23,0x42d15df244c24d,0x2e4144eded4e1c55,0xdf217d24df81ecb2,0xe24df8d32df75994,0x476b4df2a94df217,0x5003f24df5b452df,0x34df89c730b700b,0xea4df7c94df25223,0x40b7022b134df877,0x4234df4405f05f3e,0xecb10e4225df4455,0x1ecb22e4004fdfd4,0x4df8419925334df8,0xb6c5a1df59214b43,0xdf0b72b04b534df5,0x44c6fc6f2e46c781,0x45df4ecb54634df,0xf6c41b1b24400ecb,0x6c6c1ecb22e47b4d,0x4b4f6ce61dfcbcb4,0x4df66d6fd6f2e66c,0xcb145df4ecb2b673,0x6fa4df6c62e6c00e,0x6c5e1df6c1ecb72e,0x34df44e6fe6f2e46,0xfab43b3b23e1c548,0xe4635df44abd94d,0x3c1df0d1e1c22e41,0x2217508934df840d,0x9c380df380df0e9c,0x23e9c3c9ca34df9c,0x2e6cf94df99c3b3b,0x9c22e9c3b4df0b9c,0x4df6649f49f2e61e,0x662d2d4ecb2b6b3,0x22e64b4df6c62e6c,0x1dfcbcb66c6c1ecb,0x80df0e8c226ccbf4,0xcc34df8c8c180df1,0xf98c3b3b23e8c3c8,0xb4df0b8c2e6c1a4d,0x59f2e41e8c22e8c1,0x3e1c54d34df4459f,0x4417a4df0d43b3b2,0xd1c1c22e4144cccc,0xd1c62f1c1c0e40d0,0x221e51b2b0d0d220,0xe0d330030ea33aa3,0xdf1e6c330d433df1,0xcf2df233df36c533,0x33df133df333df55,0x640e0b7025092df6,0x306633660300356e,0xf6c1ecb1e6336626,0xf01e17b7b66c6e1d,0x33df300933dfc33d,0xdf117b192dfae7ba,0xb0b01b33df11a33,0xf4316c0b0b1900b0,0x33df7b9b9b2b224d,0xb44ad1e7b3344ade,0xf6043df343df67b7,0xdf6e7b143df6424d,0x3df40ecc0df7bf33,0xa91df243df419f14,0x57b16c32bec53135,0x50e7b10e315443df,0xb7ea443df2b543df,0x43df03e1c2b2b0e7,0x7b743df300643df9,0x1843df11743df16e,0x43df16c303b06c20,0xe4d184df0b394dfa,0xb1e1184df484df1,0x2df110b284df0b2b,0x531e0b484df2b260,0x21e51b2b884df7b,0x3df16c694bf494df,0x3df2b662bb91df05,0x70f70f63b494df95,0xf70f70f0070f0edb,0xb43df9594df9f43d,0xf2df043df294df4d,0xf933df643df2b2bd,0xdfc43df733dfe43d,0xd8e1dff43df4d292,0x3e11e7b6c6c1e7b4,0xf0b2b4df0b153df6,0xc13e7b294df6b43d,0x15e7b1121f21f116,0x43df0e2c553df03e,0x6e7b2e1353df300c,0x1453df11353df11,0x11653df16c602021,0xe23df6c0e1394df2,0xb21e21f0b0494df2,0x26c12b2b12b222b2,0xe15e7b0e21f0b2b0,0x43df3b3b2953df03,0x16c18e7b0e6c300d,0xfa53df9111b716c1,0x3df0e1594df9f43d,0xa1df443dfef2df14,0x353dfa33df743dfd,0xe2b21f21f11392df,0x6c6021f053df21f2,0x43df4b4df6c253df,0xf843df2b2bff2df2,0x53df21fa43dfb33d,0xe21f653df492df4,0xf8c24b0e21f702df,0xb0b73f8873f884d,0x4dfd43df8c0b0b8c,0x3df4b2a53df0b049,0xdf343df2b4df0b15,0x3dfea1df543df003,0x92df553dfc33df94,0xf0b9e1dfa53df0b5,0x335e0b006e621f21,0xb6c0b65e1d35e0b,0xf00d99423199252e,0xe0b4c53df40b373d,0xf0b0b13e02e6b330,0xb0b010b0bc0fc0,0x32e0b4e0be6b0b0b,0x6b10b0b1b1b0b0b1,0x356e40b0b000b03e,0x4334413342243300,0x4c1df0d1e1c1e414,0x63df2e06b6b40d,0xb11e53dff53df10e,0x63df006b692df7e6,0xb19910163df000,0x4df8b8b6300d9919,0x65b0df363df6b5d1,0x6b555b0df1e6b336,0x63df40e6b763df0e,0x3e6b524df4563df6,0xf60edc0df6b463df,0xf863df65c1df763d,0x6b00d53c3530321b,0xe6b00e302ba63df5,0xe5963df2ba63df50,0x63df4ecb553e6b03,0x1b63dfc63df10e0d,0x3df00d63df03e6b1,0xab074df93a4df0e6,0xdf30e959374df71e,0xdf9590e0074df374,0xb6b23802df009174,0x16c711e5a74df2b3,0x1e6bf63df00d11b3,0x73df43e01e6b0d0d,0xdf4073df90a4df91,0xfa0f000d03e6b694,0x4dfd73df544500a0,0xf0ea90f90f41b4a,0xb573df90f90f119,0xdfab073df0b5a4df,0xf55103df563df694,0xdf473dfe53dfb63d,0xfab792df273dff23,0x440b7ab6c1df573d,0x673df00d13f4a4df,0x73df4e05e6b121df,0xdf0e5c873df12e09,0x973df006e6b11273,0xd17499010a73df00,0x3a4df70e0b73df00,0xe0d4e05e6b0d00,0x73df0e1bd73df10e,0x900d000d05e6b113,0xea0f14a4df9c53df,0x99a0f00e57255701,0x74df9c74b0ea0f51,0x99c99c2f5b5bc2fa,0x3df4b7e73df9c9c9,0x4df373df0a4df917,0x3df203df663df14a,0x53dfc63dffa1df96,0x73df9892df873dff,0x3b2a0fa0f97c1dfe,0xb573dfe73df0b2e0,0x303df763df5a4df0,0xfd63df0b1dfa63df,0x992df973df063d,0x73dfa0f2e5a0fa0f,0xf0d773df0d41a0f6,0x55403df863df7a4d,0xff63df163dfe63df,0x73dfa92dfa73dfa0,0x350ea0f0bf0ea0fb,0x383df2e00e433aa3,0x83df2e1283df12e0,0x383df2e055503df1,0x83df1011283df100,0xc4e9492e402e4114,0x16e4942e9000b3ed,0xedc1e43344038e91,0x793df30c2e9490d3,0x30cb92df02bc83df,0x92df15983dfb93df,0xf0883df56bb44dfc,0x83df57bc44dfd92d,0x92df0e022e92df1a,0xf10e00a2df0e177f,0x83dff83df30c1a2d,0xa2df602b32a2df08,0x2df1a83df0c8b8b3,0xc9b9b5a2df41534a,0xdfb83df10844df30,0x411f83df6a2df783,0xe10e00e4331e5224,0x2660014c7a2df141,0x600113ecb331e2b2,0xa2df0e107c8a2df0,0x8b0b0bf93df060f9,0xb060f0063df01e,0x60f0e08b9cf8b8b0,0x63df03eeb0b0b90e,0x2dfebeb004011e01,0x2df99f93df0ebba,0x112e0443e92e499a,0xe960f1dcca2df14,0xb6b954df6baa0b0b,0xa2df1e6b113e0226,0x8c1df60f780df6bd,0x5522aa0b0b2bf60f,0x8b110e0505335522,0xe0980df8bea2df1e,0x992a3df1cdfa2df0,0x1cd191a33df11e9b,0xd0e19b0b2df9b9b1,0x33df13eeb990b0ec,0xdfebeb0e0b101e1b,0xf0b0b2a3df1eb1b2,0x773edb000b0bb02d,0xb2df0600332ecb0b,0x7baa990e0bcd01d2,0x1e1777b7ba54df,0xdf7b3b2df1e7b33,0x99c91dfcd29fcd48,0x50533771e2b22aa,0xf9b4b2df1e9b330e,0xbb54dfebaa99280d,0x33dfb83df7722ebe,0xb5b2df1eeb331e01,0x62df6b2df002acfe,0x3df0194df70208f6,0x223e72df07b2df2a,0x8e686f8c8b2df0e9,0xf000e10e5c54df22,0xf9b2df046e1cd83d,0xe32dfab2df117091,0x93df1f84df217f7f,0xb773552df1bb2dff,0x223e8f9ccb2df0e0,0xb83dfd54df2754df,0x2c64df223db2df3,0xf2cfeb2df03d93df,0xe1e54df224e4002c,0x2e4cbe83df3ecb1,0x223081ffb2df042e,0xdf13e93df17d64df,0xf114b003cf3cf0c2,0x4b60f6a1df1c2d,0x4e460f881df2c2df,0x45df440e5f54df22,0x4f83dfcd22400e42,0xf0400cdcd441e01e,0xdfcda7f0010f3c2d,0x4df774e6cd0e0c02,0xb093df4d774ecb06,0x4c2df0600dddd4ec,0xe41e0be1dfcd070f,0x1ab22455264df224,0x1abab11e4293df1e,0x60f190f5c2df141e,0x94df2231e19c1df,0xe9c036c2df31a3df,0xd9220e9c564df224,0xb992e9c593df1ec,0xdf9c7c2df1e9c0b,0x2ecb664df224e6cb,0x693df1ecd0e02d2d,0xf0600cdcd6604ecb,0xd0051df0040f8c2d,0xe8c964df224e8cc,0x2e8c993df1ecd922,0xc9c2df1e8c0b0b99,0xa64df224e4ab0df8,0x1cccc44160f22455,0xf60f11e4a93df0e,0x50fac2df12e40e16,0x318e7b60f114f11,0xb6a3df3723022030,0xdce1dfcd480df1e7,0xdee0b226e6d91dfc,0xe0bc]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w177,w2,w3,w0,w1,w4,w5],[0x5500ffff55005500,w2,w3,w0,w1,w4,w5],[w113,w85,w3,w0,w1,w4,w5],[w113,w2,w3,w23,w0,w1,w4,w12],[0x55550000f5f5f0f0,w2,w3,w0,w1,w4,w5],[w72,w15,w3,w0,w1,w4,w5],[w72,w24,w2,w3,w0,w1,w4,w12],[w72,w2,w3,w0,w81,w1,w4,w5],[w72,w2,w3,w0,w1,w4,w12],[0x5555505050505050,w2,w3,w0,w1,w4,w71,w5],[w142,w2,w3,w0,w1,w4,w5],[w112,w86,w3,w0,w1,w4,w5],[w112,w2,w3,w22,w0,w1,w11,w5],[w174,w24,w2,w3,w0,w1,w4],[0x55555555ffff0000,w24,w2,w3,w0,w1,w4],[w179,w21,w2,w3,w0,w1,w5],[0x5555f5f50000f0f0,w2,w3,w0,w1,w4,w5],[w73,w15,w3,w0,w1,w4,w5],[w73,w21,w2,w3,w0,w1,w11,w5],[w73,w2,w3,w0,w82,w1,w4,w5],[w73,w2,w3,w0,w1,w11,w5],[w141,w2,w3,w0,w1,w4,w5],[0x5555ffff55550000,w21,w2,w3,w0,w1,w5],[w93,w7,w3,w0,w1,w4,w5],[w93,w3,w0,w1,w4,w5],[w244,w46,w2,w3,w0,w1,w4,w5],[0x5f0f55005f0f5500,w2,w3,w0,w1,w4,w5],[w243,w46,w2,w3,w0,w1,w4,w5],[0x5f0f5f0f55005500,w2,w3,w0,w1,w4,w5],[0x5f5f00000f0f0000,w114,w2,w3,w0,w1,w4,w5],[w69,w68,w2,w3,w0,w1,w4,w5],[w69,w15,w3,w0,w1,w4,w5],[w69,w7,w3,w0,w51,w1,w4,w5],[w69,w2,w3,w23,w0,w1,w4,w5],[0x5f5f0f0f00000000,w115,w2,w3,w0,w1,w4,w5],[0x5f5f0f0f55550000,w2,w3,w0,w1,w4,w5],[0x5f5f50505f5f5050,w7,w2,w3,w0,w1,w4,w5],[0x5f5f50505f5f5050,w2,w3,w0,w1,w4,w5],[0x5f5f55550f0f0000,w2,w3,w0,w1,w4,w5],[w68,w15,w3,w0,w1,w4,w5],[w68,w7,w3,w0,w51,w1,w4,w5],[w68,w2,w3,w22,w0,w1,w4,w5],[0x5f5f5f5f50505050,w7,w2,w3,w0,w1,w4,w5],[0x5f5f5f5f50505050,w2,w3,w0,w1,w4,w5],[w89,w7,w2,w3,w0,w1,w4,w5],[w89,w2,w3,w0,w1,w4,w5],[w17,w7,w3,w0,w4,w5],[w17,w21,w3,w0,w4,w5],[w17,w24,w3,w0,w4,w5],[w17,w2,w3,w22,w0,w4,w5],[w17,w2,w3,w23,w0,w4,w5],[w17,w2,w3,w0,w18,w4,w5],[w17,w2,w3,w0,w4,w11,w5],[w17,w2,w3,w0,w4,w5,w12],[w17,w2,w3,w0,w4,w5,w10],[w15,w80,w3,w0,w1,w4,w5],[w15,w79,w3,w0,w1,w4,w5],[w15,w7,w3,w0,w1,w4,w11,w5],[w15,w7,w3,w0,w1,w4,w5,w12],[w15,w7,w3,w0,w1,w4,w5,w10],[w15,w63,w3,w0,w1,w4,w5],[w15,w64,w3,w0,w1,w4,w5],[w15,w78,w3,w0,w1,w4,w5],[w15,w21,w3,w0,w82,w1,w4,w5],[w15,w21,w3,w0,w1,w4,w5,w12],[w15,w21,w3,w0,w1,w11,w5],[w15,w21,w3,w0,w1,w5,w10],[w15,w106,w3,w0,w1,w4,w5],[w15,w52,w3,w0,w1,w4,w5],[w15,w86,w3,w0,w1,w4,w5],[w15,w24,w3,w0,w81,w1,w4,w5],[w15,w24,w3,w0,w1,w4,w11,w5],[w15,w24,w3,w0,w1,w4,w12],[w15,w24,w3,w0,w1,w4,w10],[w15,w107,w3,w0,w1,w4,w5],[w15,w55,w3,w0,w1,w4,w5],[w15,w85,w3,w0,w1,w4,w5],[w15,w90,w3,w0,w1,w4,w5],[w15,w2,w3,w22,w0,w1,w11,w5],[w15,w2,w3,w22,w0,w1,w5,w10],[w15,w2,w3,w83,w0,w1,w4,w5],[w15,w2,w3,w41,w0,w1,w5],[w15,w2,w3,w23,w0,w1,w4,w12],[w15,w2,w3,w23,w0,w1,w4,w10],[w15,w2,w3,w84,w0,w1,w4,w5],[w15,w2,w3,w76,w0,w1,w4,w5],[w15,w2,w3,w0,w57,w1,w4,w5],[w15,w2,w3,w0,w42,w1,w4],[w15,w2,w3,w0,w56,w1,w4,w5],[w15,w2,w3,w0,w1,w18,w4,w12],[w15,w2,w3,w0,w1,w18,w11,w5],[w15,w2,w3,w0,w1,w18,w10],[w15,w2,w3,w0,w1,w38,w5],[w15,w2,w3,w0,w1,w4,w39],[w15,w2,w3,w0,w1,w4,w71,w5],[w15,w2,w3,w0,w1,w4,w54],[w15,w2,w3,w0,w1,w4,w34],[w15,w2,w3,w0,w1,w53,w5],[w15,w2,w3,w0,w1,w33,w5],[w40,w2,w22,w0,w1,w4,w5],[w40,w2,w23,w0,w1,w4,w5],[w40,w2,w0,w1,w18,w4,w5],[w40,w2,w0,w1,w4,w11,w5],[w40,w2,w0,w1,w4,w5,w12],[w40,w2,w0,w1,w4,w5,w10],[w80,w7,w2,w3,w0,w1,w11,w5],[w80,w7,w3,w0,w51,w1,w4,w5],[w80,w2,w3,w0,w1,w122,w5],[w80,w2,w3,w0,w1,w11,w5],[w80,w2,w3,w0,w1,w5,w10],[0xa0a00000a0a0a0a0,w2,w3,w0,w1,w4,w5],[0xa0a00000aaaaaaaa,w2,w3,w0,w1,w4,w5],[0xa0a00000f0f00000,w114,w2,w3,w0,w1,w4,w5],[w182,w2,w3,w0,w1,w4,w5],[w108,w7,w2,w3,w0,w1,w5],[w108,w2,w3,w0,w1,w5],[w79,w7,w2,w3,w0,w1,w4,w12],[w79,w7,w3,w0,w51,w1,w4,w5],[w79,w2,w3,w0,w1,w4,w121],[w79,w2,w3,w0,w1,w4,w12],[w79,w2,w3,w0,w1,w4,w10],[0xa0a0a0a00000a0a0,w2,w3,w0,w1,w4,w5],[w165,w2,w3,w76,w0,w1,w4,w5],[w165,w2,w3,w0,w1,w4,w5],[w7,w109,w2,w3,w0,w1,w4],[w7,w31,w3,w0,w1,w4,w11,w5],[w7,w31,w3,w0,w1,w4,w5,w12],[w7,w31,w3,w0,w1,w4,w5,w10],[w7,w21,w2,w3,w0,w1,w11,w5],[w7,w52,w3,w0,w1,w4,w5],[w7,w24,w2,w3,w0,w1,w4,w12],[w7,w55,w3,w0,w1,w4,w5],[w7,w90,w3,w0,w1,w4,w5],[w7,w2,w9,w0,w1,w4,w11,w5],[w7,w2,w9,w0,w1,w4,w5,w12],[w7,w2,w9,w0,w1,w4,w5,w10],[w7,w2,w3,w22,w0,w1,w11,w5],[w7,w2,w3,w22,w0,w1,w5,w10],[w7,w2,w3,w83,w0,w1,w4,w5],[w7,w2,w3,w41,w0,w1,w5],[w7,w2,w3,w96,w0,w1,w4,w5],[w7,w2,w3,w96,w1,w4,w5],[w7,w2,w3,w23,w0,w1,w4,w12],[w7,w2,w3,w23,w0,w1,w4,w10],[w7,w2,w3,w84,w0,w1,w4,w5],[w7,w2,w3,w98,w0,w1,w4,w5],[w7,w2,w3,w98,w1,w4,w5],[w7,w2,w3,w76,w0,w1,w4,w5],[w7,w2,w3,w0,w130,w1,w4,w5],[w7,w2,w3,w0,w57,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2464 [0x7713223300308e6b,0xf780df1e6b8a3df1,0x4321df60fac1df60,0xa220e960fee9226e,0x222e9b1b1b3e922a,0xbf32dfe84df21799,0x91b1b990300318e7,0x399de1df95e7b35e,0x6334eb6f714df61e,0xb6f661daa3df1d2e,0xee1dfba3df9afb6f,0xb20b10b0b40eb6f,0xf91b790b0110b220,0xfba3df00f3e9354d,0xf0e9331df0e9603d,0x23175021e911251d,0xb5e0b001433aa377,0x3dfca3df35e0b3b3,0xf0e0bda3df0b0b70,0xa2e0bfa3df0bea3d,0x33ea3b3b1e0b221e,0x2df084df2020b0ea,0xf1b3df331e1b76,0x12b3df1b10b3df0e,0xb1e1b3e7b13b3df,0xedb4b3df611330e6,0xf331e3b0b610e615,0xb05b3df0ec0f6b3d,0xe6b08b3df07b3df3,0x1b1b0b0b137e0b0e,0xbbc1df0b5e6b0b0b,0xedc214df41e30b0,0xdcab3dfdc4e43344,0xf4cc1dfbb3dfdc44,0x9221929099464494,0x44df0b3b290b0b00,0xfbb3df00c0f1e0b1,0xb0b33f0e0b803d,0x3aa3221e0b72f0b0,0x91ec0f038e911043,0x3df99903dfcb3df9,0xeb3df9fb3df0e9db,0xf41e00e491e3b2e9,0xe39400e405ea0c3d,0xdf226c3df01feac1,0x35c3df777c3df4c3,0x3df222c3df6eac4e,0xe39c3df773c3df8c,0xc3df5e31e71e204f,0x854df764df2272a,0x14e033226e6131df,0x54dfb64df71e0177,0x30033226e407f15,0xd21df013c25e1022,0x3e350ec13c13c3c0,0x2e6814df42e67c7c,0x6fb6f667cfc3df7c,0x344df75b6f351dfb,0xc75501717734c3df,0x30033226e404f10e,0xc1e433440e50e140,0x53c330ab1cf6f6e1,0x6030033006e6ec62,0xe61160e1b1e6336,0x3226e6ec6ec4ecb2,0xb0e01e6336603003,0x4d6451df67e7c2b2,0x314df6440eb6f3e3,0x4c444c3d3df4c4e4,0x3df244df22b4a2f4,0xc312b2b10202235c,0x33116e43c4232be,0x34410043b3b24030,0x223c43c4e1c22e43,0x3aa3220e2b552b53,0x51eec03003322443,0xf6d3df2b2b1e3c0e,0x55783df7d3dfa03d,0xdfbc2df8d3df2b2b,0xf52b3cad3dfec9d3,0x1ebb0bfe352bbd3d,0xbfc3df0e2b5e3df5,0xe33d3df0e56e3df2,0x51df7e3df2b7ebb1,0xdf55a5f8e3df52b5,0xdf5bb0bfe352b9e3,0xdf363df5de3df5e3,0xf0e5ce3df50e3463,0xf20f67ebb1e3ab3d,0xdf5dc1df620ffe3d,0xf3df20f5522fee3,0xf4bb0bfe35421df6,0xfe33df44f3df6e3d,0xdf0e2bce3df4f33d,0xf3df2b7ebb4e3aa3,0xf3df80f42b651df5,0xf3df80f496f480f6,0xf68e3de91df480f7,0x62b0e62b31e65e3d,0xe66b663d3bb6431e,0xe6cf3df480f80f0,0x6e3df48efc6df3df,0x3bb4433e454531e4,0x44620f20f47b44fc,0x5d4104df0e4004df,0xb31e4ce3df0e457e,0x8fc04df3e45d40e2,0x644704df6804df41,0xf9e8b44904df4646,0xfe3df20f8b8b7e3d,0xf3f3df20f520f20f,0xb5f3df8b8b320f20,0x6cf3df2ed80df8b8,0x4df20f6b6620f20f,0xe9b480f80f420f80,0xb9bee3df9b8e3df9,0x580f80f6f3df80f9,0xb380f80faf3df80f,0xf4004df2ebcf0e9,0xf680f704df4480f8,0xeeb80f7b20f80f80,0x3df20febeb9e3dfb,0x3df80f2b20f20f0f,0xf3df20f580f80f7f,0xe82f0eeb320f20fb,0x4df20fdf3dfebeb4,0x80f80f304df80f10,0xe20f904df46d02df,0x5e3df3d4e6353661,0x40e63d3d6b550e3d,0x43556114df3d663d,0x40efc6e3dffc4e43,0xfc44fc441eb6f7b4,0x7e3df22b2b4414df,0xdf8e3df28b6114df,0xb5359e3df29b4414,0x30e1353a6d3df2b2,0xe4ae3df4c0e42244,0x34c444c41e2b4333,0x3df7c0e5226630e0,0xc441eb6f32ea00be,0x3df5d4e43437c667,0xc4183df440e5dce,0x14df5d445d41e60e,0x4b14df464914df6a,0xb8b666b6bde3df24,0xf5914df35ee3df28,0xb3b3b0e490dfcb3d,0xb0df0e8bfe3df3e8,0x30f6b763df114dfd,0xc0df8bbb3dfa14df,0xa490df490df660eb,0xf550eeb0f3dfeb4e,0xb40e5b14df55863d,0x5eb2d0df2d0dfaae,0xfe02df490df490df,0xe430e13490df490d,0x4454e4dc1f3dfdc2,0x2b30fdc44dc41e2b,0xf3df2e6b2ea35344,0xaa6b442e6b3ea6b2,0x21ea353552b30f6b,0x5ea8b3f3df8b0e52,0xdf78baa8b441e8b3,0xdf79b9b447b7b4f3,0xca3df4a14df345f3,0x3df3e9b1b1b0ee4f,0x414dfbb0df0e9b6f,0xbba3df914df143df,0x4f440eac0df9bbd7,0xb7f3dfeb4edbe4fe,0x2b2b243df2b2b0ee,0xb0dfeb60e2bb14df,0x2dfe4fe4f2beb1e9,0x2e630e03e4fe4ff0,0x2b664ea008f3df1d,0x53665bd1d661d31e,0xa7b9f3df2e7b2ea3,0xbaa7b30e2b0e7b3e,0x221ea3532b2b5bd7,0x2ea1e9af3df9b0e5,0x539baa9b331eb6f3,0xaebbf3df2eeb2ea3,0x2ebaa4eeb233df5e,0x8f114dfcf3df008f,0xb2b5df3df0862df0,0xf186f23234f72df2,0x6e6bd86f4335ef3d,0x3df91f4001e91f22,0x1f0e5440e2b5e4ff,0x4df1f7f291f449,0xdf1042dff7f414df,0x3434652df552b104,0x8f4335204df0e8f7,0x4dfd90df3234bde,0xdf032342cf243353,0x3e42cfc14df35404,0xf81f40e03e481f22,0x1f4551e455e6504d,0xf132343cf281f448,0x143cf024df35604d,0xd7a1df914df704df,0x81dfa14df804df0b,0x4001e10f222e4bd9,0x10f222e4904df10f,0xe5b14df0e54452e,0xdbf4bd410f4410f4,0x70f772e6bd426fbd,0xe60a04df70f6001e,0x1e2b662b2e70f771,0xbd39fbd70f6670f6,0xf4111e90f222e46,0x55e430f224b04df9,0xf90f4490f0e45544,0x4df0430fec1df30,0x9c222ec2f353234c,0x9c9c880df880df1e,0x9c1ebd1e30fd04df,0xf30f0e9c514df1e,0x69cc2fc2f9cbdbd3,0xf40f6001e40f222e,0xb2e40f771e60e04d,0xe2be14df0e2b662,0x1df6bd640f6640f6,0x1e8c222e73fbd675,0xdf8c8c580df580df,0x1e8c1ebd1e30ff04,0xd30f30f0e8c614df,0x2e48c73f73f8cbdb,0x4df50f4111e50f22,0x554455e430f22401,0xf4450f44124df0e4,0x3d30f495f430f450,0x1f51f3ecb6b6b67e,0x6a24df0e6924df45,0xb1f1e1c7b7b47efc,0xdf0e4d24df446b1f,0xdf934df47e5d4e24,0xc434df6534df4371,0xb44634df464663e1,0x6b1fb1f6924df9e8,0x534dfb1f6b0e8b36,0xf9e9b451f51f4b1f,0x9b34451f51f4d24d,0x1f51f651f434df0e,0x51f8eeb51f7bb1f5,0xebeb351f51f824df,0x51fe24dfb1fa24df,0xb387f51f51f034df,0x61eb1f634df460ee,0x6b61e3dfa63df226,0x50d5226c3dfcc3df,0x83df1ea2b0e3df2b,0xd0205500cc2dfa8,0x114df0b02e3dfec0,0x3e008f08f00b03df,0x3df9011e00d02099,0x88f99500ea00ea4e,0xb1b250300344ea99,0x40e9ec0e90ea3e91,0xe1445e92e1c2253e,0x44df0b20e9f34df3,0x1e10e4334233500,0xdf214df3e91b1b99,0xdf1e186f86f99c03,0x1f00548edb2e9144,0x83df0ea244df4ea9,0x4df402fe0dc2dfa9,0xe14545d03df0e431,0x3fe191f91f491f47,0x7b4dd3df443df770,0xb6c0e57c3dfbc3df,0x83dfaa5cd3df50e2,0x1712b2b11ec2dfaa,0x14dfed3df3c1916c,0xe1f7ff7f11e03df4,0x1e16c2b2b10b0b3,0x15510edbfd3df0b1,0xea0b0b8cf0b0b2b1,0xe0b2ea1b1b8e0b64,0xc4ea226c30e0b3c0,0x83df4ea011030036,0x1f00548eafc2dfab,0xf0edb344df3edb08,0x1cb000d2dfdbc83d,0x50c57d3df51004c1,0x2ea3538ba63df620,0xdfa355334edb0e6b,0x43df471552bec1d2,0x4ea0e7b2ea3539b4,0x2b53c2d2dfa35533,0x20eeb1ea1b1b552b,0x3d2dfa355222ea2,0x9b9b4910c8b8b60b,0x8d3df99dbdb1a00c,0x2b20a62df2620a3a,0x5082df529d3df22b,0x548edb3c2392313,0xd83df55224ea91f0,0x30e23623204d2dfa,0x6ecb6edb323226ec,0x25571242df747155,0x35752df2b2bad3df,0x73473513c530b730,0x1c6ea340e543c30e,0x229b2332352b2b6e,0x5206]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w7,w2,w3,w0,w131,w1,w4,w5],[w7,w2,w3,w0,w42,w1,w4],[w7,w2,w3,w0,w56,w1,w4,w5],[w7,w2,w3,w0,w82,w1,w4,w5],[w7,w2,w3,w0,w81,w1,w4,w5],[w7,w2,w3,w0,w1,w18,w4,w12],[w7,w2,w3,w0,w1,w18,w11,w5],[w7,w2,w3,w0,w1,w18,w10],[w7,w2,w3,w0,w1,w38,w5],[w7,w2,w3,w0,w1,w156,w5],[w7,w2,w3,w0,w1,w4,w39],[w7,w2,w3,w0,w1,w4,w158],[w7,w2,w3,w0,w1,w4,w71,w5],[w7,w2,w3,w0,w1,w4,w211],[w7,w2,w3,w0,w1,w4,w54],[w7,w2,w3,w0,w1,w4,w34],[w7,w2,w3,w0,w1,w4,w157],[w7,w2,w3,w0,w1,w210,w5],[w7,w2,w3,w0,w1,w53,w5],[w7,w2,w3,w0,w1,w33,w5],[w7,w2,w3,w0,w1,w155,w5],[w7,w2,w3,w130,w1,w4,w5],[w7,w2,w3,w131,w1,w4,w5],[w7,w2,w3,w82,w1,w4,w5],[w7,w2,w3,w81,w1,w4,w5],[w7,w43,w0,w1,w4,w5],[w7,w3,0xe4e4e4e4e4e4e4e4,w0,w1,w4,w5],[w7,w3,w0,w102,w1,w4,w5],[w7,w3,w0,w48,w4,w5],[w7,w3,w0,0xf5a0f5a0f5a0f5a0,w1,w4,w5],[w7,w3,w0,w231,w1,w4,w5],[w7,w3,w0,w51,w1,w18,w4,w5],[w140,w2,w3,w0,w1,w4,w5],[w164,w2,w3,w0,w57,w1,w4,w5],[w164,w2,w3,w0,w1,w4,w5],[w63,w31,w3,w0,w1,w4,w5],[w63,w2,w9,w0,w1,w4,w5],[w63,w2,w3,w41,w0,w1,w5],[w63,w2,w3,w0,w1,w4,w33,w5],[w63,w2,w3,w0,w1,w4,w11,w5],[w63,w2,w3,w0,w1,w4,w5],[w63,w2,w3,w0,w1,w33,w5],[w63,w3,w0,w51,w1,w4,w5],[w114,w2,w3,w22,w0,w1,w4,w5],[w114,w2,w3,w0,w1,w4,0xffffa0a0fffff0f0,w5],[w114,w2,w3,w0,w1,w4,w11,w5],[0xa0a0a0a0ffffa0a0,w2,w3,w0,w1,w4,w5],[0xa0a0aaaa0000aaaa,w2,w3,w0,w1,w4,w5],[w163,w2,w3,w0,w56,w1,w4,w5],[w163,w2,w3,w0,w1,w4,w5],[w64,w31,w3,w0,w1,w4,w5],[w64,w2,w9,w0,w1,w4,w5],[w64,w2,w3,w0,w42,w1,w4],[w64,w2,w3,w0,w1,w4,w5],[w64,w2,w3,w0,w1,w4,w5,w34],[w64,w2,w3,w0,w1,w4,w5,w12],[w64,w2,w3,w0,w1,w4,w34],[w64,w3,w0,w51,w1,w4,w5],[0xa0a0aaaaaaaaaaaa,w2,w3,w0,w1,w4,w5],[0xa0a0f0f000000000,w115,w2,w3,w0,w1,w4,w5],[w181,w2,w3,w0,w1,w4,w5],[w115,w2,w3,w23,w0,w1,w4,w5],[w115,w2,w3,w0,w1,w4,w5,0xffffffffa0a0f0f0],[w115,w2,w3,w0,w1,w4,w5,w12],[w109,w2,w3,w0,w1,w4],[0xa0a0ffffa0a0a0a0,w2,w3,w0,w1,w4,w5],[0xa0f00000a0f00000,w46,w2,w3,w0,w1,w4,w5],[0xa0f0a0f000000000,w46,w2,w3,w0,w1,w4,w5],[w46,w2,w3,w22,w0,w1,w4,w5],[w46,w2,w3,w23,w0,w1,w4,w5],[w46,w2,w3,w0,w1,w18,w4,w5],[w46,w2,w3,w0,w1,w4,0xffffa0f0ffffa0f0,w5],[w46,w2,w3,w0,w1,w4,w11,w5],[w46,w2,w3,w0,w1,w4,w5,0xffffffffa0f0a0f0],[w46,w2,w3,w0,w1,w4,w5,w12],[w46,w2,w3,w0,w1,w4,w5,w10],[w31,w21,w3,w0,w1,w11,w5],[w31,w21,w3,w0,w1,w5,w10],[w31,w106,w3,w0,w1,w4,w5],[w31,w52,w3,w0,w1,w4,w5],[w31,w86,w3,w0,w1,w4,w5],[w31,w24,w3,w0,w1,w4,w12],[w31,w24,w3,w0,w1,w4,w10],[w31,w107,w3,w0,w1,w4,w5],[w31,w55,w3,w0,w1,w4,w5],[w31,w85,w3,w0,w1,w4,w5],[w31,w90,w3,w0,w1,w4,w5],[w31,w2,w3,w22,w0,w1,w11,w5],[w31,w2,w3,w22,w0,w1,w5,w10],[w31,w2,w3,w83,w0,w1,w4,w5],[w31,w2,w3,w41,w0,w1,w5],[w31,w2,w3,w23,w0,w1,w4,w12],[w31,w2,w3,w23,w0,w1,w4,w10],[w31,w2,w3,w84,w0,w1,w4,w5],[w31,w2,w3,w76,w0,w1,w4,w5],[w31,w2,w3,w0,w57,w1,w4,w5],[w31,w2,w3,w0,w42,w1,w4],[w31,w2,w3,w0,w56,w1,w4,w5],[w31,w2,w3,w0,w1,w18,w4,w12],[w31,w2,w3,w0,w1,w18,w11,w5],[w31,w2,w3,w0,w1,w18,w10],[w31,w2,w3,w0,w1,w38,w5],[w31,w2,w3,w0,w1,w4,w39],[w31,w2,w3,w0,w1,w4,w71,w5],[w31,w2,w3,w0,w1,w4,w54],[w31,w2,w3,w0,w1,w4,w34],[w31,w2,w3,w0,w1,w53,w5],[w31,w2,w3,w0,w1,w33,w5],[w78,w2,w3,w0,w1,w4,w12],[w78,w2,w3,w0,w1,w11,w5],[w78,w2,w3,w0,w1,w10],[w21,w24,w2,w3,w0,w1,w4,w12],[w21,w24,w2,w3,w0,w1,w11,w5],[w21,w24,w2,w3,w0,w1,w10],[w21,w85,w3,w0,w1,w4,w5],[w21,w2,w50,w3,w0,w1,w4],[w21,w2,w9,w0,w1,w11,w5],[w21,w2,w9,w0,w1,w5,w10],[w21,w2,w3,w23,w0,w1,w4,w12],[w21,w2,w3,w23,w0,w1,w11,w5],[w21,w2,w3,w23,w0,w1,w10],[w21,w2,w3,w98,w0,w1,w4,w5],[w21,w2,w3,w0,w130,w1,w4,w5],[w21,w2,w3,w0,w57,w1,w5],[w21,w2,w3,w0,w82,w1,w11,w5],[w21,w2,w3,w0,w82,w1,w5,w10],[w21,w2,w3,w0,w81,w1,w4,w5],[w21,w2,w3,w0,w1,w4,w66],[w21,w2,w3,w0,w1,w11,w5,w206],[w21,w2,w3,w0,w1,w11,w5,w12],[w21,w2,w3,w0,w1,w34],[w21,w3,0xeeee4444eeee4444,w0,w1,w4,w5],[w106,w2,w9,w0,w1,w4,w5],[w171,w2,w3,w0,w1,w4,w5],[w150,w2,w3,w0,0xfafaf0f0fffff0f0,w1,w5],[w150,w2,w3,w0,w1,w11,w5],[w91,w2,w3,w0,w1,w4,w5],[w52,w2,w9,w0,w1,w4,w5],[w52,w2,w3,w0,w1,w4,w5,w12],[w167,w2,w3,w0,w1,w4,w71,w5],[w167,w2,w3,w0,w1,w4,w5],[w86,w24,w3,w0,w1,w4,w5],[w86,w2,w9,w0,w1,w4,w5],[w86,w2,w3,w0,w82,w1,w4,w5],[w86,w2,w3,w0,w1,w4,w5,w12],[w86,w3,w0,w51,w1,w4,w5],[0xaaaaa0a0fffff0f0,w2,w3,w0,w1,w4,w5],[w24,w2,w49,w3,w0,w1,w5],[w24,w2,w9,w0,w1,w4,w12],[w24,w2,w9,w0,w1,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2214 [0x1f001e5444ea228b,0xae83df55223edb08,0x122422657145d2df,0x764b03ca4f494b4b,0x544ea3ca81df0b,0xe5e21df0e505510f,0xeabd3df3c51b1b20,0xa3c0e5f83df55220,0x512df3c77fa6d2df,0x70f002b64edb3c5,0xd3df3c2b0e1b2e2b,0x93df2b2b770edb4,0x2b3ca6f3c7d2dfdb,0x52e2b070f00564ea,0x77aa55d3df551b1b,0x53c8d2dfa193df55,0x5590f11544ea2b2b,0xaab0d3dfab53b3b2,0xd2dfa293df55223e,0x544ea5ecfc1dfec9,0xf2b53b3b25590f11,0x3df55223ea2b1d3d,0xa4552becad2dfa39,0xea2e2b9c999c9c4e,0xbd2dfa493df55223,0x999c0ec2f88c2f22,0xf514df1e3c1eec9c,0xf444df9c229cf03d,0x2df644df9c9c593d,0xf002b64edb9c9ccd,0xc02d2b2b202b2b40,0x3df2b2b220edb1e3,0xbdd2dfdb3c0e2b69,0x2b64edb3cdbcafd,0x2b58f0e2b00540f0,0x2b2b770edb3c772b,0x2dfdb3c0e2b793df,0xc4ea5db951dfdbed,0x223ea2e2b8c998c8,0xf22fd2dfa893df55,0xc8c998c0e73f8873,0x13df614df1e3c1ee,0x93df544df8c228c0,0xc0e2df744df8c8c9,0x22550f11544ea8c8,0x220ea1cc0e5155ec,0x2df0eaec5a93df55,0x11544eaeca3afa1e,0x5f0e5155ec22550f,0xc5b93df5522aa558,0xa801dfa2e2df0eae,0x3e65224c3e45222b,0x3e4221e8b3e622cb,0xc1ea2e2b8eac1e9b,0x4eac31e71e203fea,0x8830ebb334ea2725,0x3bbbb2e84e3bb3e3,0x2b8e32233770e24e,0x1e71e203fe31ea2e,0xebb3355e327255e3,0xe30c0e33e2df2e30,0xe24e3bbbb25e3550,0x224ea2ac3df22330,0xf5223ea022030033,0x50e2034e2dfac93d,0xea022030033004ea,0xe2dfa55d93df5223,0x4411e2b0e1332e15,0xe9b433e4111e422,0x1aa1e4331edb0300,0xe1c228edb14c140e,0x3042253e10e20e46,0x520167f11454b142,0x220300332234e422,0xe1c2253e43e125e4,0x1e4cc44110e42252,0x4af110e410e45112,0x1e1c0e82e43367f1,0x62002044df023230,0x2b2b30033006edb,0xb0b550b0edb5e0b,0xecb222ea000e0b2b,0xe0bf44df2e04ea6,0x30033114ea50e713,0x5e93df5223ea0220,0xe0332e06e2dfa2b,0x31e01e6226611e2b,0xa63ea4e00e8b61ea,0x222ea0e07c060e0a,0xe01e50e64e01e544,0x223ea4e033222ea4,0x5065316772b4b4e0,0x4225716f91df66,0xd66004ecb222b1e6,0xe2b2e021e6772b02,0xf91df0a51df00660,0x33e41ecb0e82e633,0xe11e024e44e03322,0x33aa3351254df991,0xb1b1b0b0b15e00e6,0xb0b113df714df0b0,0xb354df3e0e8fe8f0,0x17254df1799310e0,0xe4814df402fe1471,0x1f47e04545213df0,0x6ea03fe081f81f48,0x9590ea94ea08e911,0xdf7b70454df6b20e,0x1737310232301654,0xf54df1900b04b4b0,0x7654df62002454df,0xf77754df71204711,0xfd54df3b54dfdc3d,0x3e8b00f54df712d,0xe00b001f0e0d63df,0xe63df03eeb00991,0x9812df9950e9013e,0xe02e1c2e91e42e19,0xf2ea0500e901f111,0x1e2b0050021e780d,0xea050552b01f6ba1,0xb00530e5228b5221,0xdf13e9b118ba11e2,0xb1e141f190e1743,0xe1843df13eeb110b,0x2df0b0b2b0e0b103,0xb0e53e62e00b0b91,0x500e0b41f00334ec,0x51551e480df2ea0,0xb2b541f7ba31e2b0,0xe99b9b5221ea0502,0x509ba31e2b005330,0x33df1e51eacf2ea0,0xb2b0c62df06eeb53,0xdb8c0e9223282df2,0x16e1c5004e1c228e,0x773952df551442df,0x22335cb2239c0e0b,0x4e1c222ea1e035cb,0xcb2231e04e1c51e0,0xdf001f9a1df0e135,0xecb222ea0001fb81,0xb0e504ecb5cb2254,0xf0a12df01f38f1ec,0x2b4ecb772edb0001,0xecb2b4ecb2bcb77,0x24ea041f3f1df41f,0xe1c52e1c2250e1c2,0x1f1d1df01f2e1c52,0xf224e9c35cb22310,0x1e41f1e01f0ecb0d,0xc0b0b992e9c444df,0xb4ecb222edb009c9,0xe2b04ecb2bcb772,0x4e8c41fcb56f1ecb,0x1f1e01f0eab0df22,0xb992e8c544df1e4,0x50e1c224ea8c8c0b,0xe1c52e1c52e1c22,0x101f1a01df110ea1,0xe90e1283df0e14b,0x9313df914df1c3df,0x900f99119e64df1e,0xb0e0383df0e04b09,0xfa14df0b0b9b3df0,0xbe64df001e0b413d,0xe0f000b0b00f0e0,0xdf400f5e0483df8e,0x4545513df0e4b14,0xf10f410f445453e,0xe010f10f9942e01,0x11e00fb12df2e00f,0xb2000f39db3df1b7,0x11000f3da3df3b0,0xdf0e545f63df0e51,0xb0ea2eeb0ea65a43,0xa1b1b55c12df00fe,0x91e2b30ea3e9220e,0xa4df8ea0e9f64df9,0xea0eab11a373dfa3,0x4dfab1ea0b0b4ab0,0x2c0973df00b0ab07,0x90e2c0e08e8b0b0,0xeb40100aaa73dfaa,0x77199d12df99a0ae,0xb0fd542df9eb3df,0x73df51001e5fd90b,0xe2dfaf93df2ea45b,0x2dffda52dffd59a7,0xc0f303b474020e1,0xc73df02000d0d22,0xfc14df0b0083df0e,0xe02cf2cf0033613d,0xd007b3df0d1e93,0x204995f12df0c3df,0x5b5b94b4b03b50d2,0xdf7e9d73df779c2f,0xf4e99c99713dfd14,0x90b08b3df0e9374d,0x4dffb3df0e64df0e,0xdf6e02d000e98bf6,0x6e14df6c0f6e0f73,0x3e062b62b813df0e,0x40f40f640f61ec0f,0x5ec0f1e01ec0f2e0,0xa3e460e83e3885e3,0xe911444e932e1ca4,0x423350e92c1dc141,0x1b99330031001433,0x9913dff14df3e91b,0xe9574df998c8c9,0x13e0be8b2e0b0e02,0xbe8b2e0b0200e0b,0xbbaa332ea0e0b13e,0x2203350e0530330,0xfa0a3dfa033df4ea,0x674df2b774df8e2d,0x334ea55874df52b5,0xe6b3ea1edb330030,0xdb2c780df6b6baa1,0x90df6b56b23571aa,0x30033004ea2230e7,0xa1a3df5223ea0220,0xa31ea1b1b559e2df,0xe0bd74df5e0b223e,0x1edb330033004ea0,0x8b1ea8b8baa8b2ea,0x5710e2355980df8b,0xb0d338b5d74df422,0x7e8b5520e8b222e8,0x8b4e0b1e8b300330,0xf8edb0e0b084df5e,0xf00dbd43dfdb394d,0xe2b996dd0edb0e70,0xf191dd184dfdddb0,0xe18e9b5c191353d,0x453dfdbdb10b0e5c,0xdb1aeeb61010dbdb,0xb0b022df0b0b]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w24,w2,w3,w22,w0,w1,w4,w12],[w24,w2,w3,w22,w0,w1,w11,w5],[w24,w2,w3,w22,w0,w1,w10],[w24,w2,w3,w96,w0,w1,w4,w5],[w24,w2,w3,w0,w131,w1,w4,w5],[w24,w2,w3,w0,w56,w1,w4],[w24,w2,w3,w0,w82,w1,w4,w5],[w24,w2,w3,w0,w81,w1,w4,w12],[w24,w2,w3,w0,w81,w1,w4,w10],[w24,w2,w3,w0,w1,w4,w204,w12],[w24,w2,w3,w0,w1,w4,w11,w12],[w24,w2,w3,w0,w1,w33],[w24,w2,w3,w0,w1,w65,w5],[w24,w3,0xeeeeeeee44444444,w0,w1,w4,w5],[w107,w2,w9,w0,w1,w4,w5],[w55,w2,w9,w0,w1,w4,w5],[w55,w2,w3,w0,w1,w4,w11,w5],[w85,w2,w9,w0,w1,w4,w5],[w85,w2,w3,w0,w81,w1,w4,w5],[w85,w2,w3,w0,w1,w4,w11,w5],[w85,w3,w0,w51,w1,w4,w5],[w90,w2,w9,w0,w1,w4,w5],[w90,w2,w3,w0,w233,w1,w4,w5],[w2,w176,w3,w0,w1,w4,w5],[w2,w151,w3,w0,0xfafafffff0f0f0f0,w1,w4],[w2,w151,w3,w0,w1,w4,w12],[w2,0xaaaaffffa0a0f0f0,w3,w0,w1,w4,w5],[w2,w133,w3,w23,w0,w1,w4,w5],[w2,w133,w3,w0,w1,w11,w5],[w2,w133,w3,w0,w1,w5,w10],[w2,0xaaffa0f0aaffa0f0,w3,w0,w1,w4,w5],[w2,w132,w3,w22,w0,w1,w4,w5],[w2,w132,w3,w0,w1,w4,w12],[w2,w132,w3,w0,w1,w4,w10],[w2,0xaaffaaffa0f0a0f0,w3,w0,w1,w4,w5],[w2,0xaaffaaffaaff0000,w3,w0,w1,w4,w5],[w2,w49,w3,w0,w1,w5],[w2,w61,w3,w23,w0,w1,w4,w5],[w2,w61,w3,w23,w0,w1,w5],[w2,w61,w3,w0,w1,w11,w5],[w2,w61,w3,w0,w1,w5,0xffffffffafaf0000],[w2,w61,w3,w0,w1,w5,w12],[w2,w61,w3,w0,w1,w5,w10],[w2,w50,w3,w0,w1,w4],[w2,w123,w3,w0,w1,w4,w5],[w2,0xafafa0a0afafa0a0,w3,w0,w1,w4,w5],[w2,w124,w3,w0,w1,w4,w5],[w2,w100,w3,w0,w42,w1,w4],[w2,w100,w3,w0,w1,w4,w5,w34],[w2,w100,w3,w0,w1,w4,w34],[w2,w60,w3,w22,w0,w1,w4],[w2,w60,w3,w22,w0,w1,w4,w5],[w2,w60,w3,w0,w1,w4,0xffffafafffff0000],[w2,w60,w3,w0,w1,w4,w11],[w2,w60,w3,w0,w1,w4,w12],[w2,w60,w3,w0,w1,w4,w10],[w2,0xafafafafa0a0a0a0,w3,w0,w1,w4,w5],[w2,w99,w3,w41,w0,w1,w5],[w2,w99,w3,w0,w1,w4,w33,w5],[w2,w99,w3,w0,w1,w33,w5],[w2,w154,w3,w0,w1,w4,w5],[w2,w246,w37,w3,w0,w1,w4,w5],[w2,w245,w37,w3,w0,w1,w4,w5],[w2,w37,w3,w22,w0,w1,w4,w5],[w2,w37,w3,w23,w0,w1,w4,w5],[w2,w37,w3,w0,w1,w18,w4,w5],[w2,w37,w3,w0,w1,w4,0xffffb0b0ffffb0b0,w5],[w2,w37,w3,w0,w1,w4,w11,w5],[w2,w37,w3,w0,w1,w4,w5,0xffffffffb0b0b0b0],[w2,w37,w3,w0,w1,w4,w5,w12],[w2,w37,w3,w0,w1,w4,w5,w10],[w2,w37,w3,w1,w4,w11,w5],[w2,w37,w3,w1,w4,w5,w12],[w2,w139,w3,w23,w0,w1,w4,w5],[w2,w139,w3,w0,w1,w11,w5],[w2,w139,w3,w0,w1,w5,w10],[w2,0xbbbbb0b0bbbbb0b0,w3,w0,w1,w4,w5],[w2,w138,w3,w22,w0,w1,w4,w5],[w2,w138,w3,w0,w1,w4,w12],[w2,w138,w3,w0,w1,w4,w10],[w2,0xbbbbbbbbb0b0b0b0,w3,w0,w1,w4,w5],[w2,0xbbbbbbbbbbbb0000,w3,w0,w1,w4,w5],[w2,0xc0c00000f0f0f0f0,w3,w0,w1,w4,w5],[w2,w67,w3,w41,w0,w1,w5],[w2,w67,w3,w0,w42,w1,w4],[w2,w67,w3,w0,w1,w18,w10],[w2,w67,w3,w0,w1,w38,w5],[w2,w67,w3,w0,w1,w4,w39],[w2,w67,w3,w0,w1,w4,w54],[w2,w67,w3,w0,w1,w4,w34],[w2,w67,w3,w0,w1,w53,w5],[w2,w67,w3,w0,w1,w33,w5],[w2,w223,w3,w41,w0,w1,w5],[w2,w223,w3,w0,w1,w33,w5],[w2,0xc0c0c0c0ffffc0c0,w3,w0,w1,w4,w5],[w2,w224,w3,w0,w42,w1,w4],[w2,w224,w3,w0,w1,w4,w34],[w2,0xc0c0f0f00000f0f0,w3,w0,w1,w4,w5],[w2,0xc0c0ffffc0c0c0c0,w3,w0,w1,w4,w5],[w2,w43,w22,w0,w1,w4,w5],[w2,w43,w23,w0,w1,w4,w5],[w2,w43,w0,w104,w1,w4,w5],[w2,w43,w0,w103,w1,w4,w5],[w2,w43,w0,w1,w18,w4,w5],[w2,w43,w0,w1,w4,w135,w5],[w2,w43,w0,w1,w4,w11,w5],[w2,w43,w0,w1,w4,w5,w134],[w2,w43,w0,w1,w4,w5,w12],[w2,w43,w0,w1,w4,w5,w10],[w2,w43,w0,w116,w4,w5],[w2,w9,w3,w22,w0,w1,w11,w5],[w2,w9,w3,w22,w0,w1,w5,w10],[w2,w9,w3,w83,w0,w1,w4,w5],[w2,w9,w3,w41,w0,w1,w5],[w2,w9,w3,w23,w0,w1,w4,w12],[w2,w9,w3,w23,w0,w1,w4,w10],[w2,w9,w3,w84,w0,w1,w4,w5],[w2,w9,w3,w76,w0,w1,w4,w5],[w2,w9,w3,w0,w57,w1,w4,w5],[w2,w9,w3,w0,w42,w1,w4],[w2,w9,w3,w0,w56,w1,w4,w5],[w2,w9,w3,w0,w1,w18,w4,w12],[w2,w9,w3,w0,w1,w18,w11,w5],[w2,w9,w3,w0,w1,w18,w10],[w2,w9,w3,w0,w1,w38,w5],[w2,w9,w3,w0,w1,w4,w39],[w2,w9,w3,w0,w1,w4,w71,w5],[w2,w9,w3,w0,w1,w4,w54],[w2,w9,w3,w0,w1,w4,w34],[w2,w9,w3,w0,w1,w53,w5],[w2,w9,w3,w0,w1,w33,w5],[w2,w9,w25,w22,w0,w4,w5],[w2,w9,w25,w23,w0,w4,w5],[w2,w9,w25,w0,w18,w4,w5],[w2,w9,w25,w0,w4,w11,w5],[w2,w9,w25,w0,w4,w5,w12],[w2,w9,w25,w0,w4,w5,w10],[w2,w9,w22,w23,w0,w1,w4,w5],[w2,w9,w22,w0,w1,w11,w5],[w2,w9,w22,w0,w1,w5,w10],[w2,w9,w83,w0,w1,w4,w5],[w2,w9,w41,w0,w1,w5],[w2,w9,w96,w0,w1,w4,w5],[w2,w9,w23,w0,w1,w4,w12],[w2,w9,w23,w0,w1,w4,w10],[w2,w9,w84,w0,w1,w4,w5],[w2,w9,w98,w0,w1,w4,w5],[w2,w9,w76,w0,w1,w4,w5],[w2,w9,w0,w130,w1,w4,w5],[w2,w9,w0,w57,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2597 [0xea3df22000f0b991,0x101e2b00f0bd62df,0xf2edb62b653df2b0,0xb0bdbae2dfdb2a3d,0x22df00f382df00f2,0x2100f11b36262201,0xe1753df17116c6c2,0x3df024df91b53df0,0xb3e13cf3cf1133a1,0xdf6c11b56c2211e0,0x2df4b3df16c112b3,0x3b3df9160b0b2b22,0xffa3df1e64df0e0b,0xe1cc110e0b9bd74d,0x4df400f6e1853df6,0xe14545b13df0e412,0x50f50f450f445453,0xe150f50f0b0b42e1,0x3f880b4b4b5e00f0,0xdf7e0b953df220b7,0xb8c1e0bc13df224,0x345e30e0b484df2e,0xba61ea30040e5b4e,0x1d00ea0e03ea36ec,0x31334ea0e0b5c0,0xbaa1e7b3ea1edb03,0xdbdba5c480df7b7,0xe0a0df7b57b2352,0xa1edb030033114ea,0xf0e9b1e99baa9b2e,0x6225200e2355280d,0x2e9b6c339b5f64df,0x5df4ea70e29b9b22,0x3113300a633dfaf0,0xeb1ea1eeb0ea3003,0x535eb556c55acfeb,0xf0b0bd13df324df3,0xb8e0b01104330ec2,0xe0bd84df1e0b1b1,0xe13e9b2e90e17e9b,0xe9b4e917e9b0e903,0x8e91de9b0e903e11,0x17700e9e84df3e93,0x3320f84df060f17,0x33000b060f0c23df,0xd23df02eeb0991e0,0xdf99f84df33e91e0,0x8b0b0b1e8b1e9322,0x177132233003303e,0x4df1cd0202208b8b,0x191723df10e9b119,0xeb10b0b1e13311cd,0xe0b101e1823df12e,0x422df0b0b194df31,0x313e9b991e9b1e0b,0x9b9b377302203003,0x4df2eeb844df1eeb,0x1133003523df2275,0x61e0acf0eeb30033,0x62be13df0e6424df,0xe03e62b62b3e062b,0x62e070f70f670f6a,0xdf94d0e070f70f99,0x1e04d4f1df4d9594,0xa94df00d0d017177,0xdf40e94df0e1c4e4,0x7b7b1c1c3e4894,0x9e8b0e4994df443,0x1e8b000b00d00d0e,0xa0f09eeb49943e0,0x894df3434000e41e,0x3e9522df99b94df9,0x994df1e9b5e97e9b,0x9eeb99030344994,0xdf3434004011e00d,0x522df99c94df9a94,0xf0e4524df41e13e9,0xe45453e14545f13d,0x190f90f490f4ae13,0xe190f90f0b0b42e,0x1dfab0b5a4df0bab,0xea3a3df4ea1eab2d,0x5440e15330030226,0x6a4dfbe2df1ea015,0x9f5abaa97fa3d1df,0x3003307e8b24e8bd,0xb8b8b1771e2b1e8b,0x4a3df4edb0d2b0d2,0x2b2b30031226edb,0xce2dfdb660e03e2b,0xb5f1df8a4df9bfdb,0x70e4000a1df4d0ed,0x7e1c2253e41e00e,0x772b4b032b01e60e,0xe60e099f05532b6,0xb222b2e60e2b1e02,0x66772b02d66004ec,0xecb3e699f08bf00,0xb3e6aa4df610b4df,0xa4df663116b6bcbc,0x16c6c10202200e6b,0xe121f19eeb6ca4df,0xbaa4df34342e0b1,0xb722df0b0bda4df,0xdf1e8b5e0b7e8b3e,0xb0b1313660e0bba4,0x16c1916c0e19e9b0,0xeb0b60b63e11e9b1,0x340e0b101e16c19e,0xbea4df0bca4df34,0x223ea3e0b722df0b,0x5502203003317e9b,0x24e66c56c59b2ea3,0x4114e1c2257e61e1,0x4b1323542253511e,0xe451122e41721df1,0x110e42252e1c2256,0x721df1c5f1e1cc44,0xeeb30036c225deeb,0xfebeb0e61eeb0e41,0xf466c6b4df0d5b4d,0xf0cb4df6b2467b4d,0x4df1fb4df7b7bb4d,0x12c4df6b023230eb,0xb4b05c4df7b17373,0x71df9d4df1900b04,0x8c4df7d4df8d4df8,0xf6200ed1f02cb4df,0x2f17fb4dfd1f2c4d,0xdf32f5c4df4710e3,0xf770c4df71203c84,0xc4df0e32fd1f323d,0x1fd1f0bb4df1e8b8,0xd4dfd1f6b3e8b66d,0xdf1e9b32fd1fd1f8,0x3e9b4432f32f1eb4,0x7bd1f32f32f7d4df,0xd4df07d17177032f,0x7d0af2df0e03320e,0xeeb099001e6000b0,0x4004011e0bf2df02,0x1e9a22df99ed4df4,0x3304e8b584df1e8b,0x8b8b17713223300,0x9b10e4df19d02022,0x19d1915f2df0e10e,0x12eeb10b0b111e41,0x440e0b101e16f2df,0xbb22df0b0b0e4df,0x14e9b474df1e9b1e,0xb9b3773022030033,0xdf2eeb944df3eeb9,0x1330033f2df220c4,0xead0eeb82f300331,0x883e91b1b8803e15,0x846e5b0048ae61e1,0x4846e80042e5b6e4,0x41b1b23e4800488e,0x6844e841e82f2df8,0xe1b3e65b0065b6e,0xe5b61e5b1f2df5b6,0x3b3b1e811486e461,0xe844222e40f2df84,0xb2e8999c86ec2f41,0xe800688e68c2f5e5,0x86e73f4e5b65e5b2,0x4873f5e5b2e8998c,0xe845e5b2e811488e,0x1e11e25e1822ae64,0x21e11e81e18228e4,0xb008e6812e5b4112,0xe5b6e42e5b0e6ae0,0x8228e61e01e75e04,0x353e5b1e03e5b5e0,0x1b0b0b15e03e5b35,0xe9118e41e01e5b1b,0xe83e62e2b2e80e4a,0xe563e26242236230,0x722434730e5b3e42,0x236236e88e60e25e,0x6e5b8e4776226242,0xd3e4521e72243473,0x322772971df22e45,0x447e4df4221e63bc,0x2239e86b6b3e2b22,0x1f0e2722b2b20e2b,0xb232322e74df20e7,0x5e722bc2237e80e8,0x625225773ae5b4ea,0x22a84df20ea1f2e2,0xc2237e5b0e9b2323,0x230e2b5522773e2b,0xf42bc2239e8ebeb3,0x44df2ea661e27e4d,0xe71e29eac08febca,0xe7b0df227255ebc1,0x82df0808f072df80,0xf34345c0df292235,0x22ce686f2c886f86,0x1f41e01e10e890df,0x91f1e1f4f3e91f49,0xf842df80e6b0df20,0xf70b773c52df08f7,0x5be8fe8f34347c0d,0x283434bc223e8f2c,0x2cf2cfbc2238c0df,0x8e4002cf2cf83434,0xf42e041e12a0df22,0xe005f044e181f481,0xbc2236c0df2081f1,0xcf3cf834343cf3cf,0xe5f5b2caa1df8003,0xe00e1b0df22ae42c,0x3e10f410f42c2241,0x10f10f9941e0c6f,0xe62c0c22df2c0cf0,0xe5c1e00e990df778,0xe0d6f3e70f670f61,0x5c3bf5c070f1e5c1,0x2240ea90df228e40,0xf3e90f490f41e1ab,0x190f1e1ab0b0b4e6,0x8bc22312c5d1df2c,0xa0df228e9c033434,0x9cc2f1e5c1e2c0ee,0x1e2c380df3e9cc2f,0x22ae6880df9c1e5c,0xf61e5c1e00e4b0df,0x5c1e049f3e40f640,0xe8c5c0bbf0040f1e,0x5c1e2c0eda0df228,0xdf3e8c73f8c73f1e,0xdf8c1e5c1e2c180,0x240e2b0df22ae458,0x3e50f450f41e12c2,0x50f1e12c0b0b459f,0xd3d0ee3d2c1e7f11,0xdf161f61f0e06b03,0x4df99004f4df02f4,0x7b1fcfc1eefc03f,0x4df0b0b110c1fc1f,0x19f4df11af4df18f,0x605df04e5d00ae5d,0x1105df0205df0baf,0xe8b11305df101001,0xf4f4df02f4df1e0e,0xc1f6b0b0b00c1fc1,0x161f61f1c1f205df,0xf18f4df991e1ee9b,0x5df1161f61faf4d,0x7bc1f61f61f061f1,0x4df0eeb30eeeb61f,0x4df61f9f4dfc1f3f,0xf10d22df61f61fdf,0x15c5c0e00e10305d,0xb1df0d05df02c15c,0xb0887b0df7b0df5,0x2f4df0b0172df2c0,0xa090e2c1e04f4df0,0xf9011e00b088dbdb,0x9d05df93f4df682d,0x3bc33a3a99f22df9,0x3e1885c0df5c0df9,0xdf95f4df3e91e2c0,0xa5e62e90e2c996f4,0x4890df41e06e1ca4,0xf4ff4f890df890df,0xe11e07f4dfae01e1,0x336603003aa88e65,0xc60e2ccb3d1990e6,0xdf6b0df3b1df162,0x942df5c10e91886b,0x5c1e1af4df18f4df,0x1e19188aadb10b0e,0xb9f4dfd52df0b10,0xb032df0b0bd05df,0xc0df0b3bc33a3a0b,0x5c17e05b5b7c0df7,0x4df0bbf4df0b0b1e,0xe40e0b0e5c1e0bcf,0x100b0b03003a45b8,0xc40e5c1cfc443344,0x9988bc3bc33a3a45,0xf4df100101103003,0x88e4990b0bd90dfd,0x403004032e1c4caa,0xc0df0b03a3a2e40b,0x88bc0b0b38c0df8,0xb1e0b05df0ef4df0,0x6e0b6e033e0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w2,w9,w0,w131,w1,w4,w5],[w2,w9,w0,w42,w1,w4],[w2,w9,w0,w56,w1,w4,w5],[w2,w9,w0,w82,w1,w4,w5],[w2,w9,w0,w81,w1,w4,w5],[w2,w9,w0,w1,w18,w4,w12],[w2,w9,w0,w1,w18,w11,w5],[w2,w9,w0,w1,w18,w10],[w2,w9,w0,w1,w38,w5],[w2,w9,w0,w1,w4,w39],[w2,w9,w0,w1,w4,w71,w5],[w2,w9,w0,w1,w4,w11,w5,w12],[w2,w9,w0,w1,w4,w54],[w2,w9,w0,w1,w4,w34],[w2,w9,w0,w1,w53,w5],[w2,w9,w0,w1,w33,w5],[w2,0xcccc0000fcfcf0f0,w3,w0,w1,w4,w5],[w2,w3,0xccccfcfc0000f0f0,w0,w1,w4,w5],[w2,w3,0xcfcf0f0fcccc0000,w0,w1,w4,w5],[w2,w3,0xcfcfcccc0f0f0000,w0,w1,w4,w5],[w2,w3,0xf0000000f0f0f0f0,w0,w1,w4,w5],[w2,w3,0xf000f000f0000000,w76,w0,w1,w4,w5],[w2,w3,w25,w22,w0,w1,w11,w5],[w2,w3,w25,w22,w0,w1,w5,w10],[w2,w3,w25,w22,w1,w11,w5],[w2,w3,w25,w83,w0,w1,w4,w5],[w2,w3,w25,w83,w1,w4,w5],[w2,w3,w25,w41,w0,w1,w5],[w2,w3,w25,w23,w0,w1,w4,w12],[w2,w3,w25,w23,w0,w1,w4,w10],[w2,w3,w25,w23,w1,w4,w12],[w2,w3,w25,w84,w0,w1,w4,w5],[w2,w3,w25,w84,w1,w4,w5],[w2,w3,w25,w76,w0,w1,w4,w5],[w2,w3,w25,w0,w57,w1,w4,w5],[w2,w3,w25,w0,w42,w1,w4],[w2,w3,w25,w0,w56,w1,w4,w5],[w2,w3,w25,w0,w1,w18,w4,w12],[w2,w3,w25,w0,w1,w18,w11,w5],[w2,w3,w25,w0,w1,w18,w10],[w2,w3,w25,w0,w1,w38,w5],[w2,w3,w25,w0,w1,w4,w39],[w2,w3,w25,w0,w1,w4,w71,w5],[w2,w3,w25,w0,w1,w4,w54],[w2,w3,w25,w0,w1,w4,w34],[w2,w3,w25,w0,w1,w53,w5],[w2,w3,w25,w0,w1,w33,w5],[w2,w3,w25,w57,w1,w4,w5],[w2,w3,w25,w56,w1,w4,w5],[w2,w3,0xf000f000fffff000,w0,w1,w4,w5],[w2,w3,0xf000f0f00000f0f0,w0,w1,w4,w5],[w2,w3,0xf000fffff000f000,w0,w1,w4,w5],[w2,w3,w160,w0,w1,w4,w12],[w2,w3,w160,w0,w1,w11,w5],[w2,w3,w160,w0,w1,w10],[w2,w3,0xf0f0000030300000,w119,w0,w1,w4,w5],[w2,w3,w22,w23,w0,w1,w4,w5],[w2,w3,w22,w23,w0,w1,w10],[w2,w3,w22,0xf0f0f0f000f000f0,w0,w1,w4,w5],[w2,w3,w22,w119,w0,w1,w4,w5],[w2,w3,w22,w98,w0,w1,w4,w5],[w2,w3,w22,w229,w0,w1,w4,w5],[w2,w3,w22,w0,w57,w1,w5],[w2,w3,w22,w0,w195,w1,w4,w5],[w2,w3,w22,w0,0xf3f3333300000000,w1,w4,w5],[w2,w3,w22,w0,w199,w1,w4,w5],[w2,w3,w22,w0,w48,w4,w5],[w2,w3,w22,w0,w103,w1,w4,w5],[w2,w3,w22,w0,w207,w1,w4,w5],[w2,w3,w22,w0,w118,w1,w11,w5],[w2,w3,w22,w0,w1,w4,w161],[w2,w3,w22,w0,w1,w34],[w2,w3,w22,w226,w1,w4,w5],[w2,w3,0xf0f00000fafaaaaa,w0,w1,w4,w5],[w2,w3,0xf0f00000fcfccccc,w0,w1,w4,w5],[w2,w3,w41,w0,w57,w1,w5],[w2,w3,w41,w0,0xfafaaaaaffffaaaa,w1,w5],[w2,w3,w41,w0,w51,w1,w5],[w2,w3,w41,w0,w1,w33,w5],[w2,w3,w41,w0,w1,w129,w5],[w2,w3,w41,w0,w1,w11,w5],[w2,w3,w41,w0,w1,w5],[w2,w3,0xf0f000f0f0f000f0,w23,w0,w1,w4,w5],[w2,w3,0xf0f0303000000000,w120,w0,w1,w4,w5],[w2,w3,w209,w0,w1,w18,w4,w5],[w2,w3,w120,w23,w0,w1,w4,w5],[w2,w3,w120,w1,w4,w5,w12],[w2,w3,w169,w0,w1,w4,w5],[w2,w3,w96,w23,w0,w1,w4,w5],[w2,w3,w230,w23,w0,w1,w4,w5],[w2,w3,0xf0f0a0a0ffffaaaa,w0,w1,w4,w5],[w2,w3,w23,w0,w56,w1,w4],[w2,w3,w23,w0,w196,w1,w4,w5],[w2,w3,w23,w0,0xf3f3000033330000,w1,w4,w5],[w2,w3,w23,w0,w200,w1,w4,w5],[w2,w3,w23,w0,w48,w4,w5],[w2,w3,w23,w0,w104,w1,w4,w5],[w2,w3,w23,w0,w208,w1,w4,w5],[w2,w3,w23,w0,w105,w1,w4,w12],[w2,w3,w23,w0,w1,w33],[w2,w3,w23,w0,w1,w162,w5],[w2,w3,w23,w228,w1,w4,w5],[w2,w3,w119,w1,w4,w11,w5],[w2,w3,w0,0xf0f0fafa0000aaaa,w1,w4,w5],[w2,w3,w0,0xf0f0fafafafafafa,w1,w4,w5],[w2,w3,w0,0xf0f0fcfc0000cccc,w1,w4,w5],[w2,w3,w0,0xf0f0fcfcfcfcfcfc,w1,w18,w4,w5],[w2,w3,w0,w42,w56,w1,w4],[w2,w3,w0,w42,w51,w1,w4],[w2,w3,w0,w42,0xfafaffffaaaaaaaa,w1,w4],[w2,w3,w0,w42,w1,w4],[w2,w3,w0,w42,w1,w4,w34],[w2,w3,w0,w42,w1,w4,w128],[w2,w3,w0,w42,w1,w4,w12],[w2,w3,w0,0xf0f0ffffa0a0aaaa,w1,w4,w5],[w2,w3,w0,w196,w1,w11,w5],[w2,w3,w0,w196,w1,w5,w10],[w2,w3,w0,0xf0fff0f0fffff0f0,w1,w4,w5],[w2,w3,w0,w195,w1,w4,w12],[w2,w3,w0,w195,w1,w4,w10],[w2,w3,w0,0xf0fff0fff0ff0000,w1,w4,w5],[w2,w3,w0,0xf0fffffff0f0f0f0,w1,w4,w5],[w2,w3,w0,w200,w1,w11,w5],[w2,w3,w0,w200,w1,w5,w10],[w2,w3,w0,0xf3f3f0f0fffff0f0,w1,w4,w5],[w2,w3,w0,w199,w1,w4,w12],[w2,w3,w0,w199,w1,w4,w10],[w2,w3,w0,0xf3f3f3f3f3f30000,w1,w4,w5],[w2,w3,w0,0xf3f3fffff0f0f0f0,w1,w4,w5],[w2,w3,w0,0xf4f44444f4f44444,w1,w4,w5],[w2,w3,w0,0xf4f4f4f444444444,w1,w4,w5],[w2,w3,w0,w102,w1,w18,w4,w5],[w2,w3,w0,w48,w104,w4,w5],[w2,w3,w0,w48,w103,w4,w5],[w2,w3,w0,w48,w18,w4,w5],[w2,w3,w0,w48,w4,w135,w5],[w2,w3,w0,w48,w4,w11,w5],[w2,w3,w0,w48,w4,w5,w134],[w2,w3,w0,w48,w4,w5,w12],[w2,w3,w0,w48,w4,w5,w10],[w2,w3,w0,0xf5f05500f5f05500,w1,w4,w5],[w2,w3,w0,0xf5f0f5f055005500,w1,w4,w5],[w2,w3,w0,w231,w1,w18,w4,w5],[w2,w3,w0,w104,w103,w1,w4,w5],[w2,w3,w0,w104,w1,w11,w5],[w2,w3,w0,w104,w1,w5,w10],[w2,w3,w0,w170,w1,w5],[w2,w3,w0,0xf5f55555f0f00000,w1,w4,w5],[w2,w3,w0,0xf5f5f0f055550000,w1,w4,w5],[w2,w3,w0,0xf5f5f0f0fffff0f0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 2180 [0x6032ecb7caa88e6,0xa4a1e41961033030,0xdf42a0df41e06e1c,0x11e005f05f2e12a0,0xa3ade01e1ff4df2e,0x9936c0df6c0df913,0x5df1005df1188bc,0x902e131e9119911c,0xe08b009e8b3e902e,0x9e9b19915e01e8b0,0xb01e11e9b0e19b11,0xdf88d31df2e100b0,0x119115dfd8f11105,0xdf095c5c99f8f3e9,0x6f00205df5b5be31,0x81df2e0b115df007,0x4a1e40b5c5c1e0bd,0x2c0f31df0e03ecba,0xdf1b0df41b0df41e,0xc9941e0c6fc6f1b0,0xe71df5e0305df02,0xe62c7e0132df2e2c,0xf61e5c6ecbdb6db1,0xf990df990df6990d,0x5df01e5c1e0d6fd6,0xe08f1df2e5c5e040,0x11e2c2e1ca4a1e4b,0xdfa90df4a90df41e,0xab0b0b4e6fe6fa90,0xf2e2c1e1505df2e1,0x3883a3a00fe16d1d,0xe12e0605dfbc3bc,0xb19b1e16e03015df,0x1990910b0115df08,0x1b1df9c644df1e9c,0xdf9c1e5c1e2c2e9c,0xfea0dfea0df9cea0,0xe5c1e2c380df380d,0xc1e880df705df9c1,0x6db1e69e91e5c1e2,0xe5c06bf0e03ecbdb,0xdf4b0df64b0df61,0x1e5c1e049f49f4b,0x1e5c0abf5e0805df,0x8c744df1e8c5cae0,0xc1e5c1e2c2e8c5cf,0xdfda0df8cda0df8,0x1e2c180df180dfda,0x580df905df8c1e5c,0x1e49e91e5c1e2c1e,0x3f1e11e2c2e1ca4a,0xdf2b0df42b0df41d,0x2c0b0b459f59f2b0,0x11e2c1e1a05df2e1,0x8ead2c2cae127f1e,0x85e91b1b88330031,0xb0b0b1e5b3535448,0x41e0b1b1b8e0b3e5,0xfb0e14330034e88e,0x30034e5b8e61e83e,0xe17e7b3e5b0e03e6,0xf22905e91b1b9903,0x3f4df2372df02f4d,0xf099782df0d82df2,0x8f08f4f4df4e08,0xdf990b0b0f2e0220,0xb0f28c30921e15f4,0xe86f6f4df2e86f19,0xe91fae986f221e10,0x222e00e91f7f4df9,0xf18f4df1122e01e1,0xe82df29f4df2b42d,0xf5ef7f0b0be52df0,0xe12211f7ff7faf4d,0xbf4df0bf0ff0f192,0xbf0f79c300b71e0,0xee8fcf4df2ee8f0,0x6e0b0ef0f00771e0,0xef4df300303df4df,0xff4df9e81f00b020,0x2e11e0222e10e81f,0x5df09121005df002,0x5dfb0f4cf9119210,0xb0fe81df0e0b7020,0xe10f305dfbe10f,0xb0f10f2eb0f1e022,0xff71df020e0f82df,0xf0b0fb0f232dfb0,0xe70f405df9e70fb,0x4d70f2ef0f1e0770,0xf1dff0f70e0c82df,0xf505df9e90f0f0f9,0x3b290f90f2210e90,0xe1abb82dfab90f3b,0xdf1b0f7d1dfb0f23,0xe9c705dfbe9c0605,0x9921ef0f92292290,0x5dfbe40f0b0b992,0xef0f1e02200e40f8,0x8c1ef0f66f020e01,0x292290e8c905dfbe,0xb0b9929921ef0f92,0xe50fa05dfbe50f0,0x124e1b0f2250f221,0xdf4e2cf01eb0fa9f,0xf7e0b2200e2cfb05,0x210e3cfc05df5e3c,0x39e09e1d0e92e11e,0x17e07e6b0e0b0372,0x9edc1e0b1b1b0b0b,0xb1df10e914e935e1,0x2df212120e182117,0x1df02eded3e211a8,0x2df7070e05b7008b,0x2eded70e21e020a7,0xb22509b1df0e02e4,0x1e81e00e42252ec,0xe0fd3e0cc001e83e,0x1efd432df0efd221,0x1e20200e70e11f5b,0x188d05df2b2b5520,0x52df1e7882df3e21,0x20bb5b0213301e7f,0x6024720200e74b20,0xe20e082200223307,0x20201e7000e20cc0,0x20200e230200202e,0xd3d2e82e2b201e20,0x3e27252232b23223,0x1e2020201e20207,0xb6b996e692772df2,0xdf0e02e62e976e96,0x1eed2ecb222b06b1,0xc001e5b3e01e81e0,0x2e65eed1e0ed6e0c,0x9e92e86e45efb2e8,0x2e29e92e86e640e2,0xe22e03e84225206,0x2e2008e69e0b0e20,0xc4e84e40e22e41e0,0x802f1422542255e1,0xe23b127e15e8111e,0x1e08e82e41026e15,0x5e800824225201e4,0xc2255e60e715e020,0x1de07e11e81e06e1,0xe20ead82230305e,0x1e4b1900b04b4b00,0x4b0e2721bb8515df,0xb4b5e211e80ea1f2,0x5cbcb43bb4436e44,0x40e31e60e3403003,0xf464915df6a15df4,0x260e24162144b15d,0x30032e88e4223731,0xe70e187715e0b022,0x702201e2111e22d0,0x20710e731711211e,0x774efc2e5210e702,0x7022025e72253573,0x2df210e70220210e,0x4b1df0e12e40b2f4,0x223e42252e1c2251,0xfd6e1cc111e83e18,0xb0b6e41e11e21e1,0xe4220e426e0b7b7b,0xe71f24e7000e5b2,0xb6e63e4b1e701e5b,0x30e88e4be0b4e5,0x2be0b6e5bbe43303,0x422571204b300e4b,0xe24de91e21e13e8,0x5b8e45ecb4e5b4e4,0xc2251e402201e14e,0x5e17e05e5b1e06e1,0x454568f06772bde0,0xe7108e5b001e5b,0xe5b2e47ae01b995e,0x8242257124401e18,0x2ce7c8e92e13e811,0x2e20e0201e507e9,0xe04e22eeb072332,0xb35e0b1e09e8b4e9,0x233213e20e9b17e0,0xe0b01e13e22eeb12,0x311330033e27eeb3,0x939e91e19e9b3003,0x72207e80082203e,0xe20e06e8002b2b2,0x5e0b2e0ae71f00,0x715e5b1187716e0b,0x1e15e811557121e,0x2f2e84ef70df0e21,0x1001011030032e88,0x63e909e92e1aea1f,0xe21e3d5e833e6226,0x4621621033030033,0x6e5b45e5b33e4774,0xbb30e43e72203003,0x4b2005d27381df2,0xe3d2231e2be3d0e2,0x7befc0e722725220,0xd521e72252efc31e,0x322772081df258e5,0x725df5220e2b0e5d,0x22e6b4e29e6b2255,0x20e8b0e2722b2b0e,0x33e25e8b322f74df,0x4e79e7b5e7228b22,0xe9b2e2725222e7b,0x3e75e9b322b84df2,0xbeeb22773e29b223,0x2725df52eb2235e2,0x3e25e3d6e022771e,0xe46e1770216215e0,0x13e72201e16e5b2,0xe2020204b205d5d4,0x2e020e0825520201,0x3e20e01e2b202e7,0xecb2251e4000e20e,0xde15e07e15e81e16,0x3322030031e2be3d,0x34e5b8e462100122,0x4744334410110300,0x5e0b5e04e803235,0x6e0b0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w2,w3,w0,w103,w1,w4,w12],[w2,w3,w0,w103,w1,w4,w10],[w2,w3,w0,0xf5f5f5f5f5f50000,w1,w4,w5],[w2,w3,w0,w175,w1,w4],[w2,w3,w0,0xf5f5fffff0f0f0f0,w1,w4,w5],[w2,w3,w0,w208,w1,w11,w5],[w2,w3,w0,w208,w1,w5,w10],[w2,w3,w0,0xfafa0000fafafafa,w1,w4,w5],[w2,w3,w0,0xfafa0a0afafa0a0a,w1,w4,w5],[w2,w3,w0,0xfafaaaaaf0f00000,w1,w4,w5],[w2,w3,w0,0xfafaf0f0aaaa0000,w1,w4,w5],[w2,w3,w0,0xfafaf0f0f0f0f0f0,w1,w4,w5],[w2,w3,w0,w82,w1,w4,w5],[w2,w3,w0,0xfafaf0f0fafafafa,w1,w4,w5],[w2,w3,w0,0xfafaf0f0fffff0f0,w1,w4,w5],[w2,w3,w0,w207,w1,w4,w12],[w2,w3,w0,w207,w1,w4,w10],[w2,w3,w0,0xfafafafa0000fafa,w1,w4,w5],[w2,w3,w0,0xfafafafa0a0a0a0a,w1,w4,w5],[w2,w3,w0,w81,w1,w4,w5],[w2,w3,w0,0xfafafafaf0f0fafa,w1,w4,w5],[w2,w3,w0,0xfafafafafafa0000,w1,w4,w5],[w2,w3,w0,w233,w1,w4,w5],[w2,w3,w0,w51,w1,w18,w10],[w2,w3,w0,w51,w1,w38,w5],[w2,w3,w0,w51,w1,w4,w39],[w2,w3,w0,w51,w1,w4,w54],[w2,w3,w0,w51,w1,w4,w34],[w2,w3,w0,w51,w1,w53,w5],[w2,w3,w0,w51,w1,w33,w5],[w2,w3,w0,0xfafafffff0f0f0f0,w1,w4,w5],[w2,w3,w0,0xfafff0f0fafff0f0,w1,w4,w5],[w2,w3,w0,0xfafffafff0f0f0f0,w1,w4,w5],[w2,w3,w0,0xfbfbf0f0fbfbf0f0,w1,w4,w5],[w2,w3,w0,0xfbfbfbfbf0f0f0f0,w1,w4,w5],[w2,w3,w0,0xfcfcccccf0f00000,w1,w4,w5],[w2,w3,w0,0xfcfcf0f0cccc0000,w1,w4,w5],[w2,w3,w0,0xff000000fff0f0f0,w1,w4,w5],[w2,w3,w0,0xff00f000f000f000,w1,w4,w71,w5],[w2,w3,w0,w1,0xff00fff00000f0f0,w4,w5],[w2,w3,w0,w1,0xff0f0f0fff000000,w4,w5],[w2,w3,w0,w1,0xff0fff000f0f0000,w4,w5],[w2,w3,w0,w1,0xfff0f0f0ff000000,w4,w5],[w2,w3,w0,w1,0xfff0ff00f0f00000,w4,w5],[w2,w3,w0,w1,w18,w220,w10],[w2,w3,w0,w1,w18,w71,w10],[w2,w3,w0,w1,w18,w11,w12],[w2,w3,w0,w1,0xffff000000ff0000,w11,w5],[w2,w3,w0,w1,w38,0xffffaaaaafafaaaa,w5],[w2,w3,w0,w1,w38,w129,w5],[w2,w3,w0,w1,w38,w11,w5],[w2,w3,w0,w1,0xffff000033330000,w11,w5],[w2,w3,w0,w1,w203,w11,w5],[w2,w3,w0,w1,0xffff0000aaaa0000,w11,w5],[w2,w3,w0,w1,0xffff0000f0f00000,w11,w5],[w2,w3,w0,w1,w4,0xffff00ff00000000,w12],[w2,w3,w0,w1,w4,0xffff0a0a0a0a0a0a,w5],[w2,w3,w0,w1,w4,0xffff0c0c0c0c0c0c,w5],[w2,w3,w0,w1,w4,0xffff0f000f000f00,w5],[w2,w3,w0,w1,w4,w39,0xffffafafaaaaaaaa],[w2,w3,w0,w1,w4,w39,w128],[w2,w3,w0,w1,w4,w39,w12],[w2,w3,w0,w1,w4,0xffff0f0faaaa0a0a,w5],[w2,w3,w0,w1,w4,w239,w5],[w2,w3,w0,w1,w4,0xffff333300000000,w12],[w2,w3,w0,w1,w4,0xffff3333f0f03030,w5],[w2,w3,w0,w1,w4,w238,w5],[w2,w3,w0,w1,w4,w237,w5],[w2,w3,w0,w1,w4,w236,w5],[w2,w3,w0,w1,w4,w205,w12],[w2,w3,w0,w1,w4,0xffff5555f0f05050,w5],[w2,w3,w0,w1,w4,0xffffa0a0a0a0a0a0,w5],[w2,w3,w0,w1,w4,0xffffaaaa00000000,w12],[w2,w3,w0,w1,w4,0xffffaaaa0f0f0a0a,w5],[w2,w3,w0,w1,w4,0xffffaaaaf0f0a0a0,w5],[w2,w3,w0,w1,w4,0xffffc0c0c0c0c0c0,w5],[w2,w3,w0,w1,w4,0xfffff000f000f000,w5],[w2,w3,w0,w1,w4,0xfffff0f000000000,w12],[w2,w3,w0,w1,w4,w241,w5],[w2,w3,w0,w1,w4,0xfffff0f033333030,w5],[w2,w3,w0,w1,w4,0xfffff0f055555050,w5],[w2,w3,w0,w1,w4,0xfffff0f0aaaaa0a0,w5],[w2,w3,w0,w1,w4,w71,w5],[w2,w3,w0,w1,w4,0xfffff0f0f0fff0f0,w5],[w2,w3,w0,w1,w4,0xfffff0f0f3f3f0f0,w5],[w2,w3,w0,w1,w4,0xfffff0f0f5f5f0f0,w5],[w2,w3,w0,w1,w4,0xfffff0f0fafaf0f0,w5],[w2,w3,w0,w1,w4,w11,w161],[w2,w3,w0,w1,w4,0xfffff0fff0f0f0f0,w5],[w2,w3,w0,w1,w4,0xfffff3f3f0f0f0f0,w5],[w2,w3,w0,w1,w4,0xfffff5f5f0f0f0f0,w5],[w2,w3,w0,w1,w4,0xfffffafaf0f0f0f0,w5],[w2,w3,w0,w1,w162,w5,w12],[w2,w3,w0,w116,w4,w135,w5],[w2,w3,w0,w116,w4,w5,w134],[w2,w3,w225,w1,w4,w11,w5],[w2,w3,w227,w1,w4,w5,w12],[w2,w3,w102,w1,w4,w11,w5],[w2,w3,w102,w1,w4,w5,w12],[w2,w94,w0,w104,w1,w4,w5],[w2,w94,w0,w103,w1,w4,w5],[w2,w94,w0,w1,w4,w135,w5],[w2,w94,w0,w1,w4,w5,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1130) (nx := stop_x_6) (decHints stop_P 1389 [0x1e72e120e1825571,0x1e12e20e11e5712,0xe82b2b5532352e21,0x11030032e8e05df1,0x6e1c2251e410010,0x5de05e17e05e5b1e,0x909e95e14e5b1323,0x72202e20e032203e,0x4000e20e04e25eeb,0xe27e6b22be94e86e,0xb7217210e2330033,0x3011030032e86ed,0x11330032e5b6ea30,0xe01e83230e510013,0xe09e8b1e11e03e13,0x330030e88e40e719,0xe0b1e09e8b1e40e2,0x213e22e9b17e0b35,0xe2101e13e25eeb0e,0xea77be0b4e5b6e60,0x23e722030034e5b6,0xe61e10e205e19e9b,0xe73033030030e88,0x11330031e27eeb22,0x3231b250e2530033,0x330030e8f05df2e8,0xe86e40e240e730e2,0x24f81df0e403ecb4,0xb2e5b4e60e76241e,0xe84e40e2422e75ec,0xe29c3e41e21e1c2,0x1e71e21e9c225e9c,0x203ecb2e86e60e26,0x5e8c0e28c4e72d0e,0xe241e71e21e8c22,0x4112e21e1c2e86e4,0xe91e19e9b0e2cc0e,0xe719e09e8b3e939,0x8b1e10e205e19e9b,0x5e17e9b0e719e07e,0x34e5b6e61e10e20,0x4e86e43003011030,0x19e7b1e431133003,0xf5e91b1b99030033,0xbe0b09e6b300015d,0xdf1232ae4c991b1b,0x32ae7c0b00fe1011,0x79efc900fe0cbf02,0x4e59e0229e3d9e17,0xdf4b24454b04e10f,0x2e4b0e0f42e0632,0xf5e202e80042254b,0x1b1e20cc22e0832d,0x4be64df821df221b,0x4b1e20e4b88115df,0xb1b22d2d4b4bcc4b,0xe70330e700e8b021,0xf4b7662b1e604e62,0x2b7e70f4e4b2e016,0xb4b04e4b2e022766,0xe05e702e5b006772,0x4b02d721b1b5e4b2,0x4b02e701e7004400,0x1b1b5e4b2e70e055,0x202e700e702e8b07,0xe9b17220cc2e20e0,0xfb2ea211e2331e20,0x303223032b2b3e,0x2e43e5735df51e2b,0x30322303663efb,0x7e5d3e4a35df41e6,0xb35df16e0221e077,0x51af4b1e414e43e1,0x77e90f3e4b3e1244,0x54b13e4b3e124457,0xb3e11e216e811422,0x779e6b2121ecc2e4,0xf3232e512e57e6b0,0x3ae8215df4b384d,0x112cc73e2121003,0x15e21144114b1102,0x3003038e82ea1f2,0x3efb0e435e617213,0x63033e1c4b24b266,0x64b7e5d3e4e35df4,0x4403433e1c4b5506,0xe044332e4045df46,0xb24b2404b1e41e16,0x4e1245df12e02e14,0x223b2216e211554b,0x323003038e86e621,0x303032efb2ea6e4b,0x5e22e9b14e4b0030,0x3032231319e7b21,0x6e9b3e2b7e4b02b0,0x4883e44e4b003031,0x9e5d4e4b003036e8,0xd214e20e172e19e0,0x15df35354b274df2,0x5e4b0700303ae5b3,0x8e5b2e71f2202e2d,0x8e5b6e44e4b00303,0x4ea44335e4b00303,0x2354e4b003036e5b,0xb1e11e03e15e8003,0xf1e11e03e11e07e8,0x200e715e06e82e71,0xe715e05e8003235,0x79e8b0e719e07e8b,0x9b5e4b9773660e4b,0x1f1e11e03e11e07e,0x355e4b1e16e5b2ea,0xe4b1e15e5b117132,0x9e9b5e4b5e17e9b5,0xb4b3e20b2231e242,0xbe0b7e80b0b3e2b4,0x80e71fbe98e5b4ea,0x6e5b0ea1f5e4b06e,0x8b8b228b8b773e21,0x338e20e8b0e2322,0x9b229b9b1e7228b2,0x38e70e9b0e23229b,0xe2de3d771e29b213,0xfc7227252232b231,0x21e722535731e7de,0xfb0e2b2233e2be6b,0xefb57733e7be7b3e,0x5]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ (stop_d_7_5 ++ (stop_d_7_6 ++ (stop_d_7_7 ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10))))))))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10))))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1603 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[0xa0a0a0a,w32,w2,w3,w0,w1,w4,w5],[w136,w7,w2,w3,w0,w1,w4,w5],[w47,w45,w2,w3,w0,w1,w4,w5],[w47,w19,w2,w3,w0,w1,w4,w5],[w47,w29,w2,w3,w0,w1,w4],[w47,w32,w2,w3,w0,w1,w4,w5],[w47,w14,w2,w3,w0,w1,w4,w5],[w47,w13,w2,w3,w0,w1,w4],[w47,w6,w2,w0,w1,w4,w5],[w47,w7,w2,w3,w0,w1,w4,w5],[w47,w21,w2,w3,w0,w1,w4,w5],[w47,w2,w9,w0,w1,w4,w5],[w47,w2,w3,w22,w0,w1,w4,w5],[w47,w2,w3,w0,w1,w4,w11,w5],[w127,w19,w2,w3,w0,w1,w4,w5],[w127,w14,w2,w3,w0,w1,w4,w5],[w127,w2,w3,w22,w0,w1,w4,w5],[w127,w2,w3,w0,w1,w4,w11,w5],[w20,w45,w2,w3,w0,w1,w4,w5],[w20,w117,w2,w3,w0,w1,w4,w5],[w20,w19,w2,w3,w0,w1,w4,w5],[w20,w143,w2,w3,w0,w1,w4,w5],[w20,w29,w2,w3,w0,w1,w4],[w20,w32,w2,w3,w0,w1,w4,w5],[w20,w70,w2,w3,w0,w1,w4,w5],[w20,w62,w2,w3,w0,w1,w4,w5],[w20,w14,w2,w3,w0,w1,w4,w5],[w20,w13,w2,w3,w0,w1,w4],[w20,w6,w2,w0,w1,w4,w5],[w20,w16,w2,w3,w0,w1,w4,w5],[w20,w36,w2,w3,w0,w1,w4,w5],[w20,w8,w2,w3,w0,w1,w4,w5],[w20,w113,w2,w3,w0,w1,w4,w5],[w20,w15,w2,w3,w0,w1,w4,w5],[w20,w7,w2,w3,w0,w1,w4,w5],[w20,w31,w2,w3,w0,w1,w4,w5],[w20,w21,w2,w3,w0,w1,w4,w5],[w20,w2,w67,w3,w0,w1,w4,w5],[w20,w2,w9,w3,w0,w1,w4,w5],[w20,w2,w9,w0,w1,w4,w5],[w20,w2,w126,w3,w0,w1,w4,w5],[w20,w2,w3,w25,w0,w1,w4,w5],[w20,w2,w3,w22,w0,w1,w4,w5],[w20,w2,w3,w0,w51,w1,w4,w5],[w20,w2,w3,w0,w105,w1,w4,w5],[w20,w2,w3,w0,w1,w4,w129,w5],[w20,w2,w3,w0,w1,w4,w11,w5],[0xff00ff00,w19,w2,w3,w0,w1,w4,w5],[0xff00ff00,w14,w2,w3,w0,w1,w4,w5],[0xff00ff00,w2,w3,w22,w0,w1,w4,w5],[0xff00ff00,w2,w3,w0,w1,w4,w11,w5],[w30,w45,w2,w3,w0,w1,w5],[w30,w19,w2,w3,w0,w1,w5],[w30,w32,w2,w3,w0,w1,w4,w5],[w30,w70,w2,w3,w0,w1,w4,w5],[w30,w62,w2,w3,w0,w1,w4,w5],[w30,w13,w2,w3,w0,w1,w4],[w30,w6,w2,w0,w1,w4,w5],[w30,w16,w2,w3,w0,w1,w4,w5],[w30,w36,w2,w3,w0,w1,w4,w5],[w30,w8,w2,w3,w0,w1,w4,w5],[w30,w15,w2,w3,w0,w1,w4,w5],[w30,w7,w2,w3,w0,w1,w4,w5],[w30,w31,w2,w3,w0,w1,w4,w5],[w30,w21,w2,w3,w0,w1,w5],[w30,w2,w67,w3,w0,w1,w4,w5],[w30,w2,w9,w3,w0,w1,w4,w5],[w30,w2,w9,w0,w1,w4,w5],[w30,w2,w3,w25,w0,w1,w4,w5],[w30,w2,w3,w22,w0,w1,w5],[w30,w2,w3,w0,w51,w1,w4,w5],[w152,w32,w2,w3,w0,w1,w4,w5],[w137,w7,w2,w3,w0,w1,w4,w5],[w45,w32,w2,w3,w0,w1,w4,w5],[w45,w14,w2,w3,w0,w1,w5],[w45,w13,w2,w3,w0,w1,w4,w5],[w45,w6,w2,w0,w1,w4,w5],[w45,w7,w2,w3,w0,w1,w4,w5],[w45,w24,w2,w3,w0,w1,w4,w5],[w45,w2,w9,w0,w1,w4,w5],[w45,w2,w3,w23,w0,w1,w4,w5],[w45,w2,w3,w0,w1,w4,w5,w12],[w77,w2,w3,w0,w1,w18,w4,w5],[w77,w2,w3,w0,w1,w4,w5],[w117,w13,w2,w3,w0,w1,w4,w5],[w117,w2,w3,w23,w0,w1,w4,w5],[w117,w2,w3,w0,w1,w4,w5,w12],[0xcccccccccccc,w2,w3,w0,w1,w18,w4,w5],[w19,w32,w2,w3,w0,w1,w4,w5],[w19,w70,w2,w3,w0,w1,w4,w5],[w19,w62,w2,w3,w0,w1,w4,w5],[w19,w14,w2,w3,w0,w1,w5],[w19,w13,w2,w3,w0,w1,w4,w5],[w19,w6,w2,w0,w1,w4,w5],[w19,w16,w2,w3,w0,w1,w4,w5],[w19,w36,w2,w3,w0,w1,w4,w5],[w19,w8,w2,w3,w0,w1,w4,w5],[w19,w112,w2,w3,w0,w1,w4,w5],[w19,w15,w2,w3,w0,w1,w4,w5],[w19,w7,w2,w3,w0,w1,w4,w5],[w19,w31,w2,w3,w0,w1,w4,w5],[w19,w24,w2,w3,w0,w1,w4,w5],[w19,w2,w67,w3,w0,w1,w4,w5],[w19,w2,w9,w3,w0,w1,w4,w5],[w19,w2,w9,w0,w1,w4,w5],[w19,w2,w159,w3,w0,w1,w4,w5],[w19,w2,w3,w25,w0,w1,w4,w5],[w19,w2,w3,w23,w0,w1,w4,w5],[w19,w2,w3,w0,w51,w1,w4,w5],[w19,w2,w3,w0,w118,w1,w4,w5],[w19,w2,w3,w0,w1,w4,w5,w128],[w19,w2,w3,w0,w1,w4,w5,w12],[w35,w2,w3,w0,w1,w18,w4,w5],[w35,w2,w3,w0,w1,w4,w5],[w143,w13,w2,w3,w0,w1,w4,w5],[w143,w2,w3,w23,w0,w1,w4,w5],[w143,w2,w3,w0,w1,w4,w5,w12],[w29,w32,w2,w3,w0,w1,w4,w5],[w29,w70,w2,w3,w0,w1,w4,w5],[w29,w62,w2,w3,w0,w1,w4,w5],[w29,w14,w2,w3,w0,w1,w5],[w29,w6,w2,w0,w1,w4,w5],[w29,w16,w2,w3,w0,w1,w4,w5],[w29,w36,w2,w3,w0,w1,w4,w5],[w29,w8,w2,w3,w0,w1,w4,w5],[w29,w15,w2,w3,w0,w1,w4,w5],[w29,w7,w2,w3,w0,w1,w4,w5],[w29,w31,w2,w3,w0,w1,w4,w5],[w29,w24,w2,w3,w0,w1,w4],[w29,w2,w67,w3,w0,w1,w4,w5],[w29,w2,w9,w3,w0,w1,w4,w5],[w29,w2,w9,w0,w1,w4,w5],[w29,w2,w3,w25,w0,w1,w4,w5],[w29,w2,w3,w23,w0,w1,w4],[w29,w2,w3,w0,w51,w1,w4,w5],[w221,w2,w3,w0,w1,w4,w5],[w222,w2,w3,w0,w1,w4,w5],[0xff0000ffff0000,w2,w3,w0,w1,w4,w5],[0xffffff00000000,w2,w3,w0,w1,w4,w5],[w146,w32,w2,w3,w0,w1,w4,w5],[w146,w2,w3,w0,w1,w4,w5],[w144,w32,w2,w3,w0,w1,w4,w5],[w144,w2,w3,w0,w1,w4,w5],[w32,w14,w2,w3,w0,w1,w4,w5],[w32,w13,w2,w3,w0,w1,w4,w5],[w32,w6,w2,w0,w1,w4,w5],[w32,w36,w3,w0,w1,w4,w5],[w32,w7,w2,w3,w0,w1,w4,w5],[w32,w7,w3,w0,w1,w4,w5],[w32,w21,w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1603) (nx := stop_x_7) (decHints stop_P 7937 [0x20e355e72df52122,0xe0c22292df22bb8,0xf0ea04f3ea2e2332,0x3f9b2985f90e2a13,0x20e5f1f521b53e22,0xa335ae4df551558a,0xc0ca9f4df8f4dfa,0xdf0e2be05df2b553,0x7b997b7b5ea2b605,0x7aa5d3f551b53e2b,0xb2b53c53fa33f557,0x12105546f551b552,0x2401e3ea1df224ea,0x4f776ea5cf043b3b,0x22f551b1b5513e39,0xf54b2b4b32ea30e5,0x2df4b41b2551ee0,0xb0b0b3b241b4b4bf,0x6b006b402df222ef,0x2b2b433aa333e4b0,0x4b4b1b1b2e4b3113,0xfbb5f0b6b4b4ba5f,0xcc4b4bf3f4b2b70e,0xe1b0e1e1f1b44bcc,0x3134106e1b352df6,0x1e46ee1f1f6f93e4,0xc4fb41e2b2edc545,0xedb45f0edcb2fdcd,0xf65f2ee1fdc11dc1,0x5d92df551b551ee1,0x2292df25ea1211b5,0x32e2b0e37582df74,0x30c0c353eac332ea,0xa2f551b1b53e2b0e,0x407750e732ea30e5,0xedb0041b77cf2df7,0xb2b3b3b1e9001e74,0x5e9773edb330e702,0x2e92e2b72f771b1b,0xdf1b465f990e7997,0x23df6e1b11b1b203,0x431341823df6e1b3,0xf44f43f2e10e1b2e,0x435f17fe1f195fe1,0x77445452e4c5451e,0xb4e3f0e4c64f4c4c,0xf3f784f7114c4c45,0xe8d116e314c14c7,0x8d083df0e8d283df,0x6d0e8d0e31e0c31e,0xb96e3115fe300e8d,0xe3e3f0e8d0e5bfbf,0xf551b5545f1e8d15,0xdf5ea1511b55525d,0xf8f4dfaa215dfbf4,0x35ea2e2b0e3a9f4d,0x55f551b1b53e2b2e,0xb53c32ea30e50e35,0x11b553b550552b2,0xa675dfa775df4ea0,0x76ea0040e3b400e3,0x551b1b5513e325f7,0x9962f34ea2e3554f,0x5ca5e311351ec0f5,0x526df0e5c726df5c,0xc5ca2c40a2e30e5c,0xc0c08fe3102fe305,0x4f1e5c19b5f14f90,0x5edbb2f1e5c15e36,0xb0041b25276df240,0x2e2b38e9566df222,0xb1b6e94b0e934399,0xd9984f1e9775f991,0x8b006e5b0b72bede,0xb773f6df071ee1f0,0xf07df741b773b241,0x78b7735354b62f77,0x131e70e4b3e5b14f,0x1b1b771e1f3e4b13,0x2af4b4b1b24e1f77,0xe11f3b4b4b1b4b4b,0xf202df4b2b02df25,0x33e4b06b004b302d,0x2e4b3113662e11f3,0xfb11f4af4b4b1b1b,0xf2df660040e4b74e,0x1e74e60661b66d,0x6330e70663b3b1e9,0x1df771b1b5e9773e,0x5e67665e5b0e680,0x260661b66376df66,0x6432e638e9466df2,0x977e94b9961e93bb,0x772e17df25e71f2e,0xb3b2708b007f86df,0x3b771b742f6df073,0x71f77e07df771b24,0x1313660e4b7e5b4e,0xc1df4b4b1b275e4b,0xaa3350e2d1b4b4b0,0x4b1e2d030030ea33,0x2efb90e4b1b1df4b,0x4b10e7b114b9af77,0xb97ffbfbc5f97b2e,0x274b4b2d2d252fbf,0xb4b4b8c1df4b4b1b,0x1e2d03003448ead1,0xead0e4b5c1df4b4b,0xff41df4b7951df74,0x17710e7b114b051d,0x4b1ecc22424efbad,0xb4b12104b4ba22df,0x6b0b2efb8f1df6b6,0x2df4b4b1e2d06b00,0xb541df7b7b0e4b80,0x1b2e4b7b114b92ef,0xfbe7f651df4b4b1b,0xe7b22ecc20e4b70e,0x3118e7b0990990,0x76e7b220991e2d03,0xdf2d1b1b4e92ae97,0x3e1be42df2e1b752,0xf7e2d552df08e1b1,0xf88311df7e2d451d,0x136f37f88c7f011d,0xaf28f1e81e2d47f1,0x218faf1e8a9f818e,0xf771e2d27f0e2d0e,0xc30ea33aa3370a2d,0x2b72f82df27730c0,0x2f5b773c722a82df,0x1e5bc41df5b7e2fe,0x7551df7b793f93f1,0x7f5b777b3e794b4b,0x92f7722e77b7b5bd,0xf2773bcbc3445ead,0xad224b2df6728b2d,0x7194b4b77b11774e,0xe123e5bad72ead0e,0xdf2703003115e7b0,0xe7b224c2df0728c2,0xb0e7194b4b0e7b16,0x3df7722e799173e7,0x1e9004e5b2b66700,0xdf7b7b7220993b3b,0x771b1b5e94e5b141,0x73e95b797f9351df,0xdf1b727f721e70e9,0x13df2e1be33df303,0xf723df8e1b13e1b9,0x421df1721df1623d,0x21df22e11b1b1e81,0x21df22d1751df2dd,0x88321dfc9f882bfb,0x22d9f1bf1167f57f,0x4bf821df1e8121df,0x185bf1e8d11df818,0xe2f0e8d12258f2e2,0x473df0e8d30e8d2e,0x7b7b0e10e8d18d8d,0x1e8d193df6d1e8d,0x5c9ee2f0e8dc83df,0xe7b5b5b131df5efb,0xfbfb9031df0e93f0,0xbfbfb91e93f19919,0x98dd11df0e8d15b5,0xb9d0e7ba9f0e8d7e,0xe7b330e9d7dc3df7,0x30e433a5b3dfa9d2,0x7dbc3df7d9d60e7b,0x3e7b9d9d6c3df69d,0xafa41df7b7a51df7,0x7b177194b4b2e7b8,0x9d7b68f0e7b6bf1e,0x9dc9f9d40e7bad9d,0x4df7b1e6c011df9d,0x7b6c2e7b331e6ce0,0xe7b3441e7bdd3df,0xf66c0d2f3df0d6c6,0xfe2f2e7b6c6cde3d,0xb3c7be31df7b7be2,0x6af97b4bcaf4b3e7,0x72e7b7af17b1e6c1,0x7f6c6c57f6c41e7b,0xd7564df7bcd0e7b3,0x4df7bcd2e7b330ec,0xfcd03003111e7bd4,0x4df0cd60f364df60,0xdf772e7b11cdcde5,0x177194b4b0e7b341,0xe7b11992e7b731df,0xcd1480df7b031df1,0x990e7b47fcdcd1bf,0x3448e7b1b99b64df,0xe90993b3b990300,0x1b6e9241df773e7b,0xdf2e94e7b5af991b,0x1ebd331ebd0e9121,0x2e7b2b4df5bd4ead,0xfbd60e7b3440ead,0xc4df6bd30f8c4df3,0xf1e7b772eadbdbd3,0xb9b31df7b7b93f93,0x31df1e7b177194b4,0xbdbd7bd31df0e7bc,0xbd2bfbd47badad7b,0xe3c331e3c311dfbd,0xe4df53c0e33c5151,0xc2b30c0c30ea33aa,0xdf2b3cecf05dfec3,0xd5b5bad773c3c505,0x194b4b97b117b0ea,0xdfa31df3c7bf1e3c,0x31df7b777b6bfc31,0x1dfb9f7b7b731dff,0x3c321df3c57b7b13,0xc0c41f0e7bc7f3c,0x541f2e7b330e41f7,0x3003111e7b155df,0x1f01f765df01f41f,0xb1141f41f265df04,0xb4b90e480df772e7,0x92e7bf31df177194,0x1f67f41f17b7b119,0x85df9909936f41f4,0xa33aa3350991b992,0x993b3b99030030e,0xf779ad5b5b94b0e9,0x1df991b1b6e9631d,0xe97b9968fd31df83,0xc0f0e9d9f0e9d5f2,0x1413ee2f4ead9c0f,0xc344bb5b5b1ee2f4,0x5b8de5df85b63bcb,0x7b7b6ead889e5df6,0xb1b1e5b4b4b95b11,0x5bad1e5b331df181,0xad3e090df4e7b83e,0x3003110ead3e7b3e,0xf05c2c416df2c5c0,0xdf778e7b5c5cf06d,0xd177194b4b90e090,0xd7b9e2f3e7bad7ba,0xdf5c193f7b19919a,0xc30e5c28f5c5c821,0x90df0e5c2a5df0e5,0xc5e93f0e17b7b0e0,0xf01e5c736df2c1e5,0xbb9f1e7b0e5c136d,0x7bc5f7b92e7bd7f7,0xdf7b090df7b1991,0xdf9e2fe2f090df09,0x1b7f7b199197b090,0xe7fe41df993f93f1,0xc7e95c4bf0e5c119,0x36df994eadeaf0e5,0x3003444ead1b999,0x3ead0e90993b3b99,0x78f991b1b6e9fb77,0x3f8e7b88483efb99,0xe7b1e93f32e13e9,0xfb0f656dfb0ff0f0,0x7bf0ff0f156df0f0,0xb4b97710e7bb7fbe,0xf21df17b1ef0f194,0xf0f5bff0f1997117,0x68862b662bfaff0f,0xf90011b993b99099,0x220993b3b4e9166d,0xefbad5b97baaf7b9,0xf121b1b6e94b0e90,0x22eed22e9799e21d,0xe7b71d6df1e75e7b,0xd6df672bd6df2770,0xb3e75e7b0e77b227,0x15e7b23e74b791e7,0x1b994e6df990e7b1,0xe90993b3b9904e7b,0x8f917911df77e7b0,0x3e9daf991b1b5e95,0xb1e2d03003445e7b,0x7b1b4b4b0f6df4b4,0xb4b4b807df4b4b3e,0x7b251df5e7b0e4b7,0x75e4b1e7b422477b,0xb004e5b3a5df8b8b,0xf771f6df071e2d08,0x641df4bd5f77d07d,0xb3e5be41df7b4b4b,0xd3e4b1717b3e70e4,0xb13232d120e1b212,0xb226e6b120e6b310,0xb6e0b002e6b337e0,0xb071e0b10b0b1b1,0x7c0e03031010e03e,0x3e03b3b99001e76e,0xe1b4e07702e7c33,0x3d4e97000e7c0110,0x6df2290e0303109e,0x6b6b05e3d36e936,0x1e76e8b6e970e93e,0x3ee6df073b3b1e0b,0x8b00171323120e8b,0xbe0f6de0b1e7079e,0xfa1df0b3e61e1d03,0x1df6e3b0e06ee0f0,0x2ecb562ea16e3bb8,0xe1d8bf1d1d6fb2ea,0xe0f1d001d1ea9bf0,0x3bcc0b1ee0f56f2e,0xcc602df7eccf22df,0x3e3b681df2e3b7e,0xb5ba8fd81df18e3b,0xbfcbf5b5bebf66f5,0x1e5b1ecc261df00f,0xabf5b05b761dfc8f,0xc0e705b861df1e5b,0xf770201eccbbf0ec,0x37862df770771a2d,0x25530c0c1e73edb3,0xf6769f69f5b1e2b2,0x5f1d70e07766981d,0x702b2b3b3b2b2b0e,0x20524e5bdb55763e,0x6bb66066ab2df660,0xe622443bcbc1e76e,0x663b3b6601d00774,0x424e5b674e60e710,0x330077cc2df71e0,0x2ac2df2002e1d33,0x6e1d23e071c2df7,0xe710e03b3b01e1d,0x1b7102e70e02e1d0,0xdf2e1b043df403df,0x3e1b223df6e1b813,0xe81071df1371df11,0x3b971df22e11b1b1,0xe61df871df23b13b,0x18ffcf88a7fe9f88,0x6f22dbfabd61df11,0xf81838f77f1e8ab5,0x248f221898f1e8b8,0xe69f0e01e0b2bbf2,0xe0373df0e030e02,0xae0f73df0e0383df,0xf5e69f0e09e69f6d,0xbaf0e00ecb5b5bd8,0xbf5e0199109bf1e0,0x301be0b8f1e8d10a,0x65e1d066ec3df663,0xf60c3df2e64b3df6,0x772e6eb3ecb6eb3d,0x663b3b4ecb881df,0x1df2ecbdb1e61771,0xf60e1d66dbcbcbe7,0x330469d9de9f9d66,0xf68e1d066214df66,0xb3ecb65e3df67e3d,0x81df6669f69f2e6e,0x10663b3b4ecb2b64,0xb72e6781df161e6c,0x66c6cfcf6ccbf4ec,0x330066664df61e04,0xf2e6c44df600e300,0xeb3e06654df6854d,0x3b2ecb581df774e6,0xcb081df17710e03b,0x1dbaf0600116604e,0xcdd61dfcd261df00,0x6bb663e1d04010cd,0xdf2e61b4df66330e,0x440e1d6bb4df6db4,0xd6001e1d772e6eb6,0x1e61771e60281df1,0xe2b381df0e2b662b,0xdfbda8f61d661d60,0x2b2b05046bdbde61,0xdf2b2b02b2bb25df,0xf4df2ba332e2b0e4,0x530c0c2b7f4df2bc,0x1d002b64edb3c2b5,0xb1e3c103b0e2b005,0xb2b770edb181df12,0xbd8fdb2b2b081df2,0x52b3c3ca7f3cebfd,0xe300331e00c2b1e0,0x5df0a330055df500,0xb00eb4e0a55df0c5,0xb2b17714ecb772ed,0xffbf0e010e2b04ec,0x1e01041f41f18f41,0x6e0875df7e034e03,0x18e0f71df6e01e3b,0x65e71df0e6381df5,0x1d1d61d2ea3e065,0xdbf2ec0f1e01ea2e,0x1f5df6603e61ec0f,0xc3e5b33bbbb66066,0x65b8e688443bcb,0x5b76f160e1b3e65b,0xc6033e6464e5b61e,0xb41e0331e0331e0b,0x4e0706df0906df0b,0xe00e0b0df77ae6eb,0x69f3e1d61d617711,0x5cc8f001d19911e0,0xe030e0105c5c77f,0xe030e0bc0e01a5df,0xe0426df0e0826df0,0x3ecbdb6db1e62ca,0xb0df6196108bf0e,0x9f69f0b0df0b0df6,0xe0a81df019911e06,0x38f1e5c10761df5,0xa56df1d08e1d1be,0x856dfb46df00331e,0xb4e0946df846df00,0x700e1da81dfbe1de,0xcf11d1ef0f11e07,0x98ff0f861df070e0,0xa76df9e010f0ff0f,0x2e63b7e0766df4e0,0xecb772b0961df0e0,0xb3e01e5b1e01eed2,0xed1e018e03b001e5,0x2e76e61eed48f2e,0x3ecb60d6df663e1d,0x3ecb4e5b6e60e762,0x52022424e73b0e60,0x22bb820e355c72df,0xe23320e0c22392df,0x81df0ea291df5ea0,0xb20b191df0b0e2ae,0x1df223b0e2f81df8,0xdf550558a23e5209,0x4df3f4dfaa3358e4,0x5df51e2b30c0ca4f,0x1ea0e5805df0e5a0,0x53b2556b0b0b6b6b,0x5f55223ea2b1cf2b,0xb22552bec791dfaf,0x5ea0203b229cf223,0x32482df0e2392df2,0xc0c323eac336ea2e,0x1df223b3b2200e30,0x50e21e32233e520b,0xe3b03b3b2d2df3b2,0xaf2df6e3b4f2df6,0xf2e03b3b22e61e7c,0xb1dfe0f6a1df5a1d,0x63a1df4a1dfe0f03,0x62b62b2ecb222b1e,0xa1df80099f68226,0xf22a1df2007c8686,0xdf2212207c07c297,0x1e24ea1223b22143,0x226ea1121b1b5e0b,0xa1df223b3b220300,0x2e0b3e80ea21e52d,0x3df6d6d8006e356f,0x31e6dc73df0e6d48,0x6d88d0b183e31e0c,0xe6d0ae300efe316d,0xd8e0bfb80b0a1df1,0xdf553b526d9bf6d6,0x4df5ea0503b55235,0xdf3f4dfaa315dfdf,0x2502e38ea2e3a4f4,0x534eaaa1df053b3b,0x2552bec0e30e530e,0x4ea1101b521b5511,0x12e3a695dfa795df,0x4f224ea1551b1b55,0x1df053b3b2501e3a,0x2b2e0b32e2b3e39a,0x30e05500f0e0bf8f,0xe2c926df2c2ca5e,0xc61a5e30e2c126df,0xcfe30ae312c2ca5,0x4cfa99f1e2c00c0c,0xc8bf0e2c05e3ac5f,0x3b55096df5515ea2,0x38e0b186df775155,0xb0b0b0ea30b0b2e5,0xdf053b3b25030034,0xe0b22a1df0b227a1,0xe9b116e89255fd2,0xb22407df120e1b21,0x507df221b221b223,0xcf32354bf8f29b22,0xb0e203031e255e84,0xb2e0f203b220e0f4,0xe034ecb5453e44b4,0x1e42e10e00e44e11,0xf03e14b04b04b4b,0x117cf1e1fe1f10e,0x1df5bb43434bb40e,0x6df4f9f5196df4b9,0x353400341e03508,0xb5451e4113434110,0xb410e41100e603ec,0xf0e5dab1df5d5d4f,0x5d005d4efb09b1d,0x17b1df04beb1df4b,0x8b1df14bdb1df4b,0x6fe0fe1f4b2e11e,0xf22122e1f1e0fe0f,0xe24e41223b22243d,0x26e41441b1b5e0b1,0x1df223b3b2203002,0x15e42445e81e424c,0x741443b44296df44,0x432e438e0be76df7,0xb4b0b0b41e0b3bb4,0xf25ea1f220e427e0,0xb112f76df0e2f17d,0xff6df120e1b210e9,0xdf221b221b223b22,0x31e247e84ea1f007,0x6df4e44b4b3e2030,0x3440e04d76df439,0xe41e044fb7e41e,0x14b04b04b4b0e10e,0x22117c1df101003e,0xc1e833aa332ea2df,0x527c82df71e230c0,0x3fa3f822ec2b82df,0xb3fb3f01e86cf82a,0xb4b4b2e2702df6b2,0x6b8dc1df8226b220,0x5e11f42f2272e26b,0xb2df71e23bcbc0e2,0x224e11f5b2df4276,0x11f0b4b4b2e26b00,0xe6b0e073e811f22e,0x6c2df71e23003005,0x6b206e6b5c2df127,0x23e6b0b4b4b1e26b,0xdf3b2720b0b0e200,0xe2df2e3b443df3d2,0xf9f2df8e3b03e3b9,0x6d1df09d1df08f2d,0xd1df72e03b3b1e80,0xd1df7cc0a02dfccf,0x1df0d1df884d1dfd,0x7d1df1d1df885d,0x83d1df7709f2d1df,0x1df808bd1df1af1e,0xe705bcd1df1e5bfc,0x643df22077ed1df2,0x1b1b5e0b3e8aa442,0x4e83f1df6b6b2112,0x224f223b3b1e0b00,0x2e23e0b82f3f0b0b,0x82ea3f838bbf2e0b,0x6de63df6d3836d6d,0x4e6d6b6b1e03806d,0x83df11e6df83df8d,0x1df4efb02c9ea3fd,0x1df0eb3f0e6b883e,0x6b6bfbfb0b08802e,0xdfc1df6d6d808800,0xbf6d6d8e0bfb80b6,0x2fc3df6b7d3326da,0x3dfa7d2e6b330e7d,0xe7d0e6b30e633aea,0x3df47d9d9c3df9d1,0xf6b2c02df23e6b7c,0xb0222e6bdf1df16,0xb6e1df1e6b0b4b4b,0xb11f6b19f7d7d0e6,0xf7d7d0d1df7d60e6,0xd2b24df6b0d33266,0x3df6b0d2e6b330e0,0xe0d0e6b3661e6bcd,0x3df40d6c0f3df6c1,0x6ba3fa3f0e6b22ee,0x3b23e6bec6b39f6b,0x4b6b6baf1df06b3b,0x6bbf1df0b6b4b0bf,0xd1d1df0d61e6b22e,0xdf6b60f332cbf0d0,0xf2e6b330e60f2764,0x3001e6b744df6b60,0xd164dfcd1e60f300,0x2e6b00f54df160fc,0xb0220e6b5f1df22,0x2e6b9e1df0b4b4b,0x6b2e1df1e6b0b0b0,0xf2d1df60f0780df,0xb0b332261df60f6,0x68e6b3b0b0b774df,0x6b10b0b1b1b6e0b6,0xb3b4e0b4f1df224e,0x6b0b0b6f1df0b0b3,0x20e0b3d1df2e0b4e,0x430f3323330f30f4,0xbba4df530f2e6bbb,0xe6b3660e9a0df2e6,0xfbd6c4dfbd1e30f0,0x211f1e6b4c4df430,0xf6b6bb3fb3f1e6b2,0x6b4b4b0b0220de1d,0xf30f0e6bee1df2e,0xdf9a0df6b6b96f3,0x30f4d1df30f66b9a,0x3233ec3b52a8f30f,0x4df5ec0e3ec50503,0xc30c0c30edb33a8e,0xf5ec3cb05df3c1ee,0x11f889a0df22705d,0x1df1eec06b006b0e,0xb4b4b0bce1dfecbe,0xb226b6e1dfee1df0,0x1df6b6b9e1dfa6f6,0xfec2b6b6b3e1df2f,0x1f332ebfecec5d1d,0xe6b330e01f20c0c0,0x1e6bc45df501f2,0x65df41f1e01f3003,0xb00365df101f41f5,0x2200e780df222e6,0x2e6ba6f0b4b4b0b,0x1df01f06b6b0b0b0,0xb112fbf01f01f7d,0xb0b3b0b0baa5df0b,0xb2b2b433aa33510,0xb4b4b10b0b1b1b6e,0xb8e1df220b11f880,0xb29f0b0b3b3b4e0,0xb6b0b0b19f96f0b,0xf0e0b3bf0b09f4e,0x3ea3f4e11f0b0b0,0xbc0e8bb88330e804,0x85bbe5df5b1e83bc,0x6b86e11fae5df4,0xb5e1df883b3b1e8,0x6b5b3e811f2e84b8,0x6b3e11f3e190df4e,0xe2c3003000e11f3e,0x6df12c5c216df5c1,0xe190df228e6b01,0x6b11f0b4b4b0b022,0xb0b0a3f3e6b11f,0xc0b3f6b6b11f6b0b,0x30e2cc8f2c2c1af2,0xdf0e2c685df0e2c,0x5eb3f0e06b6b0e19,0x11e2c536df5c4e2c,0x6b2f1df1e6b236df,0xb00b0b02e6bdc1df,0xb190df6b6bb5f6b0,0x3fa3f190df190df6,0x6b190df0b00b0b0a,0x3fb3f00ff1df6b0b,0xb2cbd1df0e2c00b,0x2c2c8e0be7f002df,0xb11253352c761df,0x11f3b0b0ba36df0b,0xb0b1b1b6e0b664e,0x3b4e0bfb224e11f1,0xb1e0b4e1df0b0b3b,0xb3f8e6b0e0b5b3ef,0xf0e6b1eb3f32e03e,0xff0f456dff0f1eb0,0xf1dfbe6b256df1b0,0x3b3b26b02200e6bf,0xb4b4b0b1e1df06b,0xb0fcd1dfb0f02002,0xa445861dfb0f0b0b,0x21b0b0b11245b5ba,0xe0b166df0b1101b7,0xdf6b0b10b0b1b1b6,0xfbfb811f80b6bec1,0x73b3b4e0b4b0e0b,0xe0b20b73e0b0e1df,0xc6df1e25e6b27fd2,0x79d6df71e20e6b27,0x5e6b0e26b8d6df42,0x4b20b0e201e6b3e2,0xb0b332005e6b722,0xb4e6b3b0b0b6e6df,0x8e6b10b0b1b1b2e0,0xbed1df0b02bc1df2,0xcc1df0b0b3b3b3e0,0x4b3113665e6b5e0b,0xbbf6df4b4b1b1b2e,0x6df4b4b3e6b3b4b4,0x67765e6b0e4b6bdf,0x25e4b1e6b26b2b4f,0x9b114e8785df9b9b,0x22cf6df120e1b1e2,0xb9f1df4b3bfef6df,0xe4b7e8002df6b4b4,0x20cc70e20206b220,0xbaa4454b4b21ecc2,0xb117df4b4b2e01ef,0xb4b4b10e03b3b0e4,0xefb1e04b4b1e11b1,0xb10e04b1e04b0e00,0xdf12d2d10cc05e14,0x22dfb91df4b11722,0xb585dff12df34b30,0xe0bbfb34b3fbbb4,0x4b003622df1e034b,0x822df00e2dc22df,0x10eccb22df4b111b,0xbfbc12df3b1922df,0x522dfd12df912dff,0xf00e12dfa12df88f,0x14b4b104b4b0b12d,0x22dffb8cffb122df,0x812dffb0fb322df2,0x512df00422df5efb,0x89f04bc22df4b00,0x12df14bb22df4b11,0xdfcc2d2d2e11e017,0x101132d1ccccd22,0x1e11e26e4c0e1313,0x22e4c331e11b1b12,0xe10013b3b22e10e,0x19efc4e0b2110e4c,0xb76df770b0e13130,0xb7b7b15efc36e0b,0xe91e26e9b6e0b26e,0x3236f6df121b1b3,0xe2129e9b02032302,0x22fa2df22121be93,0xe23ea332162df221,0xf79f3ea0e230c0c1,0xe12244152df4279,0x1b1b53e2452dfdc2,0x2155e80ea2422112,0x4bb22122cb2df221,0x5e40e23bcbc1e26e,0x441b1b43e2dc0022,0xdf21e145e8424e41,0x2115edc331122dc2,0xe12eb2df0e2bc2df,0xb13e21206edc0221,0x14e2112edc1e11b1,0xe3b943df5d2df3b2,0xb3f2df6e3b8e2df2,0x832df0b32df003e3,0x42df72e03b3b1e80,0xdf042df71b01b1b1,0x8732df332df88632,0x2df00932df432df8,0x4d65f77a32df4d53,0x808d32dfc32df1e8,0x5be32df1e5b232df,0xe9727f77f32df720,0xe130e12e79f0e11,0xe1683df0e1d63df,0x79f00e6d7e1a73df,0x2df1e79f11e8019e,0x342df0e10edc8844,0x6d02e145f1e10880,0xbe1a9f1e1232df1e,0xc1440d3df4433110,0x3df2e4da3df445ed,0xd7d1e1c4ab3df42c,0x22edc052df223e47,0xa1e41441b1b44102,0xc0e4642df0e4aa44,0x11df4332df7d0ed,0x44434df443314644,0xe3df49e3df48edc1,0x79f3e40d0d1e1c41,0x3edc54c42df4479f,0xb441f42df043b3b2,0xd3edc22e41441b1,0x1e1464437f4432df,0xe311331144864df4,0xa54df2e4644df410,0x60f60f1e14254df4,0x22055d42df225e4,0x4842df0e11b1b441,0x42df12e40e10e01e,0x47f1532df60f1dc3,0x4bb443edc1411011,0xdf2e4aa4df44330e,0xf40edc47b4df4fb4,0x111edc223e430f30,0x55e40220a42dfdc4,0xdc44b42df0e45544,0x1df4632df30fdc44,0xe35df55151464431,0xa332e55d4df55155,0xc0ca1f4dfaff4dfa,0xdc00545eaecec530,0x55942df053b3b250,0xdf55220ea11b0e51,0x2dfec442dfa55842,0xc51e152b55c7f573,0x5df510e311331e10,0x5dfae55dfaa335b4,0xa0e001f01f1e1a65,0x51e102200e1c222e,0x1f10ea0e1002edc,0x32e101136f1932df,0xb6e1895df7e134e1,0x408e1742df6e11e1,0x545642df0e4b42df,0xdcdc4dc41e2b3e14,0xf2e00f1e11edb2e1,0xf4413e41e00fa32d,0x833bbbb441445f5d,0x489e40e83bcbc3e,0x4542df043b3b1e80,0xc4134e45e844222e,0xb41e1331e1331e1b,0x2e1306df1b06df1b,0xefa0df22be42c2c,0xf3edc4dc41e10220,0x2c1dc1e100b0b079,0x31e101128f1c32df,0xe1bc0e1185df0e1,0x16df0e1b26df0e13,0xca4a1e400e2c7e1f,0xf41b2f1e10a402ed,0xffa0dffa0df4fa0d,0xdf2e100b0b079f79,0xd32df1e2c01e1252,0x18edc10be1eaf1e1,0xdf11331e1c56dfdc,0xf246df11956dfd46,0xdc0b0fb0f2e1346d,0xc02200edc252dfbe,0xe1242df0dc3b3b2d,0x11faf1e32dfb0f24,0x86df4e1796dfae10,0x32df0e12e41b7e14,0x23e42252e1c22511,0x8e11b111e83e182,0xfdf32df0efd221e1,0x233132212e26e41e,0x244221e1c26c6df2,0x12e21edc4e86e40e,0x909fe341e21b0e41,0x3f1b911093b93b90,0xdf952df91afe31e9,0xe915e31199119bc1,0xeb3f3b0b0009fe30,0x310b1b0b1b0b10b1,0xdf0b000b0b001afe,0xde3ae0b911dfa52,0xb56df0e0e96df0e,0x1e01cfe310e01bbe,0xe31ce019910cc1df,0x36df0e12a6df0e1d,0xcfe31e00e11b8e1d,0xce1daf1e100b0b01,0x355a72df523b2210,0xc22492df22bb820e,0x5d82df51e23320e0,0x62df81e5882df0e,0xc20e01e8d52df0e8,0xe2f52df22e52df7,0xe0235df008a24e50,0xc6df00bbbb1e0331,0xb1b4e032e00c2e0b,0xb222ea2c6df11e01,0x1ea7e08222ea6ec,0xdf521b229e01e75e,0xdf22bb820e355972,0xf0e23320e0c22592,0x3ea2782df0e2092d,0xe2a462df0ea762df,0x52e2562df4c20e10,0x18a242210e5662df,0xbb1e1331e1525df1,0xe10c2e12d6df11bb,0x6df01e13b3b1e132,0xb2e4c2251e40e1bb,0x11e83e11e80e12e2,0x22323022de11e25e,0xc3fc3f81e2b0033b,0xc20e022660f2df62,0x223b3b2205f2df7,0x4e8a72df520e33e7,0xe7e82df71e230c0c,0xdb2b2b2677682df0,0x31b22323122772e8,0x3df42f2ff2f2ea11,0x23df4c20e12244f1,0xe3221121b1b53e24,0xc1e8335972df520,0xdf0e2192df0e230c,0x551e80ea21e52382,0x3593df3c62df0e32,0xe33e0c4e3a62df4e,0xd5b18086d86d8080,0x62df04fe315b8d88,0x5e31e5b1e805fe3a,0x3272df385b8b62df,0xe0c6eac3e3f74df,0x72df5e30e72e20e3,0xf5e31e71e214fe36,0x354eac2e3272d62d,0xe35ea2e2b0e30c0c,0x32e2b6e35ea2e2b3,0x3872df3bb22e30ea,0xebb615dfbb372df8,0x2df30c772df0c330,0xe34ea2e2915df357,0x3231ea2e2b30c0c1,0xe8a62df0e3472df3,0x31e71e230c231ea1,0x5002272557732b22,0xc332ea0553b523b5,0xe3b500e30e053ea,0xdf52492df29ea005,0x36ea2e35172df072,0x552bb72df30ea2e]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w32,w24,w2,w3,w0,w1,w4,w5],[w32,w2,w43,w0,w1,w4,w5],[w32,w2,w9,w0,w1,w4,w5],[w32,w2,w3,w22,w0,w1,w4,w5],[w32,w2,w3,w23,w0,w1,w4,w5],[w32,w2,w3,w0,w48,w4,w5],[w32,w2,w3,w0,w104,w1,w4,w5],[w32,w2,w3,w0,w103,w1,w4,w5],[w32,w2,w3,w0,w1,w18,w4,w5],[w32,w2,w3,w0,w1,w4,w135,w5],[w32,w2,w3,w0,w1,w4,w11,w5],[w32,w2,w3,w0,w1,w4,w5],[w32,w2,w3,w0,w1,w4,w5,w134],[w32,w2,w3,w0,w1,w4,w5,w12],[w32,w2,w3,w0,w1,w4,w5,w10],[w32,w2,w3,w0,w116,w4,w5],[w32,w2,w94,w0,w1,w4,w5],[w97,w2,w3,w23,w0,w1,w4,w5],[w97,w2,w3,w0,w1,w4,w5],[w95,w2,w3,w22,w0,w1,w4,w5],[w95,w2,w3,w0,w1,w4,w5],[w70,w14,w2,w3,w0,w1,w4,w5],[w70,w13,w2,w3,w0,w1,w4,w5],[w70,w2,w3,w22,w0,w1,w4,w5],[w70,w2,w3,w23,w0,w1,w4,w5],[w70,w2,w3,w0,w1,w18,w4,w5],[w70,w2,w3,w0,w1,w4,w11,w5],[w70,w2,w3,w0,w1,w4,w5,w12],[w70,w2,w3,w0,w1,w4,w5,w10],[0xc0c0c0ccccccccc,w2,w3,w23,w0,w1,w4,w5],[0xc0ccccc0c0ccccc,w2,w3,w22,w0,w1,w4,w5],[w62,w14,w2,w3,w0,w1,w4,w5],[w62,w13,w2,w3,w0,w1,w4,w5],[w62,w2,w3,w22,w0,w1,w4,w5],[w62,w2,w3,w23,w0,w1,w4,w5],[w62,w2,w3,w0,w1,w18,w4,w5],[w62,w2,w3,w0,w1,w4,w11,w5],[w62,w2,w3,w0,w1,w4,w5,w12],[w62,w2,w3,w0,w1,w4,w5,w10],[0xf0f000000000000,w2,w3,w0,w1,w4,w5],[w14,w13,w2,w3,w0,w1,w4,w5],[w14,w6,w2,w0,w1,w4,w5],[w14,w16,w2,w3,w0,w1,w4,w5],[w14,w36,w2,w3,w0,w1,w4,w5],[w14,w8,w2,w3,w0,w1,w4,w5],[w14,w112,w2,w3,w0,w1,w4,w5],[w14,w15,w2,w3,w0,w1,w4,w5],[w14,w7,w2,w3,w0,w1,w4,w5],[w14,w64,w2,w3,w0,w1,w4,w5],[w14,w31,w2,w3,w0,w1,w4,w5],[w14,w21,w2,w3,w0,w1,w5],[w14,w24,w2,w3,w0,w1,w4,w5],[w14,w2,w100,w3,w0,w1,w4,w5],[w14,w2,w67,w3,w0,w1,w4,w5],[w14,w2,w224,w3,w0,w1,w4,w5],[w14,w2,w9,w3,w0,w1,w4,w5],[w14,w2,w9,w0,w1,w4,w5],[w14,w2,w159,w3,w0,w1,w4,w5],[w14,w2,w3,w25,w0,w1,w4,w5],[w14,w2,w3,w22,w0,w1,w5],[w14,w2,w3,w23,w0,w1,w4,w5],[w14,w2,w3,w0,w42,w1,w4],[w14,w2,w3,w0,w42,w1,w4,w5],[w14,w2,w3,w0,w51,w1,w4,w5],[w14,w2,w3,w0,w118,w1,w4,w5],[w14,w2,w3,w0,w1,w18,w5],[w14,w2,w3,w0,w1,w4,w5],[w14,w2,w3,w0,w1,w4,w5,w34],[w14,w2,w3,w0,w1,w4,w5,w128],[w14,w2,w3,w0,w1,w4,w5,w12],[w14,w2,w3,w0,w1,w4,w34],[w145,w2,w3,w23,w0,w1,w4,w5],[w145,w2,w3,w0,w1,w4,w5],[0xf0f0a0a0f0f0a0a,w2,w3,w0,w1,w4,w5],[w13,w6,w2,w0,w1,w4,w5],[w13,w16,w2,w3,w0,w1,w4,w5],[w13,w36,w2,w3,w0,w1,w4,w5],[w13,w8,w2,w3,w0,w1,w4,w5],[w13,w113,w2,w3,w0,w1,w4,w5],[w13,w15,w2,w3,w0,w1,w4,w5],[w13,w7,w2,w3,w0,w1,w4,w5],[w13,w63,w2,w3,w0,w1,w4,w5],[w13,w31,w2,w3,w0,w1,w4,w5],[w13,w21,w2,w3,w0,w1,w4,w5],[w13,w24,w2,w3,w0,w1,w4],[w13,w2,w99,w3,w0,w1,w4,w5],[w13,w2,w67,w3,w0,w1,w4,w5],[w13,w2,w223,w3,w0,w1,w4,w5],[w13,w2,w9,w3,w0,w1,w4,w5],[w13,w2,w9,w0,w1,w4,w5],[w13,w2,w126,w3,w0,w1,w4,w5],[w13,w2,w3,w25,w0,w1,w4,w5],[w13,w2,w3,w22,w0,w1,w4,w5],[w13,w2,w3,w41,w0,w1,w4,w5],[w13,w2,w3,w41,w0,w1,w5],[w13,w2,w3,w23,w0,w1,w4],[w13,w2,w3,w0,w51,w1,w4,w5],[w13,w2,w3,w0,w105,w1,w4,w5],[w13,w2,w3,w0,w1,w18,w4],[w13,w2,w3,w0,w1,w4,w33,w5],[w13,w2,w3,w0,w1,w4,w129,w5],[w13,w2,w3,w0,w1,w4,w11,w5],[w13,w2,w3,w0,w1,w4,w5],[w13,w2,w3,w0,w1,w33,w5],[0xf0f0f0f0a0a0a0a,w2,w3,w0,w1,w4,w5],[w26,w2,w3,w0,w1,w4,w5],[w147,w2,w3,w22,w0,w1,w4,w5],[w147,w2,w3,w0,w1,w4,w5],[w149,w2,w3,w0,w1,w4,w5],[w148,w2,w3,w0,w1,w4,w5],[w197,w2,w3,w0,w1,w4,w5],[w198,w2,w3,w0,w1,w4,w5],[w6,w8,w2,w0,w4,w5],[w6,w7,w2,w0,w1,w4,w5],[w6,w21,w2,w0,w1,w4,w5],[w6,w24,w2,w0,w1,w4,w5],[w6,w2,w22,w0,w1,w4,w5],[w6,w2,w23,w0,w1,w4,w5],[w6,w2,w0,w1,w18,w4,w5],[w6,w2,w0,w1,w4,w11,w5],[w6,w2,w0,w1,w4,w5,w12],[w6,w2,w0,w1,w4,w5,w10],[0x33330000ffff0000,w2,w3,w0,w1,w4,w5],[0x3333ffff00000000,w2,w3,w0,w1,w4,w5],[w202,w2,w3,w0,w1,w4,w5],[w201,w2,w3,w0,w1,w4,w5],[w16,w7,w3,w0,w1,w4,w5],[w16,w21,w3,w0,w1,w4,w5],[w16,w24,w3,w0,w1,w4,w5],[w16,w2,w3,w22,w0,w1,w4,w5],[w16,w2,w3,w23,w0,w1,w4,w5],[w16,w2,w3,w0,w1,w18,w4,w5],[w16,w2,w3,w0,w1,w4,w11,w5],[w16,w2,w3,w0,w1,w4,w5,w12],[w16,w2,w3,w0,w1,w4,w5,w10],[w36,w2,w3,w22,w0,w1,w4,w5],[w36,w2,w3,w23,w0,w1,w4,w5],[w36,w2,w3,w0,w1,w18,w4,w5],[w36,w2,w3,w0,w1,w4,w11,w5],[w36,w2,w3,w0,w1,w4,w5,w12],[w36,w2,w3,w0,w1,w4,w5,w10],[w28,w24,w2,w3,w0,w1,w4,w5],[w28,w2,w3,w0,w1,w4,w5],[w27,w21,w2,w3,w0,w1,w4,w5],[w27,w2,w3,w0,w1,w4,w5],[w8,w7,w3,w0,w1,w4,w5],[w8,w21,w3,w0,w1,w4,w5],[w8,w24,w3,w0,w1,w4,w5],[w8,w2,w3,w22,w0,w1,w4,w5],[w8,w2,w3,w23,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1603) (nx := stop_x_7) (decHints stop_P 7517 [0xea1551b521b55112,0x2b0e311353eac332,0xdf25ea1551b1b53e,0x5f62dfe62df52592,0x2e30e50e32e2b0e3,0xf52b2b5d72df30ea,0x5e3bb615dfbb372d,0xac006dfacf72dfac,0xf2bf5df2d52df23e,0x462df28f5df2e81d,0x9f5df513f5df5df5,0x15feac372df0ea35,0x327254eac31e71e2,0xc6e33ebc1e3472df,0xb2ca2cdb0a0e33e0,0xf2e31a5ca5ca1a0d,0xfdb0c0c14fe3472d,0x82dfadbdc1df082d,0xdb282dfa5e3ad7f1,0xdf6242f42f81e2ba,0xe01e27c6df226f5,0x6df992e2b66df3d2,0x230e8db2e84e2bc6,0xf2ea73e27252232b,0xdfaa7f5dfaa92f92,0x6dffc50e10e7a1d6,0xe50b986df0b0b588,0x2535730e5ba2e5b7,0x15df3572df325e72,0x2df20e0c4eac6e39,0xf2f81df20b6df2e5,0x2b6df5562df2da6d,0xdf1e35ea6df523f5,0xe31e71e215fe3572,0x8227df81e2b27255,0xe0223b1e88f5df0e,0xf0e2022da6df3d20,0x26228b6df992091d,0x252232b234e88edb,0xf0ea327df2ea7227,0x50e1551b0e7a9f5d,0xb6df0b0b5ea6dffc,0xea70e5f1f0e51128,0x21e722535734e5b8,0xaf5dfaa03f03f2ea,0x2fa6df5d50e0554a,0x55f9f557f6df5500,0xe5d62df3e51e2b00,0x7288f22eab62dfa1,0xdf5221e2b30c3227,0x8427df81e2b55982,0x17df0b1e8bf5df0e,0x2df220b6df6b20bc,0xb4b4b200e23b22f5,0x38e8db3e2b22b220,0xc22722b2b20e2b22,0xf5df8234f34f822e,0xdf8b283f83f01e8c,0xb6df223b3b2201b6,0xe73233b223230229,0x72df252b72df28b3,0x2e8082df8232322c,0xe7220c2233e28b8b,0xc6eac7e3672df33,0x2023b23b2020e33e,0x72df2e3151b21b51,0x55e31e71e215fe36,0xdf0ea527df2ea272,0xb59d17df90e7adf5,0xdf5294b4b52b6df7,0xa70e510e51b55662,0x27252257738e5b4e,0xf8215f15f8223c1e,0xb2d2fd2f11e8ef5d,0xf120e1b3e23b6df9,0x231b22323122fb6d,0xdf257d72df29b223,0x8182df8232322e72,0xe20c2233e79b9b2e,0x2ccfccf8223c2773,0xdcfdcf01e8ff5df8,0x23b3b2204b6dfeb2,0xdf120e1b22ab6df2,0x221b22962df220c6,0x552eb221c6df221b,0x3ae8282df3230e2b,0x771e2982df520c22,0xcf72df7ebc772df5,0x2020e31ebc006dfb,0x51202191df2c17df,0xf51e31585f5d17df,0x1e71e215febc772d,0x33872df327255e0c,0x2df20e33ebc35eac,0xf2291df2427df206,0x527df5762df2227d,0xdf1e35327df504f5,0xe31e71e215fe3872,0x50e12e735e427255,0xe15e5b10e414e454,0x7892df0e7172e170,0x5bb43434bb41e12e,0x341e1351b435341b,0x343411043b53b405,0xdf454b92df51e411,0x10e412e2b1efca92,0xdf5b11c92df41e5b,0xb711fc0e42edb992,0x7e92df0e7ec1df72,0xf73e1fc12b892df7,0x235e6132df17f92d,0xe600e62624e02e,0x5a2df3e020e05e8,0x61e3dbb21e03e202,0xe0323b232323b2bb,0x1b51200323200361,0x6228a2df2ea151b2,0xea002202ecb7a2df,0x2df8009a2df68222,0xf0e2003d1ea1e86a,0xaaf255a2df22ba2d,0xca2df2003d051e02,0xb2232300e2961df0,0x2207c00224e60033,0x31e6332e70223b3b,0x1e23bcbc0e2bb423,0xe62b2df0e77b2df7,0x22323122772e8624,0xe24c11224e41131b,0x44334e41441b1b43,0x2df0e23bcbc0e2bb,0x425e421b2df0e29b,0xe2a3f5e62441e8,0xae6a66df992e23d0,0xe26242236230e862,0x4fc110e7e2f5e463,0x47de40b786df0b0b,0x425e722434730e5b,0xf440445d005d5d4e,0x41e60044bb448f6d,0x43bb43e03f403f9e,0x1e63bc3227728cf2,0x24e71f443b2df422,0xdf223b3b2208b002,0x3233b223230223a6,0xf0e871f28e71f1e7,0x22bc2233e2321e71,0x29b11223ea1f23e7,0x1226a6df120e1b3e,0x28ea1f3231b22323,0x3e730e83bb0e8bcf,0xfebeb2773e2bc223,0xb220eb00221ef70d,0xe1b224a6df223b3,0x21b22bb227a6df12,0xef70df8a6df221b2,0xf42bc223ae882f2a,0x2e735e4661e23b2d,0x40b686df0b0b40e1,0x11e0b117410e418e,0xe235e615e7172e17,0x5e6966df9924e02,0x4e020991e02200e6,0x3033b221e03e202,0x3b3b2200206e7c0e,0xe202e7c332e70e0,0xc2df71e03000c0c0,0xe200202c2df0e77,0x1b221130e70e20e0,0x3e21216e4c0e1313,0xe22e4c331e11b1b1,0xc2df2103110c0c01,0x2e4c112fb2df0e29,0xb3f06e3d2112e211,0x3d866df9922e0200,0xf2201e2024e0207e,0xf16efc0290e2db2d,0x586df0b0b7171193,0x22e1715efc31e10b,0x10c2df120b713e72,0x6df03e5d06e5d221,0x8e5d2e14e03039f,0x4e022772512df20e,0x206e8b113c2df101,0xc96df223b3b20e8b,0xb1e70c223231e022,0x71e2db2df2202de8,0x9b3e7220c22e8b37,0x20e1b2e29b9b216e,0xc223233e1f96df1,0x20c2df10e212de9b,0xb773e20c22e9b31e,0x223b3b20eeb206ee,0x6df120e1b22d96df,0xdf223231b223230a,0x3035e202deeb1a6,0x32e00e103c2df10,0xbb0e030e0735df0e,0xa76df8e0117df00,0xecb2251e4796df10,0x1e05e17e01e81e16,0x1220201b22110de1,0xb1e24c113e8aa442,0x4e82b6621120e1,0xdf720223b3b2207c,0x80d2df7fc2df2ec2,0xf0e0771d2df7275e,0x963df0e030e02ec3,0xe0093df8dce06d00,0xf0e09ec3f583df11,0xecb889d2df5ec3,0xa1df1e08d2df0e,0xdf5e07c7c99ad2df,0x232dfae01e5b0fc1,0xe7c0662d3df66330,0xb66330e67a3df665,0xc3df9d4ecb8b8b6b,0xf222e61c3df469da,0x60663b3b4ecbee2d,0x2ecbdb1e6fe2df77,0xe7c66dbcbcbbd2df,0x6332df660d1df660,0xecb8b8b6e6c84df6,0xe3df466c1f3df6c4,0xe2df66c3fc3f2e68,0x60663b3b4ecb2b64,0xdfde2df677f2df76,0x1d1df5ecb22e6ce2,0x4df61e0432dfcbcb,0xf600e30033006618,0xc0c008b8b2e6244d,0xcd264dfcd1e03000,0xe2df224e6954df10,0xf7760e03b3b2ecb6,0x6604ecbed2dfbe2d,0x7c8d2df01e6fd2df,0x532df002d1df0e0,0x8e7c066d84df6633,0x60e1b1e63118b8b6,0x4ecb5e2df224e611,0x76e7c2b2b0663b3b,0x4dcbcb3d1df1ecb,0x6330e6bb663e7c04,0xe7c8b8b2e64a4df6,0xf46bd7c4dfbd1e60,0x6001e7c222e6eb4d,0xe7c771e602e2df7c,0x2b3e2df0e2b662b2,0x4d1df667c667c60e,0xc5df2b2b632df66,0xc0c3ec2ba332e2b,0x2b3cc05df3c1e2b3,0xc002b64edbef4df5,0x2b03b2b2b202b2b7,0xb2b220edb1e2df77,0xd2dfdb2b2bed2df2,0xdfdbdb5d1dfdbdb9,0xe6000e60e0360732,0x535df335df5e0ec1,0x22b1e600135df500,0x772b03b66004ecb2,0x6d1df3ecb2e021e6,0xc2b1e0832dfcbcb,0x25df500e300331e0,0x41f4e08b8b0a330f,0xd55df1041f665df,0xb772b4ecb222edb0,0x2ecb0e2b04ecb2bc,0xe0932dfcbcb7d1df,0xf4e03b7e034e031,0xdf8e03b3e0f75dfc,0xe2df60e2df6e0dd2,0x62b62bbd2df0e63,0x7c7c67c662b62b3e,0x2df0e07c7c9962e0,0xb1101e9ec2df997e,0xb2b02b2b1c5df2b2,0x1e2b31130b6edb12,0xdf224edb112b0e1b,0xb202b2b7c002bcd2,0xd2df0edb6603b2b2,0xbad2dfdb6770edbf,0x2dfae2dfdb09fdbd,0x3e0a32df4d0edbfc,0x8b8b2e6235df0e6,0xf4004c5df3c5df4e,0x3e62e020e6002c5d,0xb03b66004ecb222b,0xcbcb9d1df2ecb772,0xbc4e834f3e6b32df,0xe5bce5df5b1e63bc,0x2e800688e67e5df0,0xe033e6862e865e5b,0x5df5b4e088000e60,0x228e62f5df0e5b3f,0x680883e03e5b5e08,0x31e0331e0bc6033e,0xc008b8b0bb41e03,0xc316df5c1e03000c,0xdf22ae6a06df105,0x68a0df7761e00e8a,0x9961e0c3f3e7c67c,0x32df001af0e07c7c,0xe0035df0e030e0c,0xc2e02c0030e0bc,0x1e0636df5c4e032e,0xcbdb6db1e6a26df1,0xf6696db099f0e03e,0xf8a0df8a0df68a0d,0x8a0df9961e0c3fc3,0xf0bd1df6e01f2df0,0xe06e90d2df992f2d,0x36df6603e6d32df1,0x10e5b4eba0df066c,0x27e61160e1b1e631,0x67d2df5b62bf2df,0xb665e5b681e605b0,0x83f83f02e7c3305,0xf556dff0f4e08b8b,0x2dfbe7cc46df10f0,0x777c1e02200e7c1f,0xcd1df0020076d2df,0xb0038e0e32df0990,0xe61e0076dfed4e03,0xcb222b05a2df0e02,0xb3e08223e6772b2e,0x4d2df6e03b001e5,0xe5baa4451e01e71e,0xf7fc110e5bd07df2,0x2b1771b1b0e7166d,0x7762a1df7e2df677,0x77007c0e5b2f2df8,0x23e70b3e73b27200,0xe02c5df0e0f32df7,0xf00e05f0e0135df0,0xb896df00fd002f5d,0x772b6222b1e68e01,0xe5b03a1df0e03ecb,0xdd1df6e01e77e05,0x5baa443e0042df6e,0x77896df77e01b4e,0x6772b4a1df06772b,0xe01e708e5b008776,0x22042df7ae03b995,0xe22e6635df620e3,0x4ecb33b223303220,0x26596df0e7ad6df7,0xe203ecb4e86e60e,0xb02e7c3304e73b,0xe300998e6df91e,0x292ae7c1100e1b4e,0x3b7e0be90ed1df00,0x61e01b1b4e01b5e0,0x1df0e03ecb772b1e,0x7e05b7766772b07b,0xdf770089f6e01e5b,0x3b7e01d2df776f2,0x30e0235df0e030e,0x1b1bce03b00bb0e,0xb222b1e6796df11e,0x66772b3b3b0e03ec,0xb3b6e01e5b7e0822,0x3c5df03bae01e73,0xed2e03e5b0335df,0xa1df0177896df74e,0xe5b006772b6772b5,0xe0142df7be05e708,0x1b5e9776e6003b73,0x3e7c077996df771b,0xe7c0e70e6b96df66,0xb1e605e91e760e75,0x4e8435df9b9b2773,0x10a96df121b1b5e9,0xdf293b220201b221,0x1e899826222b7ae2,0xf2df3e92e70e21e9,0xf0e0773b1e201e96,0xf0e0535df0e04c5d,0xe02d003f5df00e49,0x6df896df00076df8,0xe03ecb222b1e679,0x82266772b06a1df,0x70fd1df6e01e5b7e,0xbaa445142dfae01e,0xb1b773e12e73b2e5,0x71e1771551771e11,0x5e7ef2df1e1774e1,0xc25df0e030e00e1,0xe03b0e0bb0e030e,0x796df11e01bce01b,0xdf0e03ecb772b1e6,0x17e01e5b177107a1,0xdf7100e1df5e0177,0xe31ce0ef2df77ff2,0x71b21b7125e3b09f,0x5e31e73e3b1cfe31,0x30e12ef2f0e11e3b,0xd9e18d11863df0e1,0x1b73df01e1293df6,0x3df7ef2f19ef2f0e,0x703df0e10e4c8880,0x3f0e11c1c88903df,0x1d11df2e11e82e1e,0x4d3df443311b8fae,0xe46a3df445e4c144,0x2e1c9b9b4bb44330,0xbb3df647dcc3df7d,0x222e4cd13df224e4,0x41441b1b441e13df,0x4a03df0e4aa44a1e,0xe9f44c9f440e4c0e,0x1c9b9b6e4294df44,0x3df640d3f3df0d2e,0x3df44f2ff2f4e42e,0x42923df23e4c5431,0xb1b0e4c13dfb13df,0xc57f5e1c22e41441,0x4384df41e1fcf1c1,0x44df410e31133114,0x110c0c119b9b2e41,0x160f464df60f103,0x5513df226e4354df,0x1b1b441a13df2245,0x3df11e4d03df0e1,0x4c703df12e410e4e,0x331d61df111bf0e1,0xb48e4c144a84df44,0x40040e3b403009b9,0x4552e4c413df226e,0xe424e4c1441b1b4,0x1ab1c1c121df0e1c,0x4330e4bb443e4c14,0xe4c9b9b2e43a4df4,0x6430f9c4df30f440,0x111e4c224e48b4df,0x5e44c224113df4c4,0xc44213df0e455445,0x61df442bf444c444,0xcaa332e5bc5df55e,0x15dfec5530c0c33,0x1546ea2f4df2b5ec,0xe5155013df2254c1,0xd03df55220ea11b0,0xa321dfaa803dfa55,0x4110e40e1341a7fa,0x25df325df3e13c1e,0x2255e4225df2b116,0x1b44110e42252e1c,0x1df0e10e42e121e4,0x10c51e1071df1142,0x25df510e311331e,0xf01f2e19b9baa335,0xea755df0101f865d,0xc52e1c2250e1c226,0x67f3e1c10e1c52e4,0xb5df5500118f1c1c,0x300396ea055155f,0x3df226ea0050e3b5,0xb0e51550e4c115c0,0x1ea22ae03df0ea11,0xaec2df613df903df,0x1e1dbf5ab0ead9fa,0xf4e11b7e134e13,0x3df8e11b3e1e95df,0x213df4f03df6e1b0,0x53e14545a03df0e4,0xb42e14c4c44c4454,0xb713df0e14c4c0b0,0x43e11e0bfc2df0b0,0xe19b9b2e4525df0e,0xdf611ec5dfdc5df2,0x2253e42e124e4cc5,0x1b44110e42252e4c,0x4371df11721df2e1,0x8443bcbc4e815f3e,0xe486e5df0e8ee5df,0x1e845e5b2e811489,0x8110e40e133e4844,0x5df0e80f5df82e18,0x11e81e18229e48fe,0x133e481183e1221e,0x1e1331e1331e1bc4,0x110c0c119b9b1bb4,0xdf012c516df2c103,0x40e6a0df22ce4406,0x4c44c41e16a0df22,0xc1e14c0b0b4f2f3e,0xe177f11821df0e14,0x1bc0e1125df0e130,0x32e10c2e15c1130e,0xdf01e1836df2c1e1,0x2e4ca4a1e40e1026,0xdf4164f0e144a4a,0xf2f6a0df6a0df46a,0x2e16a0df0b0b4f2f,0xb0b123df1e1023df,0xe14bf1e10b0d2df0,0xb36df4403e4138fa,0x3000e84eaa0df144,0x3df29e40040e3b40,0xe8114603df842a2,0x2f15e4c8445e82e4,0xfb0f2e19b9b1d2fd,0x11446df01b0f756d,0x2210e4c023dfbe4c,0xb0b24e1503df224c,0x2b66298f115bf110,0x3d000e8ef6df3e8,0x5166df20223b3b22,0xf822484f713df422,0x111e2114c0e8123d,0x48f70e295e21b722,0x4e10e23b3e82b661,0x542250e122776df2,0x15e8111e817f1422,0xdf126e15e21b127e,0xdf0e1cc5df1e1871,0xe5df10ef4f0e1225,0xe1ed113b776df11f,0x13e1c22542251e48,0x11e27e15e8135f0e,0x1b21df7e1871df5e,0x86dffd4e11b113de,0x1892df0e12e41e1c,0x8223e42252e1c225,0x2df6e11b111e83e1,0x330e41e11e21e1ef,0x2210e22e4725df44,0xdf22e1c31b223313,0xe2442676df0e2cd6,0x112e22e1c3e86e40,0xe1915e4c0e21b0e4,0xe3110b0b7e6df0b1,0xe4c110010e3b2e10,0x1be0b158f1120b2a,0x3b3b4e13b5e11b7e,0xe13e1c2251e41e1,0xe18224422518b1df,0x2211712df6e11e87,0xb7e11d2df22523df,0xe81325df1dc5df11,0xd11022776df27e13,0x81143f142254225f,0xe1971df12ce101fe,0x20300226e411b122,0x2122876df223b3b2,0x2442386df2233132,0xe418e0b4e27e4c0e,0xe8425df8b8b211b0,0x6df223b3b1e0b004,0x1b221211b2202297,0x770b42252613df72,0xb6e20b0b1e80b0b8,0x72211e0b523df6e0,0xe1525df0e131e11b,0x3b9e11b11bb0e130,0xe40e1a76df01e13b,0xe1442252e4c2251,0x15ef2f3e11e81b1b,0xb9e11b1b2e11e21e,0xdf0e1ec5df0e11b1,0xf5df10e59f0e1625,0x6df776df7e1cc110,0x2251e4c86df0e1a7,0x144f0e1442252e1c,0x11e25e11e83e11e8,0x1971dfae1d21df2e,0xb023b23b20209fe3,0x33e1b1e21cfe35e1,0x33df962df21e1b5e,0xb2d15df133df3235,0xf321b1b2bb83238b,0x6e3b3933df1ef80d,0xb33df6e1b3ba33df,0xdfc23df88f23df1b,0xf233dfd23df88033,0x3be23dff80dff80d,0x433df1b1e3b333df,0x33df633df1e81e1b,0x1e8b23df8f80df87,0xf80df5b833df1e5b,0x3df72e3b2a33df22,0xb2e1b1e3b2e1b7b3,0xb6622e1bc33df1b3,0x3b221e02e21b3e82,0x2202b2b0223e03b,0x220e04d2df3e021e,0xdf0e130e1006e200,0xb0e1bb0e130e16d4,0xf01e11b9e13b0e11,0xe1c2251e40e0a76d,0x11e8175f1e102202,0x543df205e102203e,0x1e21df1e14d2df22,0xe03b0e0de3110be,0x1cfe310e01bbe00c,0x99a43df01e1df1e0,0xe3242dfbe09503df,0x3b8e10c0e11b0e1d,0xbb43df1ffe300e1,0x21df0e10b6d2df0b,0x5b09feac10cfce1f,0x5b110fb3b5b3bfb0,0x3df18feac5ee2f1b,0x2df5bfbfbe43dfd4,0xb15eac10e5b15b7d,0x3f3b80009feac0ef,0xc1fb1b81bfb181ea,0xf43df00e8001cfea,0xe0603df8fb8053df,0xdf16fe380801eac1,0xdf2e3453df2e3353,0x953df653df1e3553,0xf753df8d2df2e1df,0xdf703df031dfa53d,0x342dfbafb53df853,0xe0c4e3a62df0cfe3,0xd363df0e53df0e33,0xdf0c53df6d791df6,0x8d53f8d563df1f53,0xe3a62df1e31d53df,0xdf063df9e3353df7,0x3df9d2df3e1df463,0x3df131df663df16,0x8f763df263df5e38,0xe0300cfe3442dfd,0x2e0253df0e0783df,0x10e08d0e03e31e0c,0xe30e01e3453df9e3,0xa63df0e0b63df005,0x9c63df7e9903df99,0x83df0e1310cfe300,0x1e0c2e1153df0e18,0xfce300e16d0e10e3,0xb073df4e15e3553d,0x173df10bad2df0b0,0xfe42f0e1273dfae1,0xf030e01e42f2e002,0xecb88063df006a2d,0x73df1e0653df0e00,0xe08dbe06d00cb990,0x3df2e0873df2e010,0xe0973df7e089977,0xe15e92f102fe92f,0x5b163df11992df13,0xdf753df0e10efc5b,0x18d112e1c0b0ba63,0x773df4e100e16d8e,0xce1d73df5b5b0b0b,0x1e09e03f0e1e73df,0x62dfcb263dfae03f,0xe0853df0e00ecbb,0x3df8e13e09b1df03,0x83df0011812df1e8,0x3fe1983df110e0a,0xf1e1b83df10110e0,0xae34f1e6d02c9e34,0xe83f0e8b88463df,0xf2e6db63df0953df,0xb5b5b0b32e6df63d,0xe6d0873df88008b8,0x1e6dde83f1e5b002,0xd6d6d812e6da83df,0xfe15f5c9e15f188,0xed2f0e9b88663df0,0x173df19889a53df0,0x9b32e8d573df2e8d,0x2e8d1d73df12e811,0xe8d983df1ded2f11,0xeccf0e8d6d2e8d02,0x3dfceccf1e6d02c9,0x3df0edcf0eeb8876,0xf16d6d88c63df0b5,0xe8d673df2e8d273d,0xd88973df8800eb32,0x3df2e8de73df16d6,0xdedcfb23df2e8d18,0xe02e100b83df100,0xf0e05a6df0e0debb,0xeac30e01bbe04f5d,0xe5b104e1df1e01cf,0xa6df0e1debb1ae00,0xe11b8e15e5df0e19,0xe10e801cfeac1e00,0xe0debb10ae178f1,0xc10e01bbe030e03b,0x5b05e1df1e01cfea,0xe1debb542dfae01e,0xe13b8e130e11b0,0x31df1e11e81ffeac,0x3715df33176fae13,0x1ebb00fe3815df2e,0x3df0edb1a3dfa9e3,0xa3df0ea2a3dfdbf9,0x3dfdb01fe31ebba0,0xf4a3dfadb6e1df3a,0x3adb5a3dfa5e3a6b,0x8e30e7dce3085df3,0x93df69a3df1a3df6,0x8a3df65e36c93dfb,0xfe31ebbae93df0ea,0x2df67dba3df7d601,0x65e3a68faa3dfabd,0x33ae71df6ca3df7d,0xe30e9d01fe30a5df,0x3df40b3df2a3df44,0xa3df42e34a93df99,0xebb1e3d93df0edb8,0x19f1b3dfdb01fe31,0x3df49d2b3df9d4db,0x49d3b3df9d45e3a0,0xaa6df6633e6642df,0xcb2d5df226066366,0xa3df3e60e5df996e,0x3e6db2ecbdb31e61,0xd9d3ecb6b6b60e3d,0x69b3df0e68b3df49,0x44344ba6df4433e4,0xb0b2efc3d5df7741,0x2a3df6e40bcd5df0,0xefc5e4aa44a31e4,0x4467d7d1e1c7b7b4,0x3e4db3df0e4cb3df,0x5d0044d5df4ca6df,0x60044344107df42e,0x8a3df0ea44a4e41e,0xbb45e5d0e46631ea,0x3df4912df8c3df43,0x64663e1c3c3df64c,0x7df23e8b445c3df4,0xbad5df6d5df8b202,0xdd5df08b3b3b23e8,0xf7d8b3233b20e8b3,0xdf1e8b0b770bfd5d,0x7dba3df7d1e8b3a3,0xb37d7dfa3df7da7d,0xbd80df8b1b3df8b8,0xdf8b8b2ed80df1e8,0xb0e8b3667d7d68b3,0x49d9d47d4c3df7d6,0x5df9b2127df23e9b,0xd19222e9bbd5df8d,0xe9b31e5df19b1e9,0xb3e5df9d9b3231b2,0xa3df0e9b4a3df1e9,0x9d9d2b3df9d9b9ba,0xb9b39d9d6b3df9da,0xb9b2ebcf1e9bbcf9,0x9b3449d9d4cb3df9,0x7d9d9d69d3c3df0e,0xb9d5df222eeb9d7b,0xed5df0eb3b3b23ee,0xeb32e5df1eb1e9d1,0xe5df7deb3231b20e,0x7d1eeb5a3df1eeb4,0x3df9ddb7d7dca3df,0x7d7b3df7da9d9d3b,0xdf4eeb82febeb37d,0xb3df9ddb3df7d9b3,0x60eeb3c23df9d9df,0x42f4e61e7d5c3df4,0xb66366ac4df6642f,0xb4ecb2b2b0663233,0x69f66df9660663b3,0x6632e65c5df6c5df,0x6b65e3d21e67a2df,0xfd3df46c6c3ecb6b,0xf92f2e460e3df0e6,0x1b44344bc4df4492,0xdf0b3efc55144343,0x9b5df8b5df40bd86,0x4432e41441b1b0e4,0x7b45efc71e4a92df,0x3df4460d0d1e1c7b,0x3f3e44e3df0e43e,0x5e5d54cc4df4403f,0x3b40044344207df4,0x41441b1b4410040e,0xe3df49e5dd62df2e,0x3df6be3df4a12dff,0xce3df464663e1cae,0x8b34f34f0e8b2244,0x23e8bec8bdc4df8b,0xd8bab5df08b3b3b,0x7617df78b8b0c5df,0x8b22e8b8c5df0b8b,0xb3660d0d6fd3dfbe,0xc40dbe3df0d6b0e8,0x15f15f0e9b2246c6,0xe9b3c9bec4df9b9b,0xcb5df99b2b17df23,0xc9b9c5df19b1e6c1,0xfbe9b22e9bbc5df6,0xe9b3446c6c43e3d,0x6c0d6c6c66cae3df,0xebccfccf0eeb226c,0x23eeb3cebfc4dfeb,0xe6c1db5df0eb3b3b,0xc20eeb3ac5df1eb1,0x2eebfc5df6ceb1e6,0x6c6ced3df6c4eeb2,0xe3df0d0e3df5eeb3,0x23df6c6c6e3df6c4,0xe0dce3df460eeb3d,0x352d6df1a04df661,0x4df2b1e10e433aa3,0x4df0bf95df0b30,0x1b1104df3095df2b,0xe1ad7b7b16c1e11b,0xf1c04df5e1a04df0,0x993dfaf3df119f3d,0xe1104df3e17b1155,0xf1e7b6c6c1204df0,0xad1e7badad1b404d,0x7b7b1e17b7b0e1ad,0x114dfb04df07d3df,0xdf504df3b0af3b3b,0x4df6c117b5df0604,0x7b31704df10e6cf0,0xdfa93df0e7bbf3df,0xfe62df7bdf3dfcf3,0xe7bef3df7b7bf62d,0xa4f7bff3df8f3df0,0x7bad7bad16c6c17b,0x153df0e7b804df7b,0x7b16c6c17bad7bad,0xdfd04df904df7b11,0x4df6c11cd2df8e1,0x17b17b1b03df16cf,0x42df16c014df6c3e,0xa335bc6df0a24df7,0xb0124df2e00e633a,0x5df9024df50e03b3,0xd0075df5f14df9c7,0x24df0e011f6b6b00,0xf914df0d24df7e0a,0x6b0055b93dfa14d,0x224df0e0124df3e,0xf3b324df1e6b0d0d,0x11f11f1e6b11f11,0xf0d1e6b1e06b6b0e,0x30524df00e0d034d,0xf24dfc24df1414df,0xdf724df1b07f1b1b,0xb14df6beb5df1624,0xdfc14dfc93df0e6b,0xb172df072df6bd14,0x14df0e6be14df6b6,0x5f6b424df00d6b08,0xf6b6b11f6b11f6b2,0x6b0253df0e6b824d,0x6b6b11f6b11f00d,0xf00d034df0d006b0,0xfe24df924df0dd2d,0xb06b1e0c03df631d,0xf71df0134df0d006,0x15df5e3a15df330d,0x734df0e0c08fe3b,0xdf0534dff5fc34df,0x34df33fe34df1834,0xc0c9e3353df9e316,0x9e1dfd34df934df0,0xff34dfa34dfed2df,0x4df5e0cd03df731d,0x42df081df044dfb3,0x2e05e31e0ce30338,0x53df9e31be0814df,0xf0e0444df1e09e34,0xdf7e9e03df99344d,0xe101fe3133009544,0x3dfce308e18f3dfa,0xb0b944df119e355,0xae1a44df10bfd2df,0xdf6635e60e1b44df,0x45df2260e03665b6,0x30e02b5df994ecb1,0x4df4ecb934df30e6,0x653df02e63cbcb94,0x3d1cdcd3e06b6b0,0xe40154df0e0054df,0x40e13446b6df4435,0xdf0b0b455245df77,0x4df30e433e10bea5,0xf17e4344df11e4a3,0xf60f1e17b7b1753d,0xe1454df1fc11060,0x1554df]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w8,w2,w3,w0,w1,w18,w4,w5],[w8,w2,w3,w0,w1,w4,w11,w5],[w8,w2,w3,w0,w1,w4,w5,w12],[w8,w2,w3,w0,w1,w4,w5,w10],[w113,w2,w3,w23,w0,w1,w4,w5],[w113,w2,w3,w0,w1,w4,w5,w12],[w72,w24,w2,w3,w0,w1,w4,w5],[w72,w2,w3,w0,w1,w4,w5],[w112,w2,w3,w22,w0,w1,w4,w5],[w112,w2,w3,w0,w1,w4,w11,w5],[w73,w21,w2,w3,w0,w1,w4,w5],[w73,w2,w3,w0,w1,w4,w5],[w69,w7,w2,w3,w0,w1,w4,w5],[w69,w2,w3,w0,w1,w4,w5],[w68,w7,w2,w3,w0,w1,w4,w5],[w68,w2,w3,w0,w1,w4,w5],[w17,w2,w3,w0,w4,w5],[w15,w7,w3,w0,w1,w4,w5],[w15,w21,w3,w0,w1,w4,w5],[w15,w24,w3,w0,w1,w4,w5],[w15,w2,w3,w22,w0,w1,w4,w5],[w15,w2,w3,w23,w0,w1,w4,w5],[w15,w2,w3,w0,w1,w18,w4,w5],[w15,w2,w3,w0,w1,w4,w11,w5],[w15,w2,w3,w0,w1,w4,w5,w12],[w15,w2,w3,w0,w1,w4,w5,w10],[w40,w2,w0,w1,w4,w5],[w80,w7,w2,w3,w0,w1,w4,w5],[w80,w2,w3,w0,w1,w4,w5],[w79,w7,w2,w3,w0,w1,w4,w5],[w79,w2,w3,w0,w1,w4,w5],[w7,w31,w3,w0,w1,w4,w5],[w7,w21,w2,w3,w0,w1,w4,w5],[w7,w24,w2,w3,w0,w1,w4,w5],[w7,w2,w9,w0,w1,w4,w5],[w7,w2,w3,w22,w0,w1,w4,w5],[w7,w2,w3,w23,w0,w1,w4,w5],[w7,w2,w3,w0,w1,w18,w4,w5],[w7,w2,w3,w0,w1,w4,w122,w5],[w7,w2,w3,w0,w1,w4,w11,w5],[w7,w2,w3,w0,w1,w4,w5],[w7,w2,w3,w0,w1,w4,w5,w121],[w7,w2,w3,w0,w1,w4,w5,w12],[w7,w2,w3,w0,w1,w4,w5,w10],[w7,w3,w0,w51,w1,w4,w5],[w63,w2,w3,w0,w1,w4,w5],[w114,w2,w3,w0,w1,w4,w5],[w64,w2,w3,w0,w1,w4,w5],[w115,w2,w3,w0,w1,w4,w5],[w46,w2,w3,w0,w1,w4,w5],[w31,w21,w3,w0,w1,w4,w5],[w31,w24,w3,w0,w1,w4,w5],[w31,w2,w3,w22,w0,w1,w4,w5],[w31,w2,w3,w23,w0,w1,w4,w5],[w31,w2,w3,w0,w1,w18,w4,w5],[w31,w2,w3,w0,w1,w4,w11,w5],[w31,w2,w3,w0,w1,w4,w5,w12],[w31,w2,w3,w0,w1,w4,w5,w10],[w78,w2,w3,w0,w1,w4,w5],[w21,w24,w2,w3,w0,w1,w4,w5],[w21,w2,w9,w0,w1,w4,w5],[w21,w2,w3,w23,w0,w1,w4,w5],[w21,w2,w3,w0,w82,w1,w4,w5],[w21,w2,w3,w0,w1,w4,w5],[w21,w2,w3,w0,w1,w4,w5,w206],[w21,w2,w3,w0,w1,w4,w5,w12],[w21,w2,w3,w0,w1,w11,w5],[w21,w2,w3,w0,w1,w5,w10],[w106,w2,w3,w0,w1,w4,w5],[w150,w2,w3,w0,w1,w4,w5],[w150,w2,w3,w0,w1,w5],[w52,w2,w3,w0,w1,w4,w5],[w86,w2,w3,w0,w1,w4,w5],[w24,w2,w9,w0,w1,w4,w5],[w24,w2,w3,w22,w0,w1,w4,w5],[w24,w2,w3,w0,w81,w1,w4,w5],[w24,w2,w3,w0,w1,w4,w204,w5],[w24,w2,w3,w0,w1,w4,w11,w5],[w24,w2,w3,w0,w1,w4,w5],[w24,w2,w3,w0,w1,w4,w12],[w24,w2,w3,w0,w1,w4,w10],[w107,w2,w3,w0,w1,w4,w5],[w55,w2,w3,w0,w1,w4,w5],[w85,w2,w3,w0,w1,w4,w5],[w90,w2,w3,w0,w1,w4,w5],[w2,w151,w3,w0,w1,w4],[w2,w151,w3,w0,w1,w4,w5],[w2,w133,w3,w0,w1,w4,w5],[w2,w132,w3,w0,w1,w4,w5],[w2,w61,w3,w0,w1,w4,w5],[w2,w61,w3,w0,w1,w5],[w2,w60,w3,w0,w1,w4],[w2,w60,w3,w0,w1,w4,w5],[w2,w37,w3,w0,w1,w4,w5],[w2,w139,w3,w0,w1,w4,w5],[w2,w138,w3,w0,w1,w4,w5],[w2,w67,w3,w22,w0,w1,w4,w5],[w2,w67,w3,w23,w0,w1,w4,w5],[w2,w67,w3,w0,w1,w18,w4,w5],[w2,w67,w3,w0,w1,w4,w11,w5],[w2,w67,w3,w0,w1,w4,w5,w12],[w2,w67,w3,w0,w1,w4,w5,w10],[w2,w43,w0,w1,w4,w5],[w2,w9,w3,w22,w0,w1,w4,w5],[w2,w9,w3,w23,w0,w1,w4,w5],[w2,w9,w3,w0,w1,w18,w4,w5],[w2,w9,w3,w0,w1,w4,w11,w5],[w2,w9,w3,w0,w1,w4,w5,w12],[w2,w9,w3,w0,w1,w4,w5,w10],[w2,w9,w25,w0,w4,w5],[w2,w9,w22,w0,w1,w4,w5],[w2,w9,w23,w0,w1,w4,w5],[w2,w9,w0,w1,w18,w4,w5],[w2,w9,w0,w1,w4,w11,w5],[w2,w9,w0,w1,w4,w5,w12],[w2,w9,w0,w1,w4,w5,w10],[w2,w126,w3,w23,w0,w1,w4,w5],[w2,w126,w3,w0,w1,w4,w5,w12],[w2,w159,w3,w22,w0,w1,w4,w5],[w2,w159,w3,w0,w1,w4,w11,w5],[w2,w3,w25,w22,w0,w1,w4,w5],[w2,w3,w25,w23,w0,w1,w4,w5],[w2,w3,w25,w0,w1,w18,w4,w5],[w2,w3,w25,w0,w1,w4,w11,w5],[w2,w3,w25,w0,w1,w4,w5,w12],[w2,w3,w25,w0,w1,w4,w5,w10],[w2,w3,w160,w0,w1,w4,w5],[w2,w3,w22,w23,w0,w1,w4,w5],[w2,w3,w22,w0,0xfafaaaaafafaaaaa,w1,w4,w5],[w2,w3,w22,w0,w51,w1,w4,w5],[w2,w3,w22,w0,w118,w1,w4,w5],[w2,w3,w22,w0,w1,w4,w5],[w2,w3,w22,w0,w1,w4,w5,w128],[w2,w3,w22,w0,w1,w4,w5,0xfffffffff0f00000],[w2,w3,w22,w0,w1,w4,w5,w12],[w2,w3,w22,w0,w1,w11,w5],[w2,w3,w22,w0,w1,w5,w10],[w2,w3,w83,w0,w1,w4,w5],[w2,w3,w41,w0,w1,w4,w5],[w2,w3,w41,w0,w1,w5],[w2,w3,0xf0f000f0f0f000f0,w0,w1,w4,w5],[w2,w3,w120,w0,w1,w4,w5],[w2,w3,w96,w0,w1,w4,w5],[w2,w3,w230,w0,w1,w4,w5],[w2,w3,w23,w0,0xfafafafaaaaaaaaa,w1,w4,w5],[w2,w3,w23,w0,w51,w1,w4,w5],[w2,w3,w23,w0,w105,w1,w4,w5],[w2,w3,w23,w0,w1,w4,w129,w5],[w2,w3,w23,w0,w1,w4,0xfffff0f0ffff0000,w5],[w2,w3,w23,w0,w1,w4,w11,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1603) (nx := stop_x_7) (decHints stop_P 7667 [0x4345df47b6df4e4,0x14e0344307df441e,0xe431e01e4b34df1e,0x30853df041e10e00,0xb12df064df005d44,0xc1e1b54df0c54df0,0x1d54df1011e03030,0x8b545df222e8b001,0x3fa5df08b3b3b21e,0xf60f8b3233b20e8b,0xbd34df0b770b1b5d,0x60f0e8b444df03e8,0x8b8b360f60f844df,0xe8b953df1e8b0b0b,0xf60f0054df980df2,0xdf980df2e8b30060,0x60fc54df60f6b980,0xdf222e9b0e1cdcd1,0xb1ecd19220e9b745,0x31b20e9b33b5df19,0xf34df5b5dfcd9b32,0x9ba44df19b992e9b,0x9b3cdcde44dfcd0e,0xdfd2f2e9ba53df3e,0xf2e9b311cdcd1454,0xdcd0cdb54dfd2fd2,0x222eeb00cd7b60fc,0xeb3b3b21eeb845df,0xdf1eb1ecd10b5df0,0xeb3231b20eeb34b5,0x3eeb044df6b5dfcd,0xb44df10eeb544df0,0x3cdcdf44dfcd0eeb,0xacf2eebb53df3eeb,0xfcd554df60f154df,0x303e23dfcdcd754d,0xe4000e10d54df100,0x4144344db6df4435,0xb44552efca35df77,0xc2e40b8efc1441b1,0x3b3b03007b7b1c1,0x9bfdfd0e4a64df44,0x1b1b6e9c35df224e,0x231b99399ca5df99,0xe9b24e9bda5df993,0xdf5e9b399964df90,0xb2b2b9e944994a64,0xb1b7e0b2b0b6edb3,0xfdbe64df3edb1e11,0xe10e2b3e1db9f3d,0xf0b2b2e165510edb,0xe030e012e0bd64d,0xdf0e0bb0e030e01b,0x1bce0935df0e0eb6,0xdf0e6c64df6331e0,0xa1df7e062b62bd93,0x1d1d61d612b6109,0xf91029f5e019916e,0x61ce0f03df19f64d,0x66366cb6df6635e,0x3b3b4ecb825df226,0xb2e698e3d2b2b066,0xb1b0e63116b6bcbc,0x8beded0e6374df11,0xb3b4e0ba25df224e,0xb30b0b485df0b0b3,0x85df0b0b3233b0b0,0x274df0b4e8b0b0bf,0xe8b0e0b2e8b30b0b,0x9e0b660e0b374df1,0x3b3b5e9596ea1b55,0x14dfaa74df3ea3e0,0xe0400ea00e55e0a9,0x2e950974df00ea0,0xe130e13b0e130e1,0x4df0e13c6df0e1bb,0x40e0331e11b9e18d,0x545e93df0e4874df,0x4154f1e105403e14,0xb0b02e1dcdc4dc,0xdf00bb74df0b05e1,0x10be1831df1e10e2,0x32bec6edb3b2b2b1,0x5df3c2b0e530c0c3,0x4edb3e4df52b3cd0,0xcf0e2b0057c002b6,0xdf0edb584df992b1,0xedb534df0edb784,0x5dbbe1dfdbc53df,0x30e0235df0e030e,0xce030e03b0e0bb0e,0xdf6d35df11e01b1b,0x2b62bf93df0e6684,0x62b62b0aa1df7e06,0x7c9966e07c7c67c6,0x884df0ce1df4e07c,0x2df1e06e9013df99,0xc3353c6ea1b5594,0xb5ec115dfec5530c,0x1544ea2b2b9d4df2,0x155584df0b0b54c1,0xeaf84dfaa5d3f0e5,0xfad53df0ea634df0,0x25df0e130e12ba7b,0x11b0e1bb0e130e15,0xdf01e13b3b9e130e,0xf0e4e84df40e1ad4,0x445453e145450a3d,0x14c4c44c4155f0e1,0x94df5e14c0b0b42e,0xf0e10b1e2df0b0b0,0xfe31181dfae1a31d,0x3694df2e3594df0d,0xdf7ebb5e3794df2e,0x2dfde1dfb94df894,0x31dfc94df994df2e,0xd94dfa94df113dfb,0xebb3e3a42df281df,0x7eac594df8eac336,0xe2be94df57eac2e3,0xe5f94df2b684df0,0x2b02feac1e3e84df,0x4df52bee1df0a4df,0xa4df55e35c31df1a,0x4df00feac3e352b2,0xb2e36ebb330eac69,0x4df56a4dfe94df5b,0xa4df55e35b14dfa1,0xfeac1e3874df0e55,0xf630f8a4df30f602,0x5d31df7a4df53e2d,0x1df69a4df30f55e3,0x94df00feac3e3538,0xbb2e32ebb334eac7,0xf3df4da4dff94df4,0x5a4df42e34bf3dfa,0xfeac4e3c64df0e2b,0xd42b96fea4df2b02,0xe3213df4bdfa4dfb,0x42df4bd0b4dfbd45,0x6003bb2432303e6b,0x894df3d6001e3d22,0xe94df63e3d991e60,0x31e61e2b662b31e6,0x6b6b63d663d3bb64,0xb4df4bdbd0e60e3d,0x4313e466b4df0e65,0x11efc774113bb443,0xfc0b0b4994dffc41,0x544531e4f94df7e4,0xfc44fc3bb4433e45,0x30f30f40efc7b7b4,0xab4df0e49b4df446,0xf5d4001e5d45d3e4,0x3bb44343005da94d,0xf0e54454e41e60e0,0x45d40e2b31e55a4d,0xc12df5c4df42e5d4,0x5d440c4df61c4df4,0xb442c4df4640e60e,0x3f1e8b22d80df1e8,0x220b94df8b8b83f8,0x33b24320ed80df40,0xa4df2e8b770b8b8b,0x30f8a4df30f1e8b0,0xf30fca4df30f530f,0x8b8bea4df8b8b330,0xdf2e8bd80dfd80df,0xe8b36630f30f65b4,0x430f1c4df30f30f0,0x9b22bcf1e9b4bdbd,0x94df9b9bd2fd2f1e,0x20ebcf417719229c,0xb1a4df3e9b31b243,0xdfbd9b9b7a4df0e9,0xd3b4dfbd5bdbdfa4,0x9bbcfbcf0e9b3bdb,0xb344bdbd49b4df2e,0xfbdbd6bd0c4df0e9,0xb2282f1eebbdbd30,0x4dfebebdcfdcf1ee,0xe82f417710220d9,0x2a4df3eeb31b2432,0xf30f9a4df30f1eeb,0x5bdbd0b4dfbd2b30,0xeeb3bdbd4b4dfbd,0xb2e82febeb82f82f,0xab4df30f6b4dfebe,0xf23dfbdbdcb4dfbd,0xe30f2c4df460eeb3,0x4dfac4df18fe3661,0xfbc4df4e2df39fdc,0xe3313dfe31dfec4d,0x481dffc4dfcc4df5,0x8a2df553b55c42df,0xad14dfc14dfaa335,0x567ea0e2b30c0c,0xa00e2b2d4df2b53d,0xa734df0ea1d4df4e,0x552b0d4dfe53df,0xdf00bb0e030e09cf,0x4df510e01bbe0b24,0xe065651a3df0e6e9,0xea6e03d3d63d2ea7,0x59950e03d4df3e01,0x51b550e04d4df7e0,0xcf3dfaa335b92df5,0xa2e2b30c0cadf3df,0x4df52e2bfc11545e,0xeacd4df0ea10e5dd,0xd4dff53dfa834df0,0xe1d92df112b2bab,0x8e1e04df11bb0e13,0x4f94df40e100e13b,0x2b3e145452a3df0e,0x2e1fcfc4fc40e12e,0x12b0b0b2b4e12edb,0xe1fd4dfae1ed4df1,0x532e0c7e33e0c330,0xc6e310e51500e2b0,0xf4e4df2b12fe30c0,0x5f31df5e4df52ba6,0x500e52b6e4df55e3,0x2e34ea0553b553b5,0x5df9ea0050e3b50,0x4dfc14dfaa415df0,0xe30e534ea2e3ad1,0x511e52b7e4df32ea,0x2e34ea1551b551b5,0xf5ea1551b1b53e2b,0xcf3dfaa515df105d,0x2e32e2b0e3adf3df,0x4df30ea30e2b30e5,0xfe3472df32b2b59e,0x1a0db2ca2cdb0a02,0x472df7e31a5ca5ca,0xce4dfdb0c0c13fe3,0xb9fde4dfadb2f1df,0xedbadbee4dfa5e3a,0x2b660033b2532305,0xb2b3b3b2b2b03d00,0x32edb094df992b02,0xf2b2b22638a2df25,0x63df0edb32b934d,0x3c0e2b30c0c3ecdb,0xf4df0e2bfe4df53c,0x131b5535315ea2b0,0x4df0b0b5fc115441,0x2ea1551b1b550b88,0xdf557755b92df553,0x3ca163df0ea35a34,0xf552becec530c0c3,0x4ea56f4df0e55f4d,0x607df550555d0054,0xe3b50055b91df55,0xea1551b1b551005,0x2eab34df0eac15df,0x2df905df2ea263df,0x5205df2b305dfad1,0x5df52b51e2b30c5,0xb0b0b8b8b4edb554,0xb3b2b2b2d4df2b58,0xedb0b4b4b2b00e2,0xb3e2bc34df2b2b22,0xcec3ec2edb363dfd,0xc551e2becec2b2be,0xdf88d80df2253c3,0xd4df8b000e8bd8,0xcb84df1eec23d4df,0xa4df0b770bc84dfe,0xe4df8b228b3a3df0,0x535ec7e4dfd34df4,0xa463dfce4df8b8b3,0xec2bfe4df8b8b3a3,0xcec0cecec32b2bec,0xf353c3c5ec305dfe,0xb1eec0502fe3672d,0xdf7e3150e3c51502,0x2becec2b14fe3672,0xa53c3c55e353c3c5,0x94b4b59b999b9b4e,0xa10e51b55dd4df55,0xfa3e5e34df55770e,0x553c3c33c2ea563d,0xe53c3c2b2b553c3c,0x10e9bbcf88bcf220,0x4df1bd4df92299b1,0x4df3c194df2e3ced,0x229b4a3df1a4df29,0xe4dff34df5e4df9b,0xde4df9b9b35353c9,0x4df9b9b3a3a663df,0xc3c3c3553c3c55f,0xcec3c3c2b3c205df,0xeeb82f8882f223c3,0xb2524d4df05eb000,0xc52e3cfd4df12b03,0xc394df3e3c2e4df3,0x5a3df2a4df494df3,0x44df6e4dfeb22eb,0xc3cbe4df3c0e2b55,0xa763dfee4df33c33,0xc6f4dfec0f4df3a3,0x3033df3c3caf4df3,0xec405df52b0c3c3c,0xf3e74df5e32b2b1e,0xdf221d4df1e3f74d,0x3f84df77cd4df784,0x71e22e3672df07fe,0x1272c15df04fe31e,0xb435bb43434bb40e,0x405341e135341b51,0x411343411043b53b,0xf456a3df0e43a4df,0x25df54972df5725d,0xe412e2b144df4110,0xc125df4c4c44c410,0xc0e42edb863df0e4,0xf1df425df2b4c114,0xe14c12b13c3c12b3,0x7d4df09fe313c3c3,0xf3ba91df3b925df0,0xfe3111e3c110484d,0xf1dfa25df825df22,0xe3113c3c115e2df4,0xe7cbb50e013c3c15,0x1e7c3b53b635bb61,0x515001eec00361e0,0xe64a4df5151b51b,0x2df5635df657a3df,0x44df600f25df56a7,0xc7c67c2ea00e6062,0x963df0e7c035df7,0xcec07c007c0ea1e6,0xe05141df435df50e,0x9fe350ec007c051,0xdf1835df001eec00,0x1984df1b02f1bb35,0x5df00ecec0022fe3,0x13df241dfc35dfa3,0xfe3ec0ec01e31e04,0xf3b445df0f35df09,0x45df0084df3bf91d,0xdf1b63f1b645df10,0xdf145df1efe31284,0x5df6e2df5f1df545,0x13df341df745df24,0xdf845df345df5e35,0xc0c00e3d42df581,0xdf2e05e32e001fe3,0xdf0004fe31de0e14,0x5df7e059950e0945,0xfe30c0c10e30e0a4,0xe30ae1ef3dfbe105,0x5df112b0b0b2b07f,0xe3d0e1f45dfae1e4,0xcb222b0e03030c07,0xe2b300ecb992b4e,0x6b04e3d2b4ecb2b3,0x55df141f41f3e06b,0x5535ea0555df0e04,0x50e1c7750e13130c,0xc530e5314e1c0b0b,0x7b110ea31e1c52ef,0xdf11001f01f1e17b,0xea001955df0e1855,0x3030c5532ecb5cb2,0xe5304ecb51e14e0,0xf465df0ea32e10e0,0xf55df0065dfae12d,0x11165df101003e1,0x200e980df222e8b0,0xf8b3233b20e8b302,0xf0b770b980df980d,0x8b945df03e8b4e4d,0x1f01fd45df01f0e,0x5df3e8b0b0b8b8b3,0xb03030001f01f045,0x41f101f065df01f6,0x80df222e9b0e141f,0xe9b3177192290e2,0xdf280df9b3231b2,0x992e280df5e4df28,0xf41f0e9be45df19b,0xf5e9b341f41f255d,0x3031141f41f1855d,0x41f41f041ff55df0,0x222eeb0041f7b01f,0xeb3177102200eacf,0xacfacfeb3231b20e,0xa45df03eacf6e4df,0x1f0eebf45df12b05,0xeeb301f01f355df0,0x1f955df01f555df5,0x33df41f41fb55df4,0xe10165df1003032,0xbb1e0331e046f1e0,0x4df0e0ac6df0e0bb,0x412e032e00c2e023,0x5458a3df0e45a4df,0x5d5d45d41e17e04,0x10e0a65df005e16e,0xb65df10ae1965df1,0x1550501b551101e1,0x3a424dfa995df4ea,0xf4ea1551b1b5512e,0x500e3aff3dfab75d,0xea2e351e30050e3b,0xb5c65df2bd65df34,0xe06e30355e65df52,0xe0824df0e0c26df0,0x30e002fe310e05cb,0xa0e0175df1e007fe,0xea0e0275df7e0a99,0x51550559c6df5505,0x510efc115924df77,0x344df4ea1551b1b5,0x39aa63df3ea0b0ba,0xdf550050e3b50300,0xe5375df7e2df475,0xf8802055575df5fd,0xa24df0a24df3e071,0xfa74df774e0b24df,0x3530e59a3df6a4d,0x5df2e036360e08b0,0x3b3b0975df5e097,0xe3030a75df59950e,0x24df0e0bc6df0e06,0x2fe310e01bbe0b,0x9500e3b0008fe30e,0x774ea003b3b7e059,0xea10e59e0d24df,0xd75df1ea04ea0e05,0xe00e91e055995950,0x9bcf889223e03b50,0x9965df5e9e24df22,0xf993ec0f09011b0e,0x99aa3df7a4dfc74d,0x5df959c65df9229b,0x5df36369939399f6,0xe93550e9375df9e7,0xb0e91ec0f990c0f4,0xd4df071f8b8b00e3,0x34df124df0975df3,0xdf03b674df3b1e00,0xdf974df0d75dfa65,0xdf0e8b8a4df8bb74,0xbb72df8b7e4dfba3,0x44df0e8b945df8b8,0x62f8bd65df32e3b4,0xdf8b8b71f8b71f8b,0x1e3bb63df0e8b175,0x8b008b8b71f8b71f,0xd5fe75df475df0e0,0xb08b08b1e3b613df,0xea03b3b53bc0f1e3,0x24dfaa75df4d4df1,0xb65df12e0a134df2,0xdf5c0fd74df3ec0f,0xb5ebaca3df0ea9a4,0x44df0eeba45dfebe,0xa34ec0f55e65df55,0xeeb275dfebebaeb,0xeb00eb5ec0fc63df,0x333df6ec0f575df5,0x43434bb40e18ec0f,0xf5cc6df45d4df5bb,0x41e135714df4162d,0xdf4113434115e3b3,0x54545da3df0e4aa4,0xe3b644df411b45df,0xfdcdc4dc410e4113,0xedbd63df0edc185d,0xdf2e3bdc11dc0e42,0xf3b3b7e919918e2,0xe0dc6df0e0de31c,0xe310e01bbe0614df,0xf1df0485df0e024f,0xec0fce01991006,0x514df0385df05e31,0x114fe31c0fc0f2e0,0xb53b3b52e1c0fc0f,0x356b6b05bba1e6bb,0x80df35b24df324df,0x1b5155e3b6b6b1e7,0xdf0eaba4df5151b5,0xdf6b56b8e4dfaea3,0xdf0e6bc45df6bcd3,0xb6ba6b2ea3e3b744,0xbe63df0e6b685df6,0xdf780df6b0ea2ed,0xdf59e2df2e3b6b78,0xdf51e3b5541df785,0x681df0e3b556b780,0xba1e8bbb53b3b53b,0xb05bc6dfc85df35b,0x3b8b8b1e980df1e8,0x4df5151b51b5155e,0x5df8bafa3df0eaca,0x45df8b8bc72df5e8,0xf53e3b844df0e8bd,0xa8ba274df0e5a85d,0x3df0e8bb85df8b8b,0x980df8b0ea2edbf6,0x85df51e3b8b980df,0x80df51e3b5641dfd,0xe16e3130e3b558b9,0xe1804df0e1d26df0,0x30e109fe300e12c8,0x11db0b0bdb1103fe,0xe1295dfae1195df,0x2b8c6df2b2b05edb,0x4df222b02b2b12b,0x3b3b2b2b03d002b9,0x944df4edb6602b2b,0xbdb073df3edb99db,0x12b0e1b1e2b31130,0xf395df0e2b495df1,0xbed595dfed2b713d,0x4df3e1a1f881712,0x22e1e04dfa04df1a,0x3dfda4df11e64df2,0x40e19b113530e50b,0x2b4e1a95df2e1343,0xb1b1a95df32b0b0b,0x224edb1b95df0e11,0xb1100e2b7e1c04df,0xb2edb2e14e2b10ed,0xe1c95df2b0b0b2b0,0x11b1b0b0b110e0b5,0xf220b71f880b770e,0xe0ba65df3e0bd04d,0xb0b3e00f10b103b0,0xfea4df0b0b174df0,0x50bd65df0b0b1b3d,0xb30b30b0ba85df0b,0xb495df34342e0b8,0xf8e0bd95df2b2b0e,0x10b0b1b1b0b0b100,0xe12d6df0e16e313,0xe300e13b8e1e04df,0xb0b2b04fe30e109f,0xe1b8e10e1b112b0,0xdf1a1f9b9b10e1b1,0xdf104df1a95dfed4,0xc95df965df2e1f04,0x4df1bf64dfd64df1,0xf0e9bfa4df9b1b47,0xd72df9b9e4df2b3d,0x4df0e9be45df9b9b,0x1b9bf8f9bc65dfa4,0xf9b9ba1f9ba1f32e,0xa1f173df0e9b195d,0xb119b1e1b9ba1f9b,0xdf3bfd95df395df9,0x6e1b19b19b0e1ae2,0xd4df1edb10e1b00f,0x4df204dfdbb95dff,0xfb65df02e1db01,0xb4df2b00f574df3e,0x2bebdb3b3df0edb0,0x4df0eebf45dfebeb,0xf2b2be65df2bb4,0x5dfebebdbebdb34e,0x5e00f273df0eeb29,0xf595df2beb11eb,0x50e08e00f433df6e,0x60e4df5bb61e1dbb,0xf3df6862df53d6df,0x353600361e0357,0x3df0e61b4df55e1b,0xf600055df565654b,0xd63e1b00e606c44d,0xf0e1d1a5df1d1d61,0xd001d0ea1e60373d,0x813df2e1b00b0b01,0x51b1b500f6e1b1e0,0x57b7b15bba1e7bbb,0xdf35e04df404df3,0xb53b2b057b7b1e48,0xea2b4df55e1b02b3,0xb57bae4dfa5b3df0,0xe7b155df7bdd3df7,0xba2e1b2e2bd44df0,0xf0e7b2a5df7b7ba7,0xdf7b0ea2edb473d,0x3a5df2b7b480df48,0x913df2e1b2b8f1df,0xf6e1b2b7b480df2b,0x1e9bbb51b1b5e42d,0x52d6df5a5df35bba,0x9b9b1e280df1e9b1,0x5e1b02b3b53b2b05,0xba6b3df0ea3b4df5,0x9b9be72df57a5df9,0xf5e44df0e9b255df,0xb2b964df0e2bf65d,0x4a5df9b9ba9ba2e1,0xea2edb573df0e9b,0x2b9b280df280df9b,0x1e1b2b9f1df6a5df,0x55e1b2b9b280df2b,0xf5bba1eebbb51b1b,0xf55d6df9a5df2e4d,0x355f3df4f3df962d,0xe1b5e3bebeb1eacf,0xa7b3df0ea4b4df55,0xbed3dfeb5ebbe4df,0xbf44df0eeb355dfe,0xfebebaeba3e1b3e3,0xedb673df0eeb8a5d,0x3bebacfacfeb0ea2,0xe35e1b1e3b1e1b1e,0x18d3df1ba5df10af,0xf000fe3000f00f2e,0xe11afe32e000f00,0x8e19d3df0e1dd6df,0xb008fe31e00e11b,0x15af1ca5df0e100b,0xe014fe3110000fee,0xe06d3df0e0ed6df0,0xdf0006fe310e01bb,0x3df99ea5df0e0fa5,0xe30e00b5df8e09a1,0xdf0e1fd6df0e114f,0x9fe300e13b8e15d3,0xbbe2df0b0b2b5df0,0x14b5dfce13b5df10,0xf0e03b0e01afe30e,0xfe310e01bbe0b24d,0xaf1df0ab5df0e008,0x9b13df998b5df00,0x3f42df0e0db5dfbe,0x524df0ab5df00afe,0xe3334df0bb5df2e0,0x6afcb5df9b5df00f,0x9c5df10efe3c13df,0xf17c5df2e1704df1,0xdf5c5df00fe3ad3d,0xfe3ce2dfbf1df8c5,0x1e04df0e11b0e11e,0x5df0bfe300e13b8e,0xf110bde2df0b0b6c,0xac5dfee17af19c5d,0x5df1ffe311781df1,0xb1c1df3b5d5df00d,0x5df11d5df01d3df3,0x313d3df1b3af1b7d,0xdf6d5df2d5df08fe,0xee2dfdf1df16fad5,0xfbd5df8d5df3d5df,0xf5e3d13df8afa41d,0xdf881df9d5df4d5d,0xe6df0e014fe3052,0xe01bbe0893df0e0,0xe0dd5df0006fe31,0xe099e13df99cd5df,0xe114fe30e0ed5df7,0xe1793df0e11e6df0,0xe5df09fe300e13b8,0x5df10bfe2df0b0b0,0xbe60e12e5dfce11e,0x6880033b243230,0x1e89960663b3b1e8,0x6830e861e83bb243,0x431be463e8680e63,0xb11fcfc41131b443,0x441b1b1e5b0b0b45,0xb41e5b3bb4430e41,0x45e5b884345b30e5,0xf440445d005d5dbe,0xe3b40044bb44a07d,0xf41441b1b4410040,0x22df842e03f0e403,0x41e63bc3885b5b81,0xb8ce71f448e5df46,0x71f5e5bc3f4e8008,0x1f3e5b88bc8838e8,0x2e5b12e8119b8cea,0x8838e5bbcf1e8f2f,0xeb8882f5b5b3e8bc,0x1e83830edbaa82f8,0x88bb2e5b12e800eb,0x1e8693df881b241b,0x5e830e83bb0e882f,0x61e88e5df46bc883,0x7febb615df2ebb6,0xcfcf5df6f5dfaeac,0xef5df7f5df0f2df6,0xdf5eacf13dfc41df,0x2df981dfff5dfaf5,0xe0303bc663de615,0x9961e00ef90df226,0x430300f90dff90df,0x2f3e3d63d60e0bb0,0xe06b6b03d9961e04,0xe0106df03d15c5c3,0x3bc443de40206df0,0x40e7a0df7740e131,0x43134e17a0df0b0b,0x2f3efc4fc4113bb4,0x17b7b2e1fc0b0b49,0x6df1fc1102c2c1e,0xdfce41606df0e15,0xbc44001e5a0df45a,0xe5d45d41e14e0303,0xbb443030003f03f3,0xf116df005d1e14e0,0xc06df0d06df0222d,0xb11e06df101003e1,0x2200ec90df22ee8,0x90df8b1e2c20e8b3,0xb71f0b770bc90dfc,0xb0b034f3e8b71f8,0x8b8b32e2c0e71f40,0xdf83f8b8b71f8b0b,0xf2e8b3002c2c0106,0x2cd06df2c2c83f83,0x90df22ee9b15c5c1,0xe9b3177192290eb,0x90dfb90df9b1e5c2,0x15f3e9ba1f9ba1fb,0xea1f419919a1f9b9,0x6dfd2f0e9b32e5c0,0x2f2e9b3115c5c150,0x5c5c05cc06dfd2fd,0xdf2201feeb5c5c2c,0xeb3177102200ee90,0xdfe90dfeb1e2c20e,0xf3eeb82feb82fe90,0x82f4199100b0b0cc,0xdfdcf0eeb32e2c0e,0x6df5c606df2c206,0x100303633df5c5c8,0x18fe3000e10e06df,0xf916df616df5e30c,0xdf716df1f2dfff1d,0x816df023dfb7fa16,0x6252dfa81dfb16df,0x6db009a2df03002e,0xbc036696db6ecbdb,0xf90df6f90df60030,0x961e042f42ff90df,0x5cbe02c00f90df9,0x16df2e0616df010e,0x123df99c16df2e0d,0x112e4009e16df7e9,0x2efca4a11c92df13,0xf41131bc133e4a4a,0xf7a0df7a0df47a0d,0x17a0df0b0b492f92,0x1e100e12c8e15c3e,0xb0bc16df1e1716df,0xfce1226df12f2df0,0xecba4a1e40e1326d,0x1e13e0ab1df03003,0xa0df5a0df45a0df4,0xe030bc0e003f03f5,0x36df4e1816df2e13,0xf26df0011322df13,0x3fe1e26df110e0,0x8b1e1036df10110e,0x8b082df8bce4df1e,0x85df2e2c175df02e,0xb8b14f8b0b32e2cb,0xdfc90df8bc90df8,0x2c31e2c034f34fc9,0xb0b8bc90df0bbc2e,0xf083f83f00916df8,0x6df0b002e2c0d16d,0xf32c33e0be41df43,0xe2cf26df1e2c9e83,0xf1e9b10b5c0e2c12,0x92e9b182df9bde4d,0xe5c195df19b4cf9b,0xdf9b32e5c4a5df2,0x5fb90dfb90df9bb9,0x5c199bb90df915f1,0xa16df9bbc2e5c31e,0xdf436df9d2fd2f11,0x12e5c1226df19002,0x13ed2f1135c36e91,0x2c2e5c02e5ce26df,0xfebee4df1eeb0e5c,0x2c275df02eeb282d,0xa5df2e5c295df11e,0xfebe90dfeb32e5c8,0xccfccfe90dfe90d,0xc2e2c31e5c100b0b,0xdcfdcf00b16dfebb,0x326df11e2ce16df0,0x3df2e5c626df2e5c,0x36df100dedcf73,0x6df4409e40e02e10,0xe86df7441440443e,0xc114053dff43df47,0x2e41441b1b4410ef,0x880300390e40e92f,0x22aea1f880e48440,0xdf880201b8809e98,0x830e83bb3e899493,0x6df6609e69e91e84,0x176df2660661662e,0xd006e43dfd43df62,0x3e42f0663b3b6603,0x631130b0e60e42f6,0x5b5b0e65b15b5b0e,0xb17e0b5b22ae71f,0x393df0b0b1213b0b,0xe34f1e71f0b41e0b,0xd9e0b660e0b0e5b1,0xb03e3d616df02fe3,0xb3b03d0222e03033,0x6b0b43df993d0e03,0xf0e03000c0c006b,0xf0f36df20e01f0ff,0xfc0046df9900146d,0x1b13efc716df02fe,0xdf0b0bfc772e1313,0xb1e11b1b1fc0ba43,0xb0f03110c0c117b7,0x46df0b0b72e10b0f,0xd1646df11746df15,0xe5d04e5d816dfde5,0x5d1e0303b07df03,0x11b1b15d10e03b3b,0x422df356df05d3e,0x3e1e46df0f46df,0x2fe8b11056df101,0x2202204e8b916df,0x36df20020b770b1e,0xb00b0fb0f146df0f,0x46dfb0f6b03030b0,0xfe9b1f0ff0f1b0ff,0x292214e9ba16df02,0xdf9921121e177192,0x1f0ff0f746df1546,0xf0f0fe46df03031,0xfeebf0f7bb0ff0ff,0x202204eebb16df02,0x231b20eeb3177102,0xf2002c43dfb0feb3,0xff0f646dfb0f046d,0x3833dff0ff0fa46d,0x56df10dcfdcf2eeb,0xdf03002e4000e100,0x34e16ecb54500da2,0x2c0df400bb0bb030,0x22df3e17e02c0df4,0x56df002e10e07e1a,0x10ae1d56df110e0e,0xb62b45451e1f56df,0x16df86865b45b462,0x701b72110773dfc,0x177fc11fc0b0b112,0x3d003d991120e1b2,0xb0b7220073b3b270,0x27266df72299270,0xe200ae62230e60e,0x2b5e06e2024e09cf,0x88e60e22e60222b2,0xe2623ecb3ea2df2e,0x6229cbd66df5ecb4,0x6df91e00b000fe3d,0xd0e93e00e30099ae,0xb2e90e0e66df2923,0x3002e61e94e03b3,0x62b6ecb222b009cf,0xf6e06e42f300662b,0xe01bbe03b001e42,0x92166df02e3b2e01,0xe92e6003b3b7e02,0xe3d08e96b6b69e3d,0x66df0e67743df523,0x20e2b02209e92666,0xe29e03e80e022062,0xed21e0222e07e210,0xb9395df92290e01e,0xf5e93e8993e86222,0x43df0e21b0e9d56d,0xed5e9220e92e2996,0x85b4df9921eed220,0xdf223d4df08b3df8,0xfd3df22fe4df0ba2,0x1e3b054df00455df,0x2e80374df77495df,0x6df4c0df824c0df,0x3df804c0dfd16df1,0xe03b3b21e5b1e887,0xf0443df3b343df21,0x36df543df202e56d,0x2db2df202146dff,0x70e66df1e3b1e70,0xdf886b4df2ed1e3b,0xca2df224d4df09b3,0x5df0e3df220f4df0,0x595dfed154df0055,0x16df206df5e85eed,0x3b25e5b973df808e,0x12002f56df13e03b,0x6df943df3b843df2,0xeed77266df720004,0x87b4df8eeda33df4,0xf2325d4df9ab3df8,0x3df221f4df394a2d,0x3b254df11655df1e,0x38bb232bb819911e,0xdf0c0df820c0df88,0xf810c0dff16df306,0x1391e19911e8a73d,0x13b3f2df6e3b321e,0x6df246df110eed21,0x2e3b22eb2df21134,0x3b7e91192113f2df,0xa2df03002e61ed3b,0x6df003ecb222b003,0x12b6100da1df087,0x4f6e01e800bb030e,0xe01991004c1df0f,0x10e01bbe03b0e01b,0x210024f0976df4e0,0x8b4df100eedce019,0x76df0bb3dff4ff4f,0x76df2f4df02a2df5,0x755df2e3df382df6,0x4f01eded1354df00,0x4f6e5dff4fbb2dff,0xdf406dff4f1b2dff,0x1b73dff4f0f4f026,0x24f0476df01eded,0xdf11446df1eded2e,0x2ffe32e1eded1fb2,0x76df9e010e01b8e0,0xe3b31feac9e0292b,0xba01df1b21c76df5,0xe76df3e3b1eac121,0x51dff41dff76df2,0x23202e61e3b5eac2,0x24f4df3f4df369cf,0xb695df6ecb482df2,0x6bb232bbcbcb94fc,0x3df868126df61e83,0x363b3b886861e8c7,0xb4f2df6e3b320602,0xcb23d121b61b2163,0x86df4f2df2e3b0e2,0x3dcb3d1e3b29af21,0x3bb81df3b3b2cbcb,0xb1b212b5e3b31fe3,0x86df3e3b1e3121b2,0x11e3b5e32251df22,0xe711ae47730e40e,0x1e18e7172e1d92df,0xe40e72e4172e4545,0x21e1c30a2df2e5b8,0xbfca86df1efc6e72,0xe19100fefc222e40,0xe3110b0b9e6df0b1,0xb86df70b7fc6e0b0,0x41e0b2e11b1b7e0b,0xb7b7b49efc0e0b2e,0x4103df443efc16e0,0x71ce0b2744286df4,0x5b0e17714540e517,0x24e19e700e77e13e,0x70b0e11b1b120e12,0x5b45450b475df0b7,0xdf3e0b3e5b0b0b3e,0x3df7703b0e0be56,0xb3e70e0b70b0b770,0x1120e1b21fd7e0]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w2,w3,w23,w0,w1,w4,w5],[w2,w3,w23,w0,w1,w4,w12],[w2,w3,w23,w0,w1,w4,w10],[w2,w3,w84,w0,w1,w4,w5],[w2,w3,0xf0f0f0f000f000f0,w0,w1,w4,w5],[w2,w3,w119,w0,w1,w4,w5],[w2,w3,w98,w0,w1,w4,w5],[w2,w3,w229,w0,w1,w4,w5],[w2,w3,w76,w0,w1,w4,w5],[w2,w3,w0,w130,w1,w4,w5],[w2,w3,w0,w225,w1,w4,w5],[w2,w3,w0,0xf0f0f0f0fff0fff0,w1,w4,w5],[w2,w3,w0,w57,w1,w4,w5],[w2,w3,w0,w131,w1,w4,w5],[w2,w3,w0,w227,w1,w4,w5],[w2,w3,w0,0xf0f0fff0f0f0fff0,w1,w4,w5],[w2,w3,w0,w42,w1,w4],[w2,w3,w0,w42,w1,w4,w5],[w2,w3,w0,w56,w1,w4,w5],[w2,w3,w0,w196,w1,w4,w5],[w2,w3,w0,w195,w1,w4,w5],[w2,w3,w0,w200,w1,w4,w5],[w2,w3,w0,w199,w1,w4,w5],[w2,w3,w0,w102,w1,w4,w5],[w2,w3,w0,w48,w4,w5],[w2,w3,w0,w231,w1,w4,w5],[w2,w3,w0,w104,w1,w4,w5],[w2,w3,w0,0xf5f5f0f0f5f5f0f0,w1,w4,w5],[w2,w3,w0,w103,w1,w4,w5],[w2,w3,w0,0xf5f5f5f5f0f0f0f0,w1,w4,w5],[w2,w3,w0,w208,w1,w4,w5],[w2,w3,w0,w82,w1,w4,w5],[w2,w3,w0,w207,w1,w4,w5],[w2,w3,w0,w81,w1,w4,w5],[w2,w3,w0,w51,w1,w18,w4,w5],[w2,w3,w0,w51,w1,w4,w11,w5],[w2,w3,w0,w51,w1,w4,w5,w12],[w2,w3,w0,w51,w1,w4,w5,w10],[w2,w3,w0,w228,w1,w4,w5],[w2,w3,w0,w226,w1,w4,w5],[w2,w3,w0,w105,w1,w4,w5,w12],[w2,w3,w0,w118,w1,w4,w11,w5],[w2,w3,w0,w1,0xfff0f0f0fff0f0f0,w4,w5],[w2,w3,w0,w1,0xfff0fff0f0f0f0f0,w4,w5],[w2,w3,w0,w1,w18,w4,w220,w5],[w2,w3,w0,w1,w18,w4,w71,w5],[w2,w3,w0,w1,w18,w4,w5],[w2,w3,w0,w1,w18,w4,w12],[w2,w3,w0,w1,w18,w11,w5],[w2,w3,w0,w1,w18,w10],[w2,w3,w0,w1,0xffff000000ff0000,w4,w5],[w2,w3,w0,w1,w38,w4,w5],[w2,w3,w0,w1,w38,w5],[w2,w3,w0,w1,0xffff000033330000,w4,w5],[w2,w3,w0,w1,w203,w4,w5],[w2,w3,w0,w1,0xffff0000aaaa0000,w4,w5],[w2,w3,w0,w1,0xffff0000f0f00000,w4,w5],[w2,w3,w0,w1,w4,0xffff00ff00000000,w5],[w2,w3,w0,w1,w4,w39],[w2,w3,w0,w1,w4,w39,w5],[w2,w3,w0,w1,w4,0xffff333300000000,w5],[w2,w3,w0,w1,w4,w205,w5],[w2,w3,w0,w1,w4,0xffffaaaa00000000,w5],[w2,w3,w0,w1,w4,w129,w5,w12],[w2,w3,w0,w1,w4,0xfffff0f000000000,w5],[w2,w3,w0,w1,w4,w71,w5],[w2,w3,w0,w1,w4,w11,w5,w128],[w2,w3,w0,w1,w4,w11,w5,w12],[w2,w3,w0,w1,w4,w54],[w2,w3,w0,w1,w4,w34],[w2,w3,w0,w1,w4,w161],[w2,w3,w0,w1,w4,0xffffffff55550000],[w2,w3,w0,w1,w53,w5],[w2,w3,w0,w1,w33,w5],[w2,w3,w0,w1,w162,w5],[w2,w3,w0,w1,0xffff5555ffff0000,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1603) (nx := stop_x_7) (decHints stop_P 3347 [0x4511d92df13112e4,0x2f3113e45452efc5,0x11b115e92f2e16e9,0x166df4e100e13b8e,0xe1b8e12e1b770b7,0xdf1cb3df889b4df1,0x5f4df1e92df77ed4,0xdf11855df3e3df22,0xba64df22375df454,0xf823c0df2e5b11e1,0xdf226df506df3c0d,0xe1b5e8d73df813c0,0xf2df722d56df2e10,0xdfe33df1bd33df7f,0xc2df211746df546,0xe1b121b86df112e2,0x1db3df88ab4dffd6,0x4df1f92df77fd4df,0x11955df4e3df226f,0x5efd575dffd554df,0x5b326df606df5e5b,0xe10e1b5e8e73df81,0x3df707122f56df03,0x11646df043df1bf3,0x3df4efd22266df22,0xf5b5bbb4df8efdb3,0xdf7370e4df0beb3d,0x3df777f4df30b792,0xb0654df00a55df5e,0xb737bb0b1e1b00b0,0x5b71c0df5b5b30bb,0xf426df706df1c0df,0xb0b0f73df5b01c0d,0x371e030b4e1b00,0xb223df6e1b001efd,0xdf700946df846df1,0xdf4e1b000b7001c2,0xffe3fd6e1b1e0223,0x6dfbe100e13b0e12,0x1feacde10e70b736,0xbac1df3b70066df3,0x466df1eac5e1b073,0x302df202dff86df7,0x41e1b5eac1e1b0e7,0x4df34d92df43412e,0xfc582df749f4df8f,0xfcea1dffc675df2e,0x1e5b34bb434bb2e4,0x4083df0efc526df4,0xdf341b1b3e5b45b,0x73b43b704371e8b,0x1c7fc1b323df6e1b,0xb0e7402df7566df7,0x1cfc1cfc323df2e1,0x31fe3352df1e1b3e,0xe35e1b073b53b705,0xe1b0e7b4f7666df1,0xf88cb4df1e1b5e31,0x382e4df1e4dffb3d,0xf4df3bd3df692df2,0xdfb55df6e3df22a,0x1e3b754dfd90dfd9,0xe838bb232bb81e1b,0x90df8626df806df1,0xdf4e1b1e8183df8d,0xd90dfd90df023e36,0x2a46df5e1b5e3b32,0x3e1b1e3b0e2d90df,0xbf4df1e45e1b1e3b,0xdf44292df24215df,0x775df3e4c1234525,0xbb232bb1e83e424c,0x283df848726df434,0xb2e21c24c4e1b1e8,0xdf0d0df024c4c3e1,0xb023b23b202320d0,0xac2723e1c224c5e1,0x2df2e17df222dfe,0x23b2025eac3e1b2b,0x1e1b5eac5e1b023b,0xb0e10ce11e22dfe3,0x3df88db4df04fe13,0xdf7e3df88cf4df0c,0x862df238f15dfe15,0x4df00c55df36f3df,0xfa1df22875df085,0xdf82fc0df881e1b,0x6df38bb232bb8fc,0xe8383df800826df9,0x856dfb46df4e1b1,0x220766df2ac2df20,0xe030b3e1b02602df,0x2a76df0476df0321,0x5e1b003b602df23b,0xfdf4df1e67e1b1e0,0x5df66392df26315d,0x5df1e63e7c023623,0xbb232bb1e8667679,0x483df868926df636,0xcb27c3b3b2e5b1e8,0x27c7c1e71e3b0e2,0x5e3b321d0df1d0df,0x7c1e3b121b71b217,0xb2dfeac262cbcb77,0x951df7f17df773e3,0xb71b2175e3b5eac7,0x2dfe31e3b5eac121,0x1b0e01ee01e73e0,0x3df05f05feb4dfbe,0x82df596dfef4df1c,0x62df696df18e3df6,0xd0954df11d55df12,0xb2df05f7e5df0fdf,0x5f0b2df05f105f2,0x5f005fa26dfa06df,0x6df10fdfd0583df0,0xf11c46df1351df49,0xdfd2e10fdfd02c2d,0x1311445451e42e0f,0xf0e105403e1362df,0x112e5b1172f1996d,0xe100b0b05e1bb13,0xb13b2e1801df105f,0x96df0e100b703e11,0xe11bae1351df1a,0xfb4df1100fd8e15e,0xdf88ff4df2c3df88,0x238e25dfd25df9e3,0xe55df3314df162df,0x95df11e3ba54df11,0x82ec0df881f6f778,0xf38bb232bb8ec0df,0x83df811b26dfb06d,0xd46df111e5b11e86,0xb22bc2df211956df,0x51df721486df11e3,0xf15e3b321e139174,0xdf71b2796df1496d,0xe32e3b6e9111b451,0xdf5e03b00c0e024f,0xe0292586df0e0c96,0xd96df9e010e01bb,0x11b10c0e124fe30e,0x6df0e70b7866df3e,0xae300e13b9e177f9,0x26feac0e10a6df11,0x3a6df5e03b030e0,0x1bbe0292786df0e,0xac0e04a6df7e010e,0xdf3e11b130e126fe,0x776a6df0e70b7a66,0xa6dfae100e13b9e1,0xf5e3815df4e30e17,0xe32ebb04fe3815d,0x27df2206fe35ebb,0xf7127df772c02df2,0xb2022e0c4e37a51d,0x121b71b217023b23,0xdf2e3272ca6df5e3,0x6dfb66df14fe3915,0x86df5f2df702df1b,0x423df551df3b6df8,0xe5f4b6dffa6df5e3,0x5e3b15df2e3452df,0xe35ebb0afe3b15df,0x4e31e71e20e0c06f,0x17023b23b2021e0c,0x7b6df5e3121b71b2,0x30066222b1e6272,0xb62b00b1df7e09cf,0x69e0bb03001e8662,0x6df5e03b03008899,0xbe0292986df0e09b,0xe0ab6df7e010e01b,0x31e700e20033fe30,0xb217003b23b2005e,0x1e420205e3121b71,0xe1d92df131144545,0xe5b1a2f0e1445453,0xb0b0b45e1bb13112,0x66df3e11b13113e5,0xe177fb6df0e70b7c,0x10c6dfae100e13b9,0x10e7111e233fe30e,0x211023b23b2025e3,0xe317215e3111b71b,0xe03b0bc6df0e026f,0x92a86df0e04c6df5,0x6df7e010e01bbe02,0xdf005df1e8b0e05c,0x5df8b492df28b415,0x2203e8b3b2323bc8,0x2bb2e88b77995df0,0xe8bc26df0e8bbb23,0x2e5b0220783df0,0x8b1e700e2022008b,0x3b23b200321e08b,0x8b1e0121b71b2170,0xf0e126fe32020070,0x7d66df3e11b12d6d,0xb9e177ec6df0e70b,0x1fc6df118e300e13,0x515df105df1e9b0e,0xb5a5df9b592df29b,0xbb75df3e9b1b2321,0x232bb2e817719b29,0xf0e9bd26df0e9bbb,0x9b111e5b11e8883d,0x19b9b10e7112e211,0x11023b23b202321e,0x23e1219b111b71b2,0x52e5dae4c15df417,0xecb22772522df245,0x344032df4434303,0xd6df422666e1c0e6,0x5df22e8b0e28b446,0x2e8b5e2ae8b22e8,0x6df2203b0e24c6df,0x31e70033b22322bc,0x9b0e29b3e7228b22,0xe7ae9b227a5df22e,0x22ec6df12e21e9b5,0x223222d6df0e21b7,0xb773e29b2231131b,0xeeb7e202feeb0e2e,0xf1203b0e25c6df02,0xd6df0e21b722fc6d,0xf423eeb31b223224,0x2ffeac661e26d6d,0xdf0e7e86df700e20,0x3b23b2005eaca23,0xac1e0121b71b2170,0x6df22ffeac20201e,0x10e711bf2df0e217,0x11023b23b2025eac,0x17215eac111b71b2,0x6df2a52df203fe9b,0x31b9937e911991b8,0x3033e9c52df9932,0x52df203fe8b5e909,0xb000b0b0e66df29,0xb0b3233b0b0b35e,0x83f03031e0bb52df,0xe2002dfe37e0b1e,0x3b23b200de31e70,0x32020121b71b2170,0xde310e7111e22dfe,0x71b211023b23b202,0xe00e40e09920e11b,0x504b04b4b5e42e12,0x4446f4007e14b544,0xb4b03e1be6df12e0,0xe04efb0e0454504,0x8e12211e0771e04b,0x3b2e4ba22df4b00,0xb1b120e1ce6df12e,0x3ecb5451e40e11,0xe03f41e13e046f03,0xdf8e13e0bb035e01,0xe3b0011a22df1117,0xe001fe10e1b1100,0xc3df880c4df05e1b,0x5dfae3df88205df3,0xb965df1b54df11f5,0xe1b92291db1df4b4,0x18e26dfc06df1e81,0x1e46df9efb983df8,0xb22df4b2d56df121,0x26f2df22de6df0e2,0xb652df0e1b6e93e1,0xc4df3b5e1b752df1,0xb305df4c3df5b5b1,0xf00065dfbe3df5b5,0xdf4b4ba65df0c54d,0x5b0b770b1e3b0eb1,0xb05bf26dfd06df1e,0xf46df9efba83df5,0xc22df4b7e56df070,0x23df77de6df771e0,0x22df3be22dfae0b5,0xf2c4df3b71b6e3bf,0xf405df5c3dfc6fc6,0xdfce3df982df6d6d,0xb65df0d54df00165,0x1e1b006f7cfbe6df,0xc6f3b2dfc6f8e5df,0x6f0c6f036dfe06df,0xf7c1dfc6f0b83dfc,0x2df00056df1e1bc6,0x2dfce6dff56df03c,0x33df2e1b0d22df72,0x31b852df2e1b1e0c,0x87f0217df0e028fe,0x6fe10e0ee6df1e0,0x3ecb2b62b1e6ce1b,0xf6df2e06b1df0300,0xfb61e1b001b1df00,0xd6f2e0bb036e0fb6,0xb4e01e1b005c1df0,0x1f6df2e0a22df03,0x723df2e1b00802df,0xb07e1b02e1b09fe0,0x6fd6f3c4df552df1,0x7d6df505df6c3dfd,0x265dfde3dfa82df,0xb1dffe6df0e54df0,0xdfd6f9e5df1e1b05,0x136dff06dfd6f4b2,0xd6f0c83dfd6f0d6f,0x56df1e1bd6f6c1df,0xdf1f6df04c2df001,0x1e0623df2e1b0822,0x2afeac552df6e1b,0xdf1e026f0317df0e,0xb04fe01e1b0e02f6,0x3ecb2b42b1e48e1,0x2e405cf3e046f030,0xe0bb035e05d5d4fb,0x2df0417df4e01e43,0xe1b0e03f6df1e0e0,0x1e03305fe0823df2,0x7df0e02afe306e1b,0x4f6df1e0d02df051,0x8e1b04fe01e1b0e0,0xf03003ecb222b1e6,0xe01e81e1b3e04b1d,0xf4e01e1b3e0bb036,0x5f6df1e03b0117d,0x38e1b04fe01e1b0e,0x1df0717df4e028fe,0x6fe16f6df11009c,0xfe6fe6f4c4df3ae0,0xdf8d6df705df7c3d,0xf11365dfee3dfb82,0xdfaf6df11e3bf54d,0xb2dfe6fae5df1c91,0x6f236df016dfe6f5,0xf11e3bd83dfe6f1e,0x1256dfe6f2c1dfe6,0x18f2df2e3b5c2df1,0x11e3b1922dfcf6df,0x1e43bd81df0e3b2e,0x130e11e3b2e1c545,0x5f1bf6df2e1d91df,0x2efb3e1fb4fb411a,0x4af1e6f2e1bb1311,0xb0e19f2df2e3b3e1,0x1cf6df2e1a22df11,0xe12e3b07fe1651df,0xac2e1d81df12e3b3,0x817df0e11e3b2afe,0xe1ff6df1e13c1df1,0xecb5451e4be3b04f,0x4122f3e146f13107,0x3112e62e15d5d4fb,0x1af2df2e3b7e1bb1,0x1e1e91df1917df0e,0x10131304fe1407df,0x3b2afe33e11e3b2e,0x691df1a17df0e11e,0xe3b04fe1707df1e1,0x42e200fe9b0e29bb,0x707df16e25e9b1e2,0x322907df0e21b722,0x451e44b4b3231b22,0xdf130e11e3b2e1c5,0xefb3e11e5b3e1491,0xe11e3b7e1bb13112,0x7df1e11b1117df0,0x85c4dfbe3b04fe1c,0x3df88905df8c3df8,0x20064df00465dffe,0xf232985df885df02,0xf1e817713074dff9,0x83df808336df116d,0x77138bb232bb2e8e,0xe00e202211356df1,0x35e6df1e010e7111,0xb2003b2003e13200,0xb111b71b20e10203,0x70e4b79e8b0e74e8,0x4f6df3e4b4e8b33e,0x77017df3e73b1e4b,0x2e75df773b523773,0xf7d95df9b22d85df,0xde8436df8b776a5d,0xe20208b1219b2e7,0x25f6df2077de6df7,0x1b722c07df123b1e,0x20201b22117df0e2,0xdf380df6c4df7712,0x6dfb05df9c3df380,0x65df0f3dfc82df9d,0x164df880df880df5,0xdfbe5df1e1b1e3b,0x16df380df6b2df38,0x880df380df536df2,0x1b1e3bf83df380df,0x80df880df456df1e,0x3b1e1b1e3b6c2df8,0x9f49f7c4df5e1b1e,0xad6dfc05dfac3df4,0x665df1f3dfe82df,0x2d2df75df0264df0,0xfce5df1e1b03b1df,0xf316df49f7b2df49,0x93df49f049f636d,0x556df1e1b02d2d0,0x2d2d076df07c2df0,0xe1b1e01e1b0a02df,0x617dff66df18fe37,0xb5e31e1b7f2df0bf,0xe1fe1f01afe31e1,0xc4df0e1b05e31e1b,0xbc3df180df180df8,0xff82dfbd6dff05df,0xdf580df765df2f3d,0x1e1b1e3b364df580,0xf8b2df180dfde5df,0xdf736df416df180d,0x3df180df580df180,0xf656df1e1b1e3b19,0x3b8c2df580df580d,0xdf5e1b1e3b1e1b1e,0xdfcc3df59f59f9c4,0x3df192dfcd6df015,0x3b464df11865df3f,0x195fcccce95df11e,0x59f9b2df59fee5df,0x9f159f836df516df,0x1cccc11e3b293df5,0x1e3b9c2df11756df,0x1751dfccccc86df1,0x18fe32e3b2e11e3b,0xafb17dfd86df1e3b,0xe3b1e31e3b923dfc,0xfe0f11e3b1afe31,0xe3b15e31e]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ (stop_d_8_1 ++ (stop_d_8_2 ++ stop_d_8_3)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 (LevelN_append stop_l_8_2 stop_l_8_3)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 526 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w47,w2,w3,w0,w1,w4,w5],[w127,w2,w3,w0,w1,w4,w5],[w20,w2,w3,w0,w1,w4,w5],[0xff00ff00,w2,w3,w0,w1,w4,w5],[w30,w2,w3,w0,w1,w4,w5],[w45,w2,w3,w0,w1,w4,w5],[w117,w2,w3,w0,w1,w4,w5],[w19,w2,w3,w0,w1,w4,w5],[w143,w2,w3,w0,w1,w4,w5],[w29,w2,w3,w0,w1,w4,w5],[w32,w2,w3,w0,w1,w4,w5],[w70,w2,w3,w0,w1,w4,w5],[w62,w2,w3,w0,w1,w4,w5],[w14,w2,w3,w0,w1,w4,w5],[w13,w2,w3,w0,w1,w4,w5],[w6,w2,w0,w1,w4,w5],[w16,w2,w3,w0,w1,w4,w5],[w36,w2,w3,w0,w1,w4,w5],[w8,w2,w3,w0,w1,w4,w5],[w113,w2,w3,w0,w1,w4,w5],[w112,w2,w3,w0,w1,w4,w5],[w15,w2,w3,w0,w1,w4,w5],[w7,w2,w3,w0,w1,w4,w5],[w31,w2,w3,w0,w1,w4,w5],[w21,w2,w3,w0,w1,w4,w5],[w24,w2,w3,w0,w1,w4,w5],[w2,w67,w3,w0,w1,w4,w5],[w2,w9,w3,w0,w1,w4,w5],[w2,w9,w0,w1,w4,w5],[w2,w126,w3,w0,w1,w4,w5],[w2,w159,w3,w0,w1,w4,w5],[w2,w3,w25,w0,w1,w4,w5],[w2,w3,w22,w0,w1,w4,w5],[w2,w3,w23,w0,w1,w4,w5],[w2,w3,w0,w51,w1,w4,w5],[w2,w3,w0,w105,w1,w4,w5],[w2,w3,w0,w118,w1,w4,w5],[w2,w3,w0,w1,w18,w4,w5],[w2,w3,w0,w1,w4,w129,w5],[w2,w3,w0,w1,w4,w11,w5],[w2,w3,w0,w1,w4,w5,w128],[w2,w3,w0,w1,w4,w5,w12],[w2,w3,w0,w1,w4,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 526) (nx := stop_x_8) (decHints stop_P 2616 [0xe30e1bd52df1b1b,0xe1bea2df0e1bbbbb,0x330e0c0e1bba2df0,0xbbd2df0e1b3b0e1b,0x2e307f302f1e30e1,0xb1b32e1b3f1f363f,0xbd3f0e3f3f33bb3b,0xf30c0c31e1b3bb3b,0xf2e1b53f85f65fb5,0x4f5e1b30c30c333,0x9cf0ebbfa2dfbebb,0xdf0e1b3b5eac0ebb,0x31b16feac0e1bad2,0xb2f45f64fe3f0eac,0x1b34e1b4eac31e1b,0xe1b30e1b162df0e,0xc0e1b5a2df1b1bbb,0xe2df3b1e1b30e1b0,0xb9d2df8d2df1e1bd,0xf94fe2fe2fa5f0e1,0x3f95f72f75f27f22,0xf011df3aff6f93f9,0x2f801df1e1ba2f84,0xfa01df4afe2f25fe,0x2f97f14fe2f93fe2,0x3fc5f1e1be2f35fe,0x17f37fe7f54f93f9,0xfa9f1b62f2e1b55f,0x344f6e1b93f43f93,0xa2df0e30b2df01fe,0x337d2df0e33b3e39,0xf36fc7f14fe32ebc,0xb7e30e1b1311df47,0x2df1b3031b1b02e1,0x1b0bb1b3030e1b06,0x8a2df0e1b1b2df1b,0xf1b031b1b00c0e1b,0x9f69f1bf0e1b3d2d,0xaf4bf121dfd11df6,0x1df057f002bfc9ff,0xdf1e1b028f3b3b32,0x7f69f911df69f421,0xb0aaf69f069fd9f6,0xf00721df1e1b03b3,0xeaf3b3b821df0da,0x3b6e1b1e0d7f2e1b,0x30e3be42df3b3b1b,0xb2b2df0e3bbbbb0e,0xe0c0e3bd92df0e3,0x2df0e3b1b0e3b2e3,0xe358f3031df1e32e,0x1f3131df3b32e3b2,0xf0e378f33bb3bb3f,0xc33bb3bb1e3bf21d,0x1dfd21df2e3b30c0,0xe3be21df84f6bf33,0x3b28f1e3b0c30c31,0x2df0ebb3b2dfbebb,0xb0e3b34eac0ebbc9,0x12feac1e2df0e3b1,0xdf1e3b0eac32e52f,0x3b731df35f7bf831,0xe3b34e3b0eac31e,0xbb0e3b30e3b652df,0xb3f0e3b292df3b3b,0x9e2df1b4e3b33b0e,0xdffd2df0e2df1e3b,0xdf141dfa3fa3f541,0x1dfb31dff41df641,0x341dfb3fb3f5af24,0xd5f85f9af6af1e3b,0xdfa3fc31dfa3f7af,0xfa3fb3fa3f8afa41,0x5fa3fc41df1e3bb9,0x1dfb3fb3fb7fa3f4,0x1df3be31df2e3bd3,0xbf31df17f251dfe4,0x3f47fb3f051df1e3,0xf01fe33beaf1e3bb,0xb2e3b92df0e34b2d,0xfe3ed2df0e31b1e3,0x51df651df0e3b018,0x2f32e3b551df43f7,0x3133b3b10e3b02e1,0x3b3130e3b352df3b,0xe3b7b2df3b3b1bb,0x3b3b10c0e3b892df,0x79f66f3d2df2e3b3,0xaf961dfcbf8bf79f,0x3babf11261dfbbfc,0xbf104f1b1ba8f11e,0xffbf79f951df79fe,0x1e3b9bf79f179fc8,0x1df11761df11b1b1,0xb861df156f2e3ba5,0x3b2e11e3b144f1b1,0xb732df48f98f1b2e,0xb3352f3981df3bbb,0x30ebb572dfbb0cfb,0xc0c12f0c881df0c3,0x1dfdb2df3e71df30,0xb5bf3b281dfa7fe6,0x71dffb2dff71df3,0xf1b13f1b581df18f,0xf98f1e31c2df081d,0x871df1e338f1e348,0xb307f3971df358f3,0xb77f0e3baf33bb3b,0xc0c33bb3bb3bb3b,0xbfb31df381dfd8f3,0x71df75f681df76fd,0x1df0c30c30c30c33,0xebbcaffaf781df18,0xdf0ebb3b6eac0e3a,0x2df0ebb1b0ebbab2,0xac52f52f0afebbbb,0xfc31dff9f091dfee,0x5f491df191dfe81d,0xf291df5eacf81df2,0xfe3951df911df0a,0xf0e33b2e312f12f0,0xb2df0e31b0e38b2d,0x91df12f12f19fe39,0xdff5fd31dfd91dfa,0x2f1cf54fe91dfb91,0xdaff91dfc91df5e1,0x3da1dfa7f0a51df,0x3fbb0e32df9a1df3,0x300e3bbbfa1df1ec,0xdf4b1df0300c00c0,0xb06f46f0a1df0292,0xdf7b1df1b0ae2df1,0x1df5b2df6b2df6b1,0xa4f3a1dfc3fc3f7a,0x1df4a1dfdbf8b1df,0xb3bf8f05a1df00aa,0xfdb1df4cf0d21df3,0xfc3fea1df6a1df53,0xb1df0b1dfc3fe81d,0x3b02a1dfc3f0c3f1,0xfc3fb2fc3f5cf03b,0xb4b1df0f5f003b1d,0xf5b1df3be31df0e3,0x1df1e099f55feb1d,0xbab1df00311df09b,0xec1df18f156f3b03,0xbb1c32dfac1df313,0xe1bbb0d1df1ef2f,0xa1df1310c10c131,0xe2df3b0e1dfcd1df,0xdf7d1df6d1df3b1e,0xa2df09f1a92df992,0xc1dff2ff2f8c1df5,0x371df9d1df9c1df4,0xc1df11bc1df5c1df,0xe21dfdd1dfcc1df6,0xf1b1bdc1df17c1df,0xf81dff2ffc1df133,0xf2f2d1df1d1dff2f,0x2f3d1df3c1dff2f1,0xf11b1b1f2f731dff,0xdf5d1df1cf114d1d,0xb09f199ff31dfed1,0x51df11af1b62f0e1,0xd7f1b1bbd1df3e15,0xf4e52f312f9e52f1,0xdf0e12f0e377f329,0xf3f21df3be1df9e1,0xf0e12f33d3f3ce1d,0xf2a1dfb9f39fde1d,0xf3c1df14fa6fee1d,0xfaaf2f1df96f5e12,0x2df0e3cb2df6e39b,0x3d62df0e33b8e3c6,0xf5e3e62df0e31b0e,0x1df2e38f1df8e33b,0xdf01fe31ebb2e39f,0x1df141dfdf1dfaf1,0x1df94f6cfbf1df3a,0x1dfff1df16f5e34c,0xdf2e352f5e38bfd1,0xf3b9e3732df33922,0x62df862df1e3fe2d,0xdf1e3be2df1b1e39,0xe338f9e3a62dfb62,0x1df302df002df12f,0xf402df24f4a1df24,0xf202df5e35c1df72,0xeb2dfbe3bbfc9fb4,0xe33b3e3042df0e3,0x2df0e31b0e3662df,0x2df9e3a02df2e376,0x1dfde3c02df2e3b0,0x6fd02df0c0c9e39e,0xe02df5a1df341df2,0xf5e0c6c1dff6f2af,0xbe3abf57f87ff02d,0x7e3f32df0e30c2df,0x3ce2df1b1e3e42df,0x4fe3462df562df1e,0x8f03b3b008fe33b0,0x31e07c1dfa2f8cf8,0x2c2dfbe33b03b01e,0x2df3b9e3d32df0e3,0x3552df452df1e30f,0xfe31b08fe3d52df3,0xfd5f812df712df04,0x1b15e311b1b16a1d,0xbbbb33bbbb4e311b,0xb3f12df2e312f3e3,0x3bbbb33bbbb33bbb,0x8e3022df6e3bbbb3,0x5e3222df2e3122df,0x622df322df02feac,0xf422df7a1df541df,0x5eac8c1dfa5f722d,0x66f1bf822df522df,0x3bbbb481df48f98f,0x22df331e0c4eac1e,0x1df3b532dfb22dfa,0xdfc12dfb12df3bb2,0xf1b832dfd22dfc22,0xf3e12dfd12df1b23,0x32df333bf0e3022d,0x3e22df0e348f98fb,0x1df3f22dfa02df0e,0x3bb302f3032df303,0xb29f0e3132df33bb,0xc0c33bb3bb3bb3b,0x641df632df232df3,0x22f932df332dfa4f,0xc30c30c30c39c1df,0x121dfa32df432df0,0x2e0c330c0cbe3cbf,0xc330c0c330c0c33,0xe0ce22df3e0c330c,0xc242df2e0c142df9,0x2df342df04fe31e0,0xf442dfaa1df5af64,0xf5e3bc1df95f742d,0x61df2bf842df542d,0xbbbb1e3bb00e3b2,0x4c2dfd42dfb22df,0xc0300bf802dfa7f,0xf42df942df02e30e,0x3a12df912df1b01b,0x2df8f1df0e3122df,0x3142df33871df3f2,0xf330e3b33b02df0e,0x33bb3bb363f3a42d,0xb30be1df0e3b42df,0xf3b030033bb3bb33,0xfc42dff8f03b152d,0x31e0cc1df3af052d,0x21df0252df3b0030,0xbbb1e3bb10e1b3b3,0xc2dfa52dfd22df1b,0x1702df602df18f16,0xdf942df1330e0c13,0x89f512df3b13bb52,0x9f1df0e3222df1e3,0x2df33971df3032df,0x3a42dfc02df0e324,0xbb330e1b0e3131df,0x1df0e3852df33bb3,0x11331b313bb3bbce,0xcf6afc52df952df3,0xc1df11be52df1b14,0x1bf52df1b3e1313d,0xeac0e311febba8f1,0xebb5f1df0ebb3b6,0xfbbbb6f1df0ebb1b,0xf62df03feac52f52,0x2dfea1df7af272df,0xc1df801df372df07,0xf472df172df5eacf,0xbcbc14fe3ebf421d,0xcbc0e33b332ebc33,0xbbbbbcbc0e31b33b,0xb52f52f6e3bbbb33,0x3bbbb33bbbb33bbb,0x72dfbcbc2e3bbbb3,0xb1dfa41df972df6,0x1df4afa72df772df,0xb72df872df5ebc1d,0xf3132df1e3fbf67f,0xf378f3b42df2e3ba,0xcbc3bc33f3f3852d,0xbc3bc3bc352f52fb,0xdf1e12fc72df3bc3,0x1b1df8af082dfd72,0xfa01df182dfe72df,0xdff72df5e12f2d1d,0xf10febbc8fd9f282,0xebb8e1df0ebbbc2d,0xbb01bbbbb034eac0,0x2e52f6ebb4f1dfbb,0xf382df03b3b08eac,0x31e03d1df97f482d,0xf10febb3b03b0030,0xc0ebb19f0ebbcc2d,0xb3f1dfbbbb13b5ea,0x10e30e1bdeac3bbb,0x41df682df582df31,0x14eac311b1b15cfc,0x3c72df1bfe311b1b,0xe33b2e312f12fce,0x1df0e31b0e35e1df,0xdf782df32e12f36e,0x882df3b1dfb7fa82,0x5e34d1dfc5fb82df,0xf721dfc82df982df,0xf42f42f322df761d,0x3f82dfb22df0af1d,0xf232df30d81dfe5f,0x42df002dfd8f092d,0xdf03b3b0d02df003,0x712dfb5f392df952,0xbb791df42f42fbb0,0xf091df42ff62df30,0x42fd72df672df42,0xdf03b3b0de1df42f,0xe3b42fe3f42f582,0x1df0300efb0df030,0x492dfd82df07cf4b,0xf4e1df3e1df1b01b,0x2df3ba91df00782d,0x82df4b1df00e3b69,0xe05d1dfe7f592dfe,0xdf3b00c7f0192df1,0x422df3b821df0792,0x22df1bf1df92f92f,0x81dfa81df3f92dfd,0x76f0a2df332df31b,0xfe02df11442df24f,0x8f331df2a2dfc42d,0x92f92fbb111b1b18,0x2f072df31bb691df,0xdf772df92f191df9,0xfee1df92f192fe72,0x192f831df92f382d,0xb0df1310e1b11b1b,0x3a2dfd82df1310ee,0x11c1df0c1df3b13b,0xf11882dffd1df09f,0xdf4a2dfe82dfb91d,0xb6a2df1b5b1dfe41,0x1df11a2df09f10e1,0xf11b7a2df1b3e165,0xcfe3b32df3e3861d,0xdf092df2e3481df1,0x2df8b1dff41df8c2,0x39d1df27f9c2df0a,0xf0e33b0e33c2df6e,0xc2df7e31b0e35c2d,0xe3961df4bfac2df7,0x3e3e9f3fc2df27f,0xfdc2df1a2df03b3b,0x1b0e30c1e301afa9,0xe30e3b33d61df0e3,0xd2df27fe33b03b03,0x2df192df3e3b8f30,0xb1b19b1df051dfec,0x33fcf0e33b2e3111,0x1b1b1330e1b3e30c,0xf16f03f03f522df1,0xdf181df7c2df432d,0xf02df00542df202,0xdf68f31d2df942df,0x1b1b103b3b030631,0x3f291df03f172df1,0xf003ff72df872df0,0xdf03f03fbb096f03,0x1b103b3b030bba31,0x1c91df11982df11b,0xf6e2df2d2dfd82df,0xa1df1451df351d,0x1ab1df03b5d2df3b,0x1bd1df11b4d2df1b,0x1e11e00c0300c03,0x6d2df1b1e3b11b1b,0xe33e3bbe33b11b1b,0x2e3be92df2e3b12f,0xf4e2df2a2df2c1df,0x9e32e3bdd1df011d,0x31b0e3b3e2df4e3b,0xf1df34f34f622df3,0x381df8c2df632dfd,0x83f83f642df302df,0xdf2e3b152df3b26f,0x2dfc52df32e3b752,0xf272df812df65f7e,0x2df972df34ff9f34,0x3b39f34f83f34f08,0x4f682df32e3bbb2e,0xf83fa82df34f64f3,0x3b692df3bd91df83,0xe2df4a2df3b7cf3e,0x3b32e3bed1df37f8,0xf36f83fec2df0c2e,0xf2e3b5d2df1e3b83,0xe33b3b1b0e3b5e2d,0x92df0efe33e1b00f,0x1bdb1df9af7e2df3,0x1e1df2e1bca2df2e,0x2e1bcd2df2e1bde3,0xf15f722df1b1b33b,0xf9c2df932df6cf15,0x2f742df402df681d,0xe2df052df2afd2fd,0x1be52df1b8cf6bf4,0x72df32e1b262df2e,0x72df15f491df15f3,0xf15fd2f15f182dfa,0x15f7bf15f482dfa6,0xb82df32e1bbb2e1b,0x592dfe91dfd2fd2f,0xbeb1df251df8e2df,0xbfd1df3e1b6a2df1,0x2f751dfd2fdc2df1,0xdf1b0c2e1b32e1bd,0x2e1bdd2df2e1b4d2,0xcfccf822df0e1b3b,0xac2dfa32dfff1dfc,0xdcf842dfb4f781df,0xe3b252df3b87fdcf,0x62df2e1bf52df1b1,0xafccf472df32e1b3,0xcf282dfb72dfccf0,0x1e3b2f1dfccfdcfc,0xc82df32e1bbb2e1b,0x2df3bf91dfdcfdcf,0xe1b7a2df1b1e3b79,0xb2e1df2e1bda2df2,0x3b0c2e1b32e1b1e3,0xe3b2e1b6d2df1b3b,0x1b1b0]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxHeartbeats 0 in
theorem stop_n_9 : 43 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w2,w3,w0,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 43) (nx := stop_x_9) (decHints stop_P 62 [0xf44fe3f52f52f43f,0x2f12f75f64f63f22,0x35f07f4af25f84f1,0xf55f17f13f97f54f,0x2f14f62f52ff3f52,0x52f94fb2f52f12f5,0xf23f52f72f52f53f,0x2fb5f12f12ff6f52,0xfa5f65f33fa01dfa,0x3f12f95f45ff1fc5,0x12f85f12f3af12fd,0x2f04fe7f801df]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17627216486823132943
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128089__k13

theorem PEqualNP.Outside.V_meta_128089__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17627216486823132943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17627216486823132943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128089__k13.upper, PEqualNP.Outside.V_meta_128089__k13.lower⟩

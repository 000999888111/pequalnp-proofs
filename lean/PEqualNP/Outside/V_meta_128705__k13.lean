import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128705__k13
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xcccc0000cccc0000,0x8888888888888888,0xaaaaaaaa00000000,0x7777777700000000,0x5555555500000000,0xa0a0a0a0a0a0a0a0,0xaaaaaaaa,0x2222222222222222,0x88888888aaaaaaaa,0xffffffffaaaaaaaa,0x7700770077007700,0xa0a0a0a0a0a0a0a,0xcccc0000cccc,0xffffffff88888888,0x3333333300000000,0xf0f00000f0f0],[0xf0f0f0f000000000,0x4444444444444444,0x3300ff003300ff00,0xf000f000f000f000,0x5050505050505050,0xcccccccc00000000,0x3333ffff00000000,0xaaaa0000aaaa0000,0xa0a0a0aaaaaaaaa,0x7070707070707070,0xeeeeaaaaeeeeaaaa,0x2222aaaa2222aaaa,0xf0f0f0f00000000,0xfafafafafafafafa,0xaa00aa00aa00aa00,0xeeeeeeeeeeeeeeee],[0xff88ff88ff88ff88,0xbbbbbbbbaaaaaaaa,0x88888888cccccccc,0x5f5f5f5f00000000,0xa0a0a0a0aaaaaaaa,0x3030f0f03030f0f0,0xfa00fa00fa00fa00,0x3333ffff2222aaaa,0xf8f8f8f8f8f8f8f8,0xf5f5f5f500000000,0x55ff55ff00000000,0xa0aaa0aaa0aaa0aa,0xf000f000ff00ff00,0xffffffffcccccccc,0xfcfcfcfcfcfcfcfc,0xffccff00ffccff00],[0xf5f50000f5f50000,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c,0xaaaa0000aaaa,0xf000f000f000f00,0xf0f0f0f0,0xcccccccc88888888,0x44444444cccccccc,0xf0f00000f0f0000,0x5555000055550000,0xeeeeaaaa00000000,0xfcfcf0f0fcfcf0f0,0x88880000aaaaaaaa,0x3333ffff00008888,0xbbbbffffaaaaaaaa,0xfafafafa00000000],[0x8888888800000000,0xbbbbbbbb00000000,0x3333000033330000,0xafafafaf00000000,0xcccccccc,0x5500550055005500,0xeeee0000eeee0000,0xccff00ff00000000,0x88ff88ff00000000,0xaaaaaaaa88888888,0xa2a2a2a2a2a2a2a2,0xafafafafaaaaaaaa,0xdddd0000dddd0000,0x80808080f0f0f0f0,0xcc00cc00cc00cc00,0xc0c0c0c0c0c0c0c0],[0xff005500ff005500,0xffffccccffffcccc,0x7777777722222222,0x88aa88aa88aa88aa,0xff00ff000f000f00,0xff00ff00,0xa0aaaaa0a0aaaaa,0xff00ff0000000000,0xcccc0000ffff0000,0xa0a0a0a0f0f0f0f0,0xffff000000000000,0x3300330033003300,0xff000000ff00,0xfcfcf0f000000000,0x7f007f000f000f00,0xf8f8f8f888888888],[0xa0acece0a0acece,0x8c8c8c8c8c8c8c8c,0xc8c8c8c8c8c8c8c8,0xcece0a0acece0a0a,0x50505050f0f0f0f0,0xaaa0aaa0aaa0aaa,0xfff0fff00000000,0x3333333322222222,0xf0fff0ff00000000,0x6666666666666666,0xaaaaaaaaa0a0a0a0,0xafaaafaaafaaafaa,0xfafafafaaaaaaaaa,0xc0c0c0c0cccccccc,0xf300f300f300f300,0xfffffffff0f0f0f0],[0x2a2a2a2a2a2a2a2a,0x3030303030303030,0xf000f000f000f0,0x8888cccc8888cccc,0xff00cc00ff00cc00,0xa8a8a0a0a8a8a0a0,0xc4c4c4c4cccccccc,0x55555555aaaaaaaa,0xaeaeaeaeaeaeaeae,0xf0f0f0f0a0a0a0a,0xffffffffcccc0000,0xeeeeeeee00000000,0xaaaaaaaa00aa00aa,0xaaaaaaaa0a0a0a0a,0xaaaaaaaa22222222,0xc4c4c4c4c4c4c4c4],[0x88cc88cc88cc88cc,0xcccc4444cccc4444,0xcccceeeecccceeee,0xccff0000ccff0000,0xff000000ff000000,0x808cccc0808cccc,0xa0a0a0a00000000,0x88aa00aa88aa00aa,0x7070707000000000,0xf7f7f7f7f0f0f0f0,0xf0f0f0f0a0a0a0a0,0xf888f888f888f888,0xff00ff00aa00aa00,0xffffffffaa00aa00,0xfafafafaf0f0f0f0,0xaaaaaaaaeeeeeeee],[0x5555ffff00000000,0xf3f3f3f300000000,0x30f030f030f030f0,0xeeee0000eeee,0xffffaaaaffffaaaa,0xfcfc0000fcfc0000,0xa000a00aaaaaaaa,0x2200aa00aaaaaaaa,0x7f007f005f005f00,0xa000a000aaaaaaaa,0xf5f5f5f5a0a0a0a0,0x8f8f8f8f88888888,0x80808080a0a0a0a,0xffff3333aaaa2222,0x2222aaaa00000000,0xeeee2222eeee2222],[0x88008800cccccccc,0x80808080a0a0a0a0,0x88008800ff00ff00,0x88888888f8f8f8f8,0xaaffaaff00000000,0xcccc0000eeeeaaaa,0xeeeeaaaacccc0000,0xaa00aa00ff00ff00,0xa0a0a0a000000000,0xddddddddcccccccc,0xc0ccc0ccc0ccc0cc,0xc0ccccc0c0ccccc,0x4444cccc4444cccc,0xf5f5f5f5f0f0f0f0,0xdddddddd00000000,0x2222222200000000],[0x3f3f3f3f00000000,0x8a8a8a8a8a8a8a8a,0xaa00aa00aa00aa,0xee00ee00ee00ee00,0x8888aaaa8888aaaa,0x5454545454545454,0x88880000aaaa2222,0x5454505054545050,0xeeeeaaaa,0xcccc8888cccc8888,0x8080808aaaaaaaa,0xa2a2a2a200000000,0xaeaeaeae00000000,0xaeaeaeae0c0c0c0c,0xffffffff3300ff00,0x5f5f5f5f0a0a0a0a],[0xa2a22222a2a22222,0xffff3333f0f03030,0x5a5a5a5a5a5a5a5a,0x7700770000000000,0xffffffff77007700,0x77007700ff00ff00,0x88888888ff88ff88,0xf8f8f8f800000000,0xcccc000088880000,0xaaaaaaaaaaaa,0x5555555550505050,0xcccccccccccc,0x22222222aaaaaaaa,0xaa00aa0000000000,0xffff0000cccc0000,0x55005500ff00ff00],[0xcfcf0000cfcf0000,0xeeeeeeeecccccccc,0xa8a8a8a8a8a8a8a8,0xb0b0b0b0b0b0b0b0,0xaa22aa22aa22aa22,0xcc00cc00cc00cc,0xe0e0e0e0e0e0e0e0,0xffccffccffccffcc,0xfcf0fcf0fcf0fcf0,0x505000005050,0xa0a00000a0a0,0xaaaa0a0aaaaa0a0a,0xaaaafafaaaaafafa,0xe0e00000e0e0,0xaa00ff00aa00ff00,0xbbbb0000bbbb0000],[0xffff4444ffff4444,0xddddccccddddcccc,0x1010f0f01010f0f0,0x5050f0f05050f0f0,0xfc00fc00fc00fc00,0xffff3300ffff3300,0xff000000ff0000,0x2020a0aaaaaaaaa,0xa0a0a0a2a2a2a2a,0xe0e0a0aeeeeaaaa,0x3300ff002200aa00,0xccff88ff88888888,0x5a5a5a5af0f0f0f0,0x88ff88ff88888888,0x7f7f7f7f0a0a0a0a,0xf7f7f7f7a0a0a0a0],[0x8fff8fff88888888,0xcccc4444cccc,0x2020202022222222,0x2a222a222a222a22,0x2a2a2a2a22222222,0x2f2f2f2f22222222,0x7755ff5500000000,0xbbaaffaa00000000,0x3333ffff3030f0f0,0x3b3b3b3b0a0a0a0a,0xdddd0000ffff0000,0x50505050fafafafa,0x5f555f5500000000,0x5f555f550f000f00,0x80808080cccccccc,0xdfdfdfdfcccccccc],[0x7272727272727272,0x7f777f770f000f00,0xbbbbbbbb88888888,0x8080808088888888,0x80808080aaaaaaaa,0x8088808880888088,0xaaaaaaaa88880000,0xcccc0000fcfcf0f0,0xcccc0000ffccff00,0xececa0a0ececa0a0,0xeeccaa00eeccaa00,0xf0f0f0f080808080,0xfcccf000fcccf000,0xfcfcf0f0cccc0000,0xe0e0a0a0e0e0a0a0,0xf7f70000f5f50000],[0x8f888f888f888f88,0xa0a0a0a0ecececec,0xdddd0000cccc0000,0xa0aaa0aa00000000,0xf500f500ff00ff00,0xafaaafaa00000000,0xafaaafaa0f000f00,0xccff00ff88aa00aa,0xeaeaeaea00000000,0xf4f4f4f444444444,0xf555f55500000000,0xfaaafaaa00000000,0xfafafafa50505050,0xd8d8d8d8d8d8d8d8,0xdcdc5050dcdc5050,0xfafaaaaafafaaaaa],[0xaaaaaa00aaaaaa,0xcccccc00cccccc,0xffffff00000000,0xc0c0c0ccccccccc,0xccc0ccc0ccc0ccc,0xf0fffff00000000,0x55550000ffff0000,0x4c4c4c4c4c4c4c4c,0xaaaaffff00000000,0xbbaaffaabbaaffaa,0x44444444eeeeeeee,0x44cc44cc44cc44cc,0x7575757530303030,0xccffccff00000000,0x7575757500000000,0x88880000aaaa0000],[0x88aa88aa00000000,0xcccccccc44444444,0xffff0000aaaa0000,0xaaaa000000000000,0xfcfcfcfc00000000,0xffffaaaaaaaaaaaa,0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa,0xbb00bb00bb00bb00,0xdddd555500000000,0xdddd5555cccc0000,0xeaeaeaeaeaeaeaea,0xfaaafaaafaaafaaa,0xff00ff0033003300,0x3232323232323232,0xf2f2f2f2f2f2f2f2],[0xecececececececec,0xee00ee00ee00ee,0xa0f0a0f0a0f0a0f0,0xcc44cc44cc44cc44,0xf050f050f050f050,0xf0c0f0c0f0c0f0c0,0xcceecceecceeccee,0xddccddccddccddcc,0xffaaffaaffaaffaa,0xaaaa5050aaaa5050,0x3300cc003300cc00,0x7700440077004400,0x2222323222223232,0x3300f3003300f300,0x8888c8c88888c8c8,0xaa00fa00aa00fa00],[0xcccc4c4ccccc4c4c,0xff005f00ff005f00,0xff00cf00ff00cf00,0xccccececccccecec,0x3300110033001100,0x3333cccc3333cccc,0x4040f0f04040f0f0,0x5555aaaa5555aaaa,0x7700550077005500,0x7777444477774444,0x8080f0f08080f0f0,0xaaaaf0f0aaaaf0f0,0xcc004400cc004400,0xeeee0e0eeeee0e0e,0xff004400ff004400,0xffffe0e0ffffe0e0],[0x303000003030,0xc0c00000c0c0,0xcccc0c0ccccc0c0c,0xccccfcfcccccfcfc,0x7777000077770000,0xa0a0f0f0a0a0f0f0,0xaaaa8888aaaa8888,0xc0c0f0f0c0c0f0f0,0xffff8888ffff8888,0x300ff000300ff00,0xfffcff00fffcff00,0xfc00fc00fc00fc,0xf0f0f000f0f0f00,0x3333330033333300,0x5555550055555500,0xffcc0000ffcc0000],[0xffffff00ffffff00,0x3333777700000000,0x57775fff00000000,0x7f087f080f080f08,0xf7fff7ffa0aaa0aa,0xc4c40000cccc,0x80888880a0aaaaa,0x8088888aaaaaaaa,0x808cccc0000cccc,0xa0acece0000cccc,0xf5f5313100000000,0xffffffff0a0acece,0xa0affff0808cccc,0xcff0cff08aa08aa,0xf0f03030a0a0202,0x2a2a2a2a0a0a0a0a],[0x3131f5f53030f0f0,0xaaaaaaaa2200aa00,0xb0b0f0f0a0a0a0a0,0x54545050fcfcf0f0,0x5555111150501010,0xf5f53131f0f03030,0x57575f5f00000000,0xdededededededede,0xdfdf0000cccc0000,0x5f5f5f5f4c4c0000,0x6060606060606060,0x66666666cccccccc,0x7373ffff50505050,0x7777777777007700,0x77777777ff00ff00,0x88888888f0f0f0f0],[0xa2a2a2a2a0a0a0a0,0xf777f777f000f000,0xf800f800ff00ff00,0x7777ffff00000000,0x7f777f7700000000,0x7f7f7f7f00000000,0x88880000a8a8a0a0,0x88880000aa88aa00,0xf7f7f7f700000000,0xf800f800fa00fa00,0xa0a00000a2a22222,0xa2a22222a0a00000,0xa888a000a888a000,0xa8a8a0a000000000,0xa8a8a0a088880000,0xa8a8a0a0fcfcf0f0],[0xaaaa2222a0a02020,0xc4c40000cccc0000,0xcece0a0acccc0000,0xababafaf00000000,0xafafafaf8c8c0000,0xb3b3ffffa0a0a0a0,0xececa0a000000000,0xeeccaa0000000000,0xeeeeaaaa0e0e0a0a,0xfcccf00000000000,0xfcfcf0f054545050,0xfcfcf0f0a8a8a0a0,0xeeee222200000000,0xf7f73333f5f50000,0xf888f888ff88ff88,0xfa00fa00feccfecc],[0xf4f40000f5f50000,0xcccc00008888,0xcccc0c0ccccc,0xeeeeeeeeeeee,0xaaaaaa00000000,0x707070700000000,0xa0a0a0acececece,0xa0aaaaa00000000,0xaaa0aaa00000000,0xb0b0b0b0a0a0a0a,0xc0c0c0caeaeaeae,0xe0e0e0eeeeeeeee,0xe0eeeee0e0eeeee,0xf0fffff0a0aaaaa,0xf0fffff0c0ccccc,0x1111555500000000],[0x2a2a2a2a00000000,0xd5d50000d5d50000,0xc0c00000f0f0f0f0,0x3737373700000000,0x3b3b3b3b00000000,0x3f333f3300000000,0x3f3f3f3f2a2a2a2a,0x44444444f4f4f4f4,0x44444444ff44ff44,0x4444cccccccccccc,0x44cc44cc00000000,0x44cc44cccccccccc,0x4e4e4e4e4e4e4e4e,0x4f444f444f444f44,0x4f4f4f4f44444444,0x50505050dcdcdcdc],[0x54545454fcfcfcfc,0x7700770033003300,0xaaaaaaaacccccccc,0xf5f50000f0f00000,0x5555555544440000,0x5555ffff4444cccc,0x5757575700000000,0x5d5d5d5d00000000,0x5d5d5d5d0c0c0c0c,0x5f5f5f5f4c4c4c4c,0x7070707050505050,0x7373737300000000,0x7373737350505050,0x7733773300000000,0x7755775500000000,0x7755775533003300],[0x7777000055550000,0x7777333300000000,0x7777333355550000,0x7777555500000000,0x7777777770707070,0x8888888800880088,0x8888888808080808,0x8888888880808080,0xf8f8f8f8fafafafa,0x8888cccc0000cccc,0x88cc88cc00cc00cc,0x8a8a8a8a00000000,0x8c8c8c8c0c0c0c0c,0xa0a00000aaaaaaaa,0xa222a222a222a222,0xa2a2a2a222222222],[0xa8a8a8a800000000,0xa8a8a8a8fcfcfcfc,0xaa000000aaaaaaaa,0xaa222222aa222222,0xaaaa000088880000,0xaaaa222222222222,0xc8c8c8c8c0c0c0c0,0xeeee0000cccc0000,0xf5f50000ffff0000,0xcececececccccccc,0xaaaaffff8888cccc,0xabababab00000000,0xafafafaf8c8c8c8c,0xb3b3b3b300000000,0xb3b3b3b3a0a0a0a0,0xbabababa00000000],[0xbabababa30303030,0xbb33bb3300000000,0xbbaabbaa00000000,0xbbaabbaa33003300,0xbbbb333300000000,0xbbbb3333aaaa0000,0xbbbbaaaa00000000,0xbbbbbbbbb0b0b0b0,0xc0c0c0c0eaeaeaea,0xc8c8c8c8fafafafa,0xddcc5500ddcc5500,0xcccc888888888888,0xd5d5d5d500000000,0xd5d5d5d5c0c0c0c0,0xe0e0e0e0eeeeeeee,0xe4e4e4e4e4e4e4e4],[0xeaeaeaeac0c0c0c0,0xf0f00000fafaaaaa,0xf2f22222f2f22222,0xf2f2f2f222222222,0xf333f33300000000,0xf3f3333300000000,0xf3f33333f0f00000,0xf3f3f3f3a2a2a2a2,0xf444f444f444f444,0xf555f555f000f000,0xf5f5555500000000,0xf5f55555f0f00000,0xf5f5f5f5c4c4c4c4,0xfaaafaaaf000f000,0xfafaaaaa00000000,0xfafaaaaaf0f00000],[0xfafafafa32323232,0xfafafafac8c8c8c8,0xff33333300000000,0xff55555500000000,0xff555555ff000000,0xffaaaaaa00000000,0xffaaaaaaff000000,0xffff222222222222,0xb0b0b0b0a0a0a0a0,0xbbbb0000aaaa0000,0x4444444400000000,0xf4f4f4f4f4f4f4f4,0xffffffff44444444,0xaaaa0000ffff0000,0x5555555544444444,0xaaaaaaaa0000aaaa],[0xaaaaaaaaffffaaaa,0xbabababababababa,0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xcccccccc0000cccc,0xcccccccc00cc00cc,0xcccccccc0c0c0c0c,0xccccccccc0c0c0c0,0xccccffff00000000,0xcfcfcfcf00000000,0xeeeeeeeeaaaaaaaa,0xffaaaaaaffaaaaaa,0xffff0000f0f00000,0xffff0000]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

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
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,0x10]
def n0_QM : List Nat := [1,2,4,0x20,0x40,0x80]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 0x41 0xfff n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[3,0,6,13,8,7,9,2,12,5,1,4,11]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n0_d2_0 := decStates n0_I wBank 10 8 [0x9f0d1c070280592,0x59a62cd21c0f8025,0x1401a9f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
def n0_x2 := toC16 n0_d2
set_option maxHeartbeats 0 in
theorem n0_len2 : 8 = n0_d2.length := by decide +kernel
def n0_d3_0 := decStates n0_I wBank 10 7 [0x478e23c071e058f,0x74783e3c051e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3_0 : LevelN true n0_T 3 n0_d3_0 := levelStep_fast (nl := 8) (nx := n0_x2) (decHints n0_P 10 [0x7806504321]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_d3 : List (List Nat) := n0_d3_0
theorem n0_l3 : LevelN true n0_T 3 n0_d3 := n0_l3_0
def n0_x3 := toC16 n0_d3
set_option maxHeartbeats 0 in
theorem n0_len3 : 7 = n0_d3.length := by decide +kernel
def n0_d4_0 := decStates n0_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l4_0 : LevelN true n0_T 4 n0_d4_0 := levelStep_fast (nl := 7) (nx := n0_x3) (decHints n0_P 12 [0x7531b6120b4a90]) n0_cfg n0_l3 n0_len3 rfl (by decide +kernel)
def n0_d4 : List (List Nat) := n0_d4_0
theorem n0_l4 : LevelN true n0_T 4 n0_d4 := n0_l4_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 5 := lowSearch n0_B n0_l4 (by decide +kernel)

def n1_T : Nat := 0x2e2e2e2e2e2e2e2e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,0x20]
def n1_QM : List Nat := [1,0x10,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 3 := lowSearch n1_B n1_l2 (by decide +kernel)

def n2_T : Nat := 0x8e8e8e8e8e8e8e8e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x80]
def n2_QM : List Nat := [1,0x10,0x20,0x40]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0xacacacacacacacac
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20,0x80]
def n3_QM : List Nat := [1,2,0x10,0x40]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d2_0 := decStates n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 := lowSearch n3_B n3_l2 (by decide +kernel)

def n4_T : Nat := 0x188018801880188
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x80,0x100]
def n4_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n4_d5_0 := decStates n4_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l5_0 : LevelN true n4_T 5 n4_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0xcfe0]) n4_cfg (LevelN_nil true n4_T 4) rfl rfl (by decide +kernel)
def n4_d5 : List (List Nat) := n4_d5_0
theorem n4_l5 : LevelN true n4_T 5 n4_d5 := n4_l5_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 6 := lowSearch n4_B n4_l5 (by decide +kernel)

def n5_T : Nat := 0x2ce02ce02ce02ce
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n1_B n1_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x40,0x80,0x200]
def n5_QM : List Nat := [1,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n5_d3_0 := decStates n5_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 1 [0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n7_T : Nat := 0x380038003800380
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [0x80,0x100,0x200]
def n7_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 8191 3 13 8192 0x4002001 0x7fffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n7_d5_0 := decStates n7_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5_0 : LevelN true n7_T 5 n7_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0xcfe0]) n7_cfg (LevelN_nil true n7_T 4) rfl rfl (by decide +kernel)
def n7_d5 : List (List Nat) := n7_d5_0
theorem n7_l5 : LevelN true n7_T 5 n7_d5 := n7_l5_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 6 := lowSearch n7_B n7_l5 (by decide +kernel)

def n8_T : Nat := 0x8a808a808a808a8
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,0x20,0x80,0x800]
def n8_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x8b808b808b808b8
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n9_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n9_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[3,0,1,2]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 10 2 [0x4787217]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxHeartbeats 0 in
theorem n9_len3 : 2 = n9_d3.length := by decide +kernel
def n9_d4_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 2) (nx := n9_x3) (decHints n9_P 4 [0x3210]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0xaee0aee0aee0aee
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800]
def n10_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n12_T : Nat := 0x88a088a088a088a0
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [0x20,0x80,0x800,0x8000]
def n12_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0x88b088b088b088b0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n13_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n13_B n1_B n1_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [0x10,0x20,0x80,0x800,0x8000]
def n13_QM : List Nat := [1,2,4,8,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[3,0,1,2]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 2 [0x478721b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 2 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 2) (nx := n13_x3) (decHints n13_P 4 [0x3210]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 := lowSearch n13_B n13_l4 (by decide +kernel)

def n14_T : Nat := 0x88e088e088e088e0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 2) n14_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n14_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n14_B n2_B n2_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[0]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [0x20,0x40,0x80,0x800,0x8000]
def n14_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[2,0,1,4,3,10,7,8,9,5,6]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d2_0 := decStates n14_I wBank 10 1 [0x3507222]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
def n14_d3_0 := decStates n14_I wBank 10 4 [0x1b07872231c8b223,0x6a0f124]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 := levelStep_fast (nl := 1) (nx := n14_x2) (decHints n14_P 2 [0x43]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxHeartbeats 0 in
theorem n14_len3 : 4 = n14_d3.length := by decide +kernel
def n14_d4_0 := decStates n14_I wBank 10 4 [0x7c011f1c86cb21f,0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 4) (nx := n14_x3) (decHints n14_P 13 [0x3801674300451]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 4) (nx := n14_x4) (decHints n14_P 24 [0x1010242a20202119,0x31e01615]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n16_T : Nat := 0x8ad08ad08ad08ad0
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0x3333333333333333,5,[3,0,2],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n16_B n0_B n0_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [0x10,0x40,0x80,0x200,0x800,0x8000]
def n16_QM : List Nat := [1,2,4,8,0x20,0x100,0x400,0x1000,0x2000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d5_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0xafe0]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 := lowSearch n16_B n16_l5 (by decide +kernel)

def n17_T : Nat := 0x8aea8aea8aea8aea
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n17_B n2_B n2_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,5,6,7,9,11,15],[0,2,4,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x8000]
def n17_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0,1,8,11,6,7,4,5,3,9,10,2,12,14,15,13]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 10 15 [0x2486d411716cd525,0xd9003a050b83236,0x2cc5cd61b50c7542,0xe8402ea28da8836,0x51c7546]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxHeartbeats 0 in
theorem n17_len3 : 15 = n17_d3.length := by decide +kernel
def n17_d4_0 := decStates n17_I wBank 10 12 [0x47c071f3547cb21f,0x23e228f8223e2d,0x7c1f1f1387c1e1f,0x1ae3ea4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 15) (nx := n17_x3) (decHints n17_P 22 [0x4b605043b113022b,0x1b0ba09807]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxHeartbeats 0 in
theorem n17_len4 : 12 = n17_d4.length := by decide +kernel
def n17_d5_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 := levelStep_fast (nl := 12) (nx := n17_x4) (decHints n17_P 18 [0xb93e041321e078a5,0x3e060b1]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 := lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0xa8eca8eca8eca8ec
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 := lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0xaac8aac8aac8aac8
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n19_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0xacfcacfcacfcacfc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n21_B n3_B n3_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 1 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xaefeaefeaefeaefe
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,0x100,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 0 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0xeee2eee2eee2eee2
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xff00ff00ff00ff,3,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n23_B n3_B n3_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[2]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n23_QM : List Nat := [1,4,8,0x10,0x100,0x1000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 1 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x3808000038080
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,16,24),(4,0,16)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xff00ff00ff00ff,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n24_B n7_B n7_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[],[1]],[7,15,16,17],[0,1,2,3,4,5,6,8,9,10,11,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [0x80,0x8000,0x10000,0x20000]
def n24_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 268435455 4 28 268435456 0x1000000100000010000001 0xffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n24_d6_0 := decStates n24_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l6_0 : LevelN true n24_T 6 n24_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x22fe0]) n24_cfg (LevelN_nil true n24_T 5) rfl rfl (by decide +kernel)
def n24_d6 : List (List Nat) := n24_d6_0
theorem n24_l6 : LevelN true n24_T 6 n24_d6 := n24_l6_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 7 := lowSearch n24_B n24_l6 (by decide +kernel)

def n25_T : Nat := 0x808b8000808b80
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff00,4,[4,2,1,0],true),(0xffff0000ffff,5,[0,1,3,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n25_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n25_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 8) n25_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n25_B n13_B n13_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,2,3)]),(3,[(2,2,3)]),(0,[(0,0,1)]),(3,[(0,0,1)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[7,8,9,11,15,23],[0,1,2,3,4,5,6,10,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x80,0x100,0x200,0x800,0x8000,0x800000]
def n25_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 8 8 67108863 6 26 67108864 0x400000100000040000010000004000001 0xfffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0,3,2,1,9,8,10,11,13,4,7,14,12,5,6]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n25_d3_0 := decStates n25_I wBank 10 3 [0x3801170c8490b843,0xd8004b02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxHeartbeats 0 in
theorem n25_len3 : 3 = n25_d3.length := by decide +kernel
def n25_d4_0 := decStates n25_I wBank 10 7 [0x1c4e1708e008b84e,0x76008645c04c5c2,0x6c0ec4e004b849]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 3) (nx := n25_x3) (decHints n25_P 7 [0x6465544]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxHeartbeats 0 in
theorem n25_len4 : 7 = n25_d4.length := by decide +kernel
def n25_d5_0 := decStates n25_I wBank 10 7 [0x7c1a0fc321f8b82f,0x31f89c3f13c7e008,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 := levelStep_fast (nl := 7) (nx := n25_x4) (decHints n25_P 28 [0x3002b72624299521,0x641b0b83b5aa3387]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxHeartbeats 0 in
theorem n25_len5 : 7 = n25_d5.length := by decide +kernel
def n25_d6_0 := decStates n25_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6_0 : LevelN true n25_T 6 n25_d6_0 := levelStep_fast (nl := 7) (nx := n25_x5) (decHints n25_P 26 [0x3132383431bde070,0x25123e16220b31]) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_d6 : List (List Nat) := n25_d6_0
theorem n25_l6 : LevelN true n25_T 6 n25_d6 := n25_l6_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 7 := lowSearch n25_B n25_l6 (by decide +kernel)

def n26_T : Nat := 0x2cefefe02cefefe
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true),(0x5555555555555555,4,[1,2,3,4],false),(0x33003300330033,3,[0,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n26_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n5_B n5_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,22,23,25],[0,8,16,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x2000000]
def n26_QM : List Nat := [1,0x100,0x10000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[2,0,1,3]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n26_d5_0 := decStates n26_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 7 [0x32e02121]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 := lowSearch n26_B n26_l5 (by decide +kernel)

def n27_T : Nat := 0x808088aa808088aa
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,19,23),(3,1,9),(4,1,17)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,5,7,11,15,23,31],[0,2,4,6,8,9,10,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,0x20,0x80,0x800,0x8000,0x800000,0x80000000]
def n27_QM : List Nat := [1,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n27_d4_0 := decStates n27_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 := lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0x8088b3008088b300
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,0,8),(4,3,19)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,6,[0,4,1,3],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n28_B n7_B n7_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[8,9,12,13,15,19,23,31],[0,1,2,3,4,5,6,7,10,11,14,16,17,18,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [0x100,0x200,0x1000,0x2000,0x8000,0x80000,0x800000,0x80000000]
def n28_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d6_0 := decStates n28_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0x1efe0]) n28_cfg (LevelN_nil true n28_T 5) rfl rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 := lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x8888e0a08888e0a0
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,3,19)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n29_B n14_B n14_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[5,7,13,14,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,11,12,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [0x20,0x80,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n29_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d6_0 := decStates n29_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0x20fe0]) n29_cfg (LevelN_nil true n29_T 5) rfl rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n30_T : Nat := 0x88a0eca088a0eca0
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,10,26)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n30_B n17_B n17_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[5,7,10,11,13,14,15,21,23,27,31],[0,1,2,3,4,6,8,9,12,16,17,18,19,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [0x20,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x800000,0x8000000,0x80000000]
def n30_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d6_0 := decStates n30_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 2 [0x1cfe0]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 := lowSearch n30_B n30_l6 (by decide +kernel)

def n31_T : Nat := 0x88aae0a088aae0a0
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,1,5),(3,6,14),(4,1,17)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x3333333333333333,4,[0,2,4,3],false),(0x2222222222222222,3,[2,4,3],false),(0xaa00aa00aa00aa00,3,[1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n31_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 8) n31_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 2) n31_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 10) n31_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n31_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 9) n31_B n3_B n3_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(2,2,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,0,3)]),(1,[(2,2,3),(0,0,3)]),(1,[(2,2,3),(2,0,3)]),(1,[(2,0,3),(2,1,4),(2,2,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(1,0,3)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(2,1,3),(3,1,3)]),(6,[]),(1,[(2,1,3)]),(0,[(1,1,3),(0,2,4)]),(1,[(0,1,3)]),(0,[(0,1,3),(2,2,4)]),(1,[(0,1,3),(2,2,4)]),(7,[]),(0,[(3,0,3),(2,2,4)]),(0,[(3,0,3),(2,1,4)]),(0,[(3,0,3),(1,1,4)]),(1,[(2,0,3)]),(0,[(2,0,3),(2,2,4)]),(1,[(2,0,3),(2,1,4)]),(0,[(2,0,3),(2,1,4)]),(0,[(2,0,3),(1,1,4)]),(1,[(0,0,3)]),(1,[(0,0,3),(2,2,4)]),(0,[(3,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(0,3,4)]),(0,[(1,0,1),(0,2,4)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(0,[(0,0,1),(2,3,4)]),(0,[(0,0,1),(1,3,4)]),(0,[(0,0,1),(2,2,4)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[5,7,13,14,15,17,19,21,23,27,31],[0,1,2,3,4,6,8,9,10,11,12,16,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x20,0x80,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def n31_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 47 47 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[17,14,0,1,15,19,2,25,5,49,9,10,3,4,16,48],[6,53,29,47,11,13,12,34,51,52,50,56,66,54,68,84],[57,76,67,79,63,65,58,59,71,74,89,75,7,78,72,86],[95,99,55,61,62,64,60,70,22,83,43,88,91,94,93,42],[77,69,73,31,39,92,96,23,35,46,90,87,85,98,40,80],[81,82,97,20,36,38,8,18,24,44,27,26,32,41,30,21],[45,33,28,103,37,101,104,102,100]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d3_0 := decStates n31_I wBank 10 3 [0x16355286aa481e4a,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 3 = n31_d3.length := by decide +kernel
def n31_d4_0 := decStates n31_I wBank 10 53 [0x3cda3502e079b26a,0x1a81703c333502e0,0x81e199a4db03c33,0xccd22801e1998c8,0x33700f0ccd44101e,0x24c966e8ec933749,0x681e535300f2c81e,0x280f298240794d4,0x18e6079654e03cb2,0x1a8de03ca6a781e5,0x49be0792c9405c0f,0x14d5003cb24081e5,0x3ca62301e4b2cc0f,0x1e535440f298a00,0xf25aa40794c74,0x104079655303cb27,0x6c46388967081e59,0x4122a8a0aa154e21,0x571f2ac3b5547a28,0x11e8a205155581ba,0x258e8009555a1dab,0x15450570aaad82e,0x5747628102551d00,0x40822aabe3b5786e,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 3) (nx := n31_x3) (decHints n31_P 10 [0xb9994b4b8bb1f28b,4]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 53 = n31_d4.length := by decide +kernel
def n31_d5_0 := decStates n31_I wBank 10 58 [0x6c0f364b607ac05b,0x4b6078664b03cda2,0x665e0e4332f01e19,0x332b90219974170,0x1eb096c820ccba28,0x442030ba078185b0,0x703cb6498fc9317,0x60881e5b1080f2d8,0x4b0040f2d8720796,0x72d82e0796c1703c,0x796cdc03cb66d81,0x303cb6b101e5b000,0x4a01e5b07c0f2dac,0x10dc251d8a20796c,0x5ce32d822211741,0x75641f8143738c76,0x4731e9683f144012,0x1405cbc6f0dd651d,0x559c766f8fd661f9,0x35876408f451000b,0x5c461f88c2f2cc6e,0x3f3807e3a0dc501,0xe11e9043d5a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 53) (nx := n31_x4) (decHints n31_P 238 [0xf660f50f8ba9b0d6,0xddb6b5b9224bab70,0x63c2d1d1dfb2ceb1,0xddb5d80f1924d93d,0xcbb6b6d3b0eb35d6,0x1171490f7d51c1f4,0x7c6c1b5c90f1520c,0xf0b8d65bac69c8c8,0x1c0b5b5ba98b4ba0,0xb6adbc9d2cfb25b9,0xdb0f0ccc6bd62b25,0x55226eca1c5cdc6c,0xdc0f05505dd0d1f0,0xf225b2fcbdc0f0e,0xfe0f007fd0d0fd,0xfe1ff0f208de0f0,0xf447001f3110ffc0,0x2f441e744229cf1,0x3b227c11f21c4dac,0xc12f80f020f4ced1,0x17140c21f1517143,0x241f31f17cd22f15,0x2f61f30fdc31f51f,0x2f120f13b110f3d3,0xb1152f371f6c0ec4,0x8c72f172d62f1113]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 58 = n31_d5.length := by decide +kernel
def n31_d6_0 := decStates n31_I wBank 10 13 [0x7e078ec0c1f8663f,0x11f8223f1087e038,0x7e0b8fc011f87,0x511f9283f07c7e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 58) (nx := n31_x5) (decHints n31_P 421 [0xf02c182f10c086b,0x7b7d3337b7ba22a2,0x57b7beb446bab46d,0x50407b7bfbdbaaa5,0x81f3309b229b1b0,0xbcc00081f05550bb,0x70f5c60f4bcd9bc9,0x9dec1c2221e63d8b,0xcfbdb0d7c3c1e6ad,0x1e69cbc6cdc3e6a,0x515153315221110,0x419d92f511515041,0xb12222b2bbb111f1,0xb8c11b03b331a0f2,0x9c2bcc01013b2b2,0x2f0733091f220001,0x1f8c070040010f0a,0xd041b2f140ab4ad9,0x4401f0b42220b0b4,0x440b0b8400f74333,0x2200010ac0b77eb4,0xf061ffd03330040f,0xcfd040f1e04ed0c2,0x880110a6b1c40f04,0xcb33cb51f841f222,0x5cbcb46bfc4880b4,0x540cbcb7c3c8885,0xb02221b1b9b05505,0xb02ddd03330050f1,0x1b0030f0dd01b1b2,0xf1151711000104dc,0x13b0f71122125da1,0xbd8d1171f21f1133,0x7740b44fc4eca1f1,0x372ab2ab0dab1010,0x13b411f0f14c4a34,0x2bb6cbb12b1030f0,0x9b31313d2f13b2bb,0]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
def n31_x6 := toC16 n31_d6
set_option maxHeartbeats 0 in
theorem n31_len6 : 13 = n31_d6.length := by decide +kernel
def n31_d7_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7_0 : LevelN true n31_T 7 n31_d7_0 := levelStep_fast (nl := 13) (nx := n31_x6) (decHints n31_P 26 [0x7d1e31e2ebfb5c2c,0xcc0c3e31e26b8bbc,0x1e3295e2db4b]) n31_cfg n31_l6 n31_len6 rfl (by decide +kernel)
def n31_d7 : List (List Nat) := n31_d7_0
theorem n31_l7 : LevelN true n31_T 7 n31_d7 := n31_l7_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 := lowSearch n31_B n31_l7 (by decide +kernel)

def n32_T : Nat := 0xa8abec00a8abec00
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,0,16)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := [(0x5555555555555555,6,[3,1,2,4],false),(0xf0f0f0f0f0f0f0f,6,[1,0,4,3],false),(0x3333333333333333,5,[0,2,4,3],false),(0x2222222222222222,3,[2,4,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,3,1,4],false),(0x3333000033330000,3,[3,2,0],true),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf0f00000f0f0000,3,[3,1,0],true),(0x505050505050505,5,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n32_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 1) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n32_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n32_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n32_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 16) n32_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n32_B n0_B n0_L (by decide +kernel)
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(0,2,3)]),(0,[(3,0,3)]),(1,[(2,2,3)]),(2,[(2,2,3)]),(8,[]),(0,[(1,0,3)]),(9,[]),(9,[(0,0,2)]),(9,[(0,0,2),(1,1,3)]),(9,[(2,0,1)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[10,11,13,14,15,16,17,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,12,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n32_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x1000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 18 18 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[6,2,4,1,0,5,14,3,7,19,21,11,22,20,18,8],[12,9,26,25,32,33,24,23,16,17,15,10,29,28,27,13],[30,31]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n32_d4_0 := decStates n32_I wBank 10 5 [0x4ce42d4b4172d253,0x923a05c595a82e2,0x1ca17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 6 [0x1e022db2]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxHeartbeats 0 in
theorem n32_len4 : 5 = n32_d4.length := by decide +kernel
def n32_d5_0 := decStates n32_I wBank 10 16 [0x6c2e398b6172d65b,0x16d1e85c2d9656c1,0x317adc3e0b8b52d,0x75bc7e3a0fc831f9,0x254b6171c85b3945,0x85c592102e2d85c,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 := levelStep_fast (nl := 5) (nx := n32_x4) (decHints n32_P 72 [0x13377500b122eb13,0x73e63e02e201b021,0x1a010b0220059722,0x3fb23193e01b2000,0x33027022123b2b21,0x110a]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxHeartbeats 0 in
theorem n32_len5 : 16 = n32_d5.length := by decide +kernel
def n32_d6_0 := decStates n32_I wBank 10 9 [0x7e2d8fce61f8b83f,0x11f9ae3f2107e210,0x170ed701f8a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6_0 : LevelN true n32_T 6 n32_d6_0 := levelStep_fast (nl := 16) (nx := n32_x5) (decHints n32_P 242 [0x4b0355310014074,0x21477408005b5b3e,0x96b6b4b800355312,0x12477408080b0b0c,0xb7b201c022113553,0x21112111a21128,0xe102023553104704,0x214b9b7474110122,0x7480088800535321,0x1153532122e174,0x2e1ab2174042002c,0xc0118003c5353010,0x1013e0bb07404044,0x5353035b81b0010,0x111611000800082b,0x1a2e13335e6cb2e6,0x56c53b55c111ab1,0x9009b5]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_d6 : List (List Nat) := n32_d6_0
theorem n32_l6 : LevelN true n32_T 6 n32_d6 := n32_l6_0
def n32_x6 := toC16 n32_d6
set_option maxHeartbeats 0 in
theorem n32_len6 : 9 = n32_d6.length := by decide +kernel
def n32_d7_0 := decStates n32_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l7_0 : LevelN true n32_T 7 n32_d7_0 := levelStep_fast (nl := 9) (nx := n32_x6) (decHints n32_P 22 [0x2b1cb13337b33de4,0x93b8b1b5e3a1bb1]) n32_cfg n32_l6 n32_len6 rfl (by decide +kernel)
def n32_d7 : List (List Nat) := n32_d7_0
theorem n32_l7 : LevelN true n32_T 7 n32_d7 := n32_l7_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 8 := lowSearch n32_B n32_l7 (by decide +kernel)

def n33_T : Nat := 0xaac8f3c0aac8f3c0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0x5555555555555555,5,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,4,3,1],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0x555500005555,3,[2,3,1],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0xa0a0a0a0a0a0a0a,3,[4,3,1],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n33_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 10) n33_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n33_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 20) n33_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n3_B n3_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[6,7,8,9,12,13,14,15,19,22,23,25,27,29,31],[0,1,2,3,4,5,10,11,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x40,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n33_QM : List Nat := [1,2,4,8,0x10,0x20,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,1,2,5,3,4,6,8,7]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 10 2 [0x391f0643b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 16 [0x4554360022333211]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 2 = n33_d5.length := by decide +kernel
def n33_d6_0 := decStates n33_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := levelStep_fast (nl := 2) (nx := n33_x5) (decHints n33_P 19 [0x25241e2181e17ee0,0x25245e1]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 := lowSearch n33_B n33_l6 (by decide +kernel)

def n34_T : Nat := 0xf4c47000a0a22022
def n34_R : List Nat := [0,1,2,3,4,5]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,1,9),(4,7,23),(5,1,33)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xff00ff00ff00ff00,8,[2,4,5,1,0],false),(0xffff0000ffff0000,8,[2,1,3,5,0],false),(0xffff0000ffff,7,[2,3,5,0,1],false),(0xcccccccccccccccc,7,[4,2,5,3,0],false),(0xf0f0f0f0f0f0f0f0,7,[4,5,3,0,1],false),(0xf0000000f0000,5,[1,5,0],false),(0x333300003333,5,[2,3,0,5],false),(0xcc00cc0000000000,4,[2,4,0],false),(0xf0f00000f0f0,5,[3,5,0,1],false),(0xffffffff00000000,7,[2,4,3,1,0],false),(0xf0f00000f0f0000,6,[1,5,3,0],false),(0x303000003030,3,[3,0,5],false),(0x222200002222,3,[5,3,2],true),(0xff000000ff0000,6,[1,2,0,5],false),(0xaa000000aa0000,3,[5,1,2],true),(0xff00ff0000000000,6,[2,4,1,0],false),(0xaaaaaaaa,4,[1,3,4,2],true),(0xc0c0c0c0c0c0c0c0,4,[4,5,3,0],false),(0xcc00cc00cc00cc00,6,[4,2,5,0],false),(0x3333000033330000,5,[2,3,0,5],false),(0xf0f0f0f0f0f0f0f,7,[4,5,1,3,0],false),(0xffffffff,5,[0,2,4,3,1],false),(0xcc000000cc0000,3,[2,5,0],false),(0xaaaaaaaaaaaaaaaa,6,[5,1,3,4,2],true),(0xa0a0a0a000000000,3,[4,3,1],false),(0xa000a000a000a0,3,[5,1,4],true),(0xffff000000000000,4,[2,1,3,0],false),(0x2222000022220000,3,[5,3,2],true),(0xf000f000f000f0,5,[4,1,0,5],false),(0xff00ff00ff00ff,7,[4,1,2,0,5],false),(0xcc000000cc000000,3,[2,5,0],false),(0xc000c000c000c000,3,[4,5,0],false),(0xf000f000f000f,6,[4,5,1,0],false),(0x3030000030300000,3,[3,0,5],false),(0xff000000ff00,4,[2,5,0,1],false),(0xf0f00000f0f00000,4,[0,5,1,3],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 8) n34_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 42) n34_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 32) n34_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 40) n34_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 6) n34_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 10) n34_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 16) n34_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 18) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 37) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 5) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 48) n34_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 17) n34_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 4) n34_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 26) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 14) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 20) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 20) n34_B n23_B n23_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,0,1)]),(11,[]),(12,[]),(10,[(0,1,3)]),(5,[(0,0,2)]),(13,[(0,2,3)]),(13,[(0,0,2)]),(1,[(0,3,4)]),(1,[(2,3,4)]),(10,[(2,1,3)]),(14,[]),(15,[]),(16,[]),(1,[(3,1,3)]),(17,[]),(10,[(3,0,1)]),(18,[]),(19,[]),(6,[(2,2,3)]),(1,[(3,1,3),(2,4,5)]),(20,[(2,1,2),(2,4,5)]),(21,[]),(22,[]),(10,[(3,0,1),(1,3,4)]),(1,[(3,1,3),(1,4,5)]),(23,[]),(10,[(2,0,1)]),(13,[(2,0,3)]),(24,[]),(2,[(0,2,3)]),(10,[(2,0,1),(2,3,4)]),(2,[(2,3,4)]),(25,[]),(26,[]),(2,[(3,2,3)]),(10,[(3,1,3)]),(13,[(2,2,3)]),(1,[(3,3,4)]),(15,[(3,1,3)]),(10,[(1,1,3)]),(1,[(1,3,4)]),(15,[(1,1,3)]),(10,[(1,1,3),(0,0,4)]),(5,[(3,0,2)]),(1,[(3,1,4)]),(27,[]),(10,[(1,0,3)]),(1,[(1,1,4)]),(2,[(2,1,2)]),(10,[(2,0,3)]),(28,[(0,0,1)]),(10,[(0,0,3),(2,1,4)]),(29,[(0,1,3),(2,4,5)]),(18,[(2,2,3)]),(3,[(2,2,4)]),(2,[(0,1,2)]),(30,[]),(4,[(3,0,4)]),(31,[]),(8,[(2,2,3)]),(10,[(3,1,3),(2,1,3)]),(15,[(0,0,3)]),(28,[]),(15,[(2,0,3)]),(8,[(0,0,1)]),(32,[(0,2,3),(2,1,4)]),(5,[(0,0,2),(1,1,3)]),(15,[(3,0,3)]),(10,[(3,0,1),(2,3,4)]),(0,[(3,0,1)]),(33,[]),(9,[(0,0,1)]),(3,[(0,0,1)]),(34,[]),(35,[]),(2,[(0,2,3),(2,3,4)]),(32,[(2,1,3)]),(9,[(0,0,1),(2,4,5)]),(32,[(3,1,3)]),(15,[(0,0,1)]),(0,[(0,0,1)]),(1,[(1,3,4),(3,1,5)]),(32,[(1,1,3)]),(32,[(0,1,2)]),(18,[(2,2,3),(0,1,3)]),(18,[(0,1,3)]),(18,[(2,1,3)]),(0,[(2,2,4)]),(0,[(2,2,4),(0,0,4)]),(32,[(0,1,3)]),(0,[(0,0,4)]),(29,[(0,1,4)]),(6,[(0,0,1)]),(2,[(0,0,1)]),(13,[(0,0,2),(1,3,4)]),(0,[(3,0,4)]),(0,[(3,0,4),(2,1,5)]),(15,[(3,0,3),(2,1,4)]),(0,[(3,0,4),(2,3,5)]),(0,[(1,0,4)]),(15,[(1,0,3)]),(3,[(2,2,4),(0,1,4)]),(18,[(0,0,3)]),(3,[(2,1,4)]),(3,[(0,1,4)]),(19,[(2,2,3)]),(3,[(0,1,4),(2,2,5)]),(10,[(2,0,1),(1,3,4)]),(0,[(2,0,4)]),(1,[(1,1,3)]),(1,[(1,1,3),(0,4,5)]),(20,[(1,1,2)]),(9,[(0,1,4)]),(2,[(0,1,3)]),(2,[(0,1,3),(2,2,5)]),(2,[(0,1,3),(1,2,5)]),(1,[(1,1,4),(0,3,5)]),(28,[(2,2,3)]),(1,[(1,3,4),(3,0,5)]),(10,[(1,1,3),(3,0,4)]),(0,[(0,1,4)]),(3,[(2,1,4),(2,2,4)]),(0,[(2,1,4)]),(15,[(2,1,3)]),(18,[(2,0,3)]),(13,[(0,0,2),(2,3,4)]),(10,[(3,0,3),(2,0,3)]),(15,[(0,1,3)]),(0,[(0,1,4),(2,2,5)]),(0,[(0,1,4),(2,3,5)]),(0,[(3,0,4),(2,2,5)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[1,5,13,17,21,23,29,31,44,45,46,50,54,55,58,60,61,62,63],[0,2,3,4,6,7,8,9,10,11,12,14,15,16,18,19,20,22,24,25,26,27,28,30,32,33,34,35,36,37,38,39,40,41,42,43,47,48,49,51,52,53,56,57,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,0x20,0x2000,0x20000,0x200000,0x800000,0x20000000,0x80000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n34_QM : List Nat := [1,4,8,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x800000000000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 141 141 35184372088831 19 45 35184372088832 0x40000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001000000000008000000000040000000000200000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[7,6,12,11,26,3,2,14,16,5,1,8,38,0,32,24],[20,42,68,28,9,31,63,17,22,13,39,15,35,21,114,4],[19,64,27,45,95,44,61,18,47,66,53,113,59,102,83,49],[56,25,69,76,62,41,96,55,60,10,29,67,72,50,116,104],[46,112,54,81,115,33,36,77,94,52,23,70,75,30,141,82],[57,122,142,37,143,155,111,71,145,149,151,192,156,157,159,160],[172,190,179,181,124,105,189,194,197,146,152,148,158,164,170,176],[178,177,88,91,215,216,287,97,144,175,147,150,153,154,161,163],[173,171,85,528,196,195,167,165,162,168,166,169,180,182,183,186],[187,188,193,174,281,318,331,332,368,402,551,109,123,106,198,199],[184,200,455,363,276,211,315,219,374,213,218,217,682,34,226,234],[84,347,270,275,261,263,393,265,266,268,269,278,286,294,316,317],[683,359,367,472,465,530,126,101,185,191,341,244,40,201,206,207],[208,209,210,280,320,220,214,103,223,225,228,227,229,230,247,251],[346,252,522,523,262,273,274,277,271,272,279,288,295,296,298,543],[311,345,325,326,357,358,364,366,481,386,395,404,417,408,421,412],[416,423,437,458,442,466,450,445,475,488,459]]
def n34_d4_0 := decStates xRoots6 wBank 10 2 [0x54100d2d80a0f504,0x687c0507]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 2 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n34_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 2) (nx := n34_x4) hs n34_cfg n34_l4 n34_len4 rfl
def n34_d5_0 := decStates xRoots6 wBank 10 48 [0x649029000010190c,0x203218130000080,0x139cec174000,0x6059d8000024b1d8,0x3400004e84300109,0x6000008060c2180,0x4184900d00001061,0x20c2481000000,0x6c00022060ec0bc0,0x244ba4800002749,0x40000125cec00001,0x2129d81d0020d9d,0x3900109cea3903e0,0x824a200213824,0x2c00048e50244700,0x1e99a0687ab899a7,0xd0283d3140d064,0x307a860025b07a76,0x3e0043d3b00d004b,0x1d80687c0087a860,0x1028273900106427,0x4e760020184e6600,0xa00109cec014010,0x1d855800b911e,0x40a51000148193b,0x2981482812000900,0x4001200a4140d000,0x281a001da0520a06,0xa4140d000020290,0xbc01a0a06800248,0x70205e00cd600001,0x3c019ac000bc0198,0x25c0826003358091,0xb9806]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := n34_g5 (decHints n34_P 40 [0x3b022208d08d8d02,0xf71f103b223b03e2,0xe202271f31f01131,0xd0f040f22202]) (by decide +kernel)
def n34_d5_1 := decStates xRoots6 wBank 10 12 [0x3334540000100d05,0x58ba0064f0be0000,0x209835800014523,0x2009d8041dc4f012,0x209e268082780026,0x5680002936749de0,0x3ac002b4003c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_1 : LevelN true n34_T 5 n34_d5_1 := n34_g5 (decHints n34_P 1 [0]) (by decide +kernel)
def n34_d5 : List (List Nat) := (n34_d5_0 ++ n34_d5_1)
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := (LevelN_append n34_l5_0 n34_l5_1)
def n34_x5 := toC16 n34_d5
set_option maxHeartbeats 0 in
theorem n34_len5 : 60 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n34_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 60) (nx := n34_x5) hs n34_cfg n34_l5 n34_len5 rfl
def n34_d6_0 := decStates xRoots6 wBank 10 48 [0x5018af0a40c018cf,0x5e000020580c9610,0x41b0192c180062,0x2000021280c96000,0x1924000010480649,0xa00c96000008240,0x2dc063b800004,0x319e0000a0200c87,0x3064063780008c0,0x1ae000020c80c960,0x1028064940302806,0x814032480000,0x43000004030190d0,0x6031bc000020180c,0x5004064b00500,0x1603400002032580,0x4064b02800001019,0x2032580e80000,0x760a401018de0ec0,0xc2031da13002031,0x63b4001d4063b800,0x520000c678003100,0x18cf09800018e70,0x960c60315e2e800,0xb83b41a000012e,0x20d86a961720,0x52c0000100c35434,0x6a67834000021a,0x4031550d0e80,0x18578ec012ea768,0x433c240100c3b8ba,0x1e3b818478043b81,0x900c3b80200c0c3,4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := n34_g6 (decHints n34_P 91 [0x3b107331f08b714b,0x8b8b2203b44221,0x2203b4420418b8b0,0x8b22208b08b8b00,0x71f0338b08b1e08b,0xb31ff70df4b091f0,0x91f71f31f03071f3,0xecb2fbb3bec13b02,0xa0a2213b03b]) (by decide +kernel)
def n34_d6_1 := decStates xRoots6 wBank 10 48 [0x21280c3b8bb030af,0x18678ec010187680,0x1e002030ee0a4020,0x615e25804061dc,0x14f12bcbd030af2f,0x19386f0007395e0,0xaf02408270de020,0x38fc042ec5f0005d,0xe214ad009782bd7,0x26429560110a578,0x3000962bc01258be,0xe05a52000c8431d,0x3782702caf040000,0x6018166d81001816,0x2d290240302cde04,0x81694826000020,0x4000040b4b010000,0x59d604810059bc04,0x5e2740b2bc0010c0,0xe0c1da06802741,0x3b80006c183b800,0x2030770000883,0x60ed00403060de0,0x20c1dc00002,0x41837800004183b,0x5f040008307b01a0,0x400008183b822060,0x60305785e0003073,4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_1 : LevelN true n34_T 6 n34_d6_1 := n34_g6 (decHints n34_P 106 [0x2cd8b90fc2fd3fa1,0xe8b28b28b8b1d2f,0xe2d4b7b22110e4b1,0x337b2d72d777b770,0xb2e3fd1f3d1f577b,0x2d8b90f00c2fe2f3,0x2cd7e2f222dbc2cd,0x67f3f8d8d05c294f,0x3b5575503f0f2f77,0x3fe1f704f77023b,0x704f74e1f8d07f1f,0xf1faf2f]) (by decide +kernel)
def n34_d6_2 := decStates xRoots6 wBank 10 48 [0x158be06800060ee,0x83015e012f25781,0x5e8602bc02180af0,0x6048c057af63015e,0x14ed00c6527d7c1b,0x7495ebe8ee000023,0x41c4a49d5f8af000,0x28020e2520000a03,0x793a4031e49b0000,0x20cc67800008,0x43c8ed00001198ed,0x5e000244b9ce0004,0x21c1201d25000972,0x2000040900e92800,0x1d2c11c000480749,0x5b80e76000010280,0x4000140401d2c000,0x600e768001180e76,0x80501d2c0003,0x1da1d8000280e948,0x1d4073b40009007,0xe768003a80e7600,0xe80001ced000430,0x39da16000039ca,0x3426000073942900,0xe7687e0000e7,0x49e3b46301cad174,0x60020b0367680000,0x106d2c0041606ce,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_2 : LevelN true n34_T 6 n34_d6_2 := n34_g6 (decHints n34_P 133 [0x374d7332eb328b67,0x7374b35c37b7374b,0x14f224b7b4b1667b,0x22e302337236ffc2,0x4f2146f0833025e3,0x1f85124f8413103a,0x2f223b2e233422a,0xb3b1131520218b52,0x7dfc3b0333b3b223,0xb2212333e2333b3b,0xb6e1200220003e28,0x13]) (by decide +kernel)
def n34_d6_3 := decStates xRoots6 wBank 10 48 [0x34b0000080106d2c,0x20d9d8080000083,0x6cad0e81b2bc1a0,0x6bf93e001e65693e,0xf52b4003d0ad00,0x129da0202c1299e0,0x4090582533c01058,0x84a960340084a76,0x2f0f8252bc090000,0x14e0230057874129,0x241c27048a709cea,0x80920e238000202,0xf6048e72f8000,0x492800438020924a,0x412494000080104,0x20924a238000,0x40900001049242f8,0x382473800c082473,0x911c0004907000f,0x32071ba5f81c4f8,0x63740d0280e3540d,0x3e6001c5e86c0281,0x4383019cad2680e2,0x60b19e000780202c,0x10f0164b00008,0x60001f0020b2580,0x163ac0900001059,0x699a0087a56800c1,0x6c004272b40d0043,0x21397800002139]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_3 : LevelN true n34_T 6 n34_d6_3 := n34_g6 (decHints n34_P 221 [0xf1e121113b213b01,0x111244551112f212,0x27d1112111bc2e12,0x3ad31322f33e21e1,0xb02033b3a0f22f3b,0x3b024422213f3e23,0xf0bb82232f221212,0x2022042f24f2134,0xf80202232f9e242f,0x3e1010011b703b42,0x4b7b24b1e294f210,0x2022208b202168b,0x111c4fb4fae28b0,0x4fe4fd4f120021e1,0x23f011144f10111f,0x2e2f252fce200201,0x3b6e205e20202020,0x20232f02200223b2,0x202200223b3bee20,0]) (by decide +kernel)
def n34_d6_4 := decStates xRoots6 wBank 10 48 [0x5014272bc0109cac,0x3e009f25e8027c15,0x3b8080dcbc0a8372,0x67d0c8578001e028,0x3c0060caf000fb2b,0x78021dc60b085,0x43b80502004378,0x7800158087700012,0x10e711c00010c,0x15e340000219e160,0x733d85010af18c04,0x1a000ee47800010e,0x2802a3b4002802a3,0x4768000085466800,0x20a8cf000010a,0x18455800c315e0,0xaf3b07b61cc22ec,0x19da001fa578007e,0x4233b4003f82,0x466780001046678,0x50bc0008ce71e800,0x181195e7f800119d,0xbf2bd8808caf1,0x234b145e800c495e,0x740a1a4b5064692f,0x1a3493a018d24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_4 : LevelN true n34_T 6 n34_d6_4 := n34_g6 (decHints n34_P 130 [0x213f023b23b1e2,0x205f254f220202,0x9e064f0200233f02,0x8b1b15001e30352f,0x733008d0f3394f8b,0x3b3b003e23233b33,0x581fbb81fbb880bb,0xbb8800bb0bb6c000,0x30a042408bb3b3b8,0x51515ebe3f74e215,0x1201531141a3210]) (by decide +kernel)
def n34_d6_5 := decStates xRoots6 wBank 10 48 [0x4032210d62c7d,0x106b800019106780,0x2003064de080032,0x40c97c048060c9bc,0x652c08401064fc14,0x3276812000020,0x4e503400064cd034,0x78008015a100000c,0x100cc343400630a,0x1aec6806051ae000,0xc0a3580800c0a,0x146b810018147b01,0x12003028d714c030,0x6051ae01006051ae,0x140900c0a358c400,0x524a000a6008149,0x10291600048004,0x4008149281224,0x75310000040a4940,0x2051e83d802051,0x7024000040a49021,0x10051ae068a6051a,0x39c0d3b40a35c0d1,0x2010146b80001014,0x28cd03449028d703,0x6800051ca068000,0xc52d80d0000a314,0x315e00004629ce04,0x335d8e00c9f000f,0x16e2f0064b8022f0,0x17803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_5 : LevelN true n34_T 6 n34_d6_5 := n34_g6 (decHints n34_P 215 [0xdf0210028d6c262f,0x5f43f1bbd43f380,0xd38d340f1e13038d,0x1e14438d44f2e138,0x321e355371e13738,0x28b8b222006c2033,0x446e28b2200bb424,0xf063f0472f1453f4,0x21e40140082f1463,0x233f9e263f022202,0x2f1415f72f53f202,0x118d40f110025f8,0x340f02e120240f0,0x4472f0040f111e03,0x38d04e14420282f,0x340f3e153f220113,0x8d1e115f0040f8d3,0xd23f6e120225f233,0x40f110008b23038,0xf9d9d56f45f35f9d,0x45f3bbcd8]) (by decide +kernel)
def n34_d6_6 := decStates xRoots6 wBank 10 48 [0x63b80327d0100c9f,0x1a01a1a04142019b,0x204d00cde000011,0x2019ae0009a0199e,0x78281340336c2013,0x5100686812268066,0x80040343400004,0x60000400201a1800,0x3434000200100d2,0x201a1a0000a008,0x80100d0d0001e,0x1a09800008068680,0xd0d04000004034,0x8066b8ae00002,0xd0c0840100cdc15,0x40066f012000020,0x4de2240800cde014,0x7b1e0193e1401001,0x140333ca300c9,0x66d840028066b8,0x60240500cde0a005,0x3c158064f8480193,0x27c2b00cbe0ac032,0x6000040199ec8006,0x700327c200080335,0x350064f8fa0193e3,0xccf40803274,0x19b6068000199a08,0x570b00325c8904c0,0x1140193610020019]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_6 : LevelN true n34_T 6 n34_d6_6 := n34_g6 (decHints n34_P 144 [0x2f09d32c2fbcd0f2,0x56f035fbb8d55f0d,0x20045f065f0d8f0,0xf020205e8b00222e,0x3f262f106c56c0b1,0x2e20b2f9d0002040,0xe264fae28b002220,0x9d09d090f8b3d2f1,0xf338b2d0f3b1fb1f,0x9d01e3d0f9dd0fe8,0x2106c6c002b0ad0f,0x6c1e1008d8d113e0,0xbab3ab02d02e1000,0x202bc2220221333d,2]) (by decide +kernel)
def n34_d6_7 := decStates xRoots6 wBank 10 48 [0x73bc0327d9100c9f,0x3e458064fb240192,0x25c2600c9717c032,0x64f1180192e2a006,0xcde12c032786b00,0x4850019bc049120,0x1148ec1b003278,0xa45680a2917c00,0x8260b7021932780,0x56ca13e041305b0,0x33b4086549e4047f,0x12041426f0001220,0xad053b400410af0,0xcb95e0032c57800,0x70ec000010f0ed00,0xa1e1dc000021,0x4013b4000083c3b8,0x6800630027680051,0x48004ed00087004e,0x2869320097c000,0x14014940d00005,0x5e0000a00a4a1000,0x4a42800005005290,0x2009da1d80002802,0x6800014014b05801,0x768120000a00a580,0x24004ec00024004,0x56009da00]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_7 : LevelN true n34_T 6 n34_d6_7 := n34_g6 (decHints n34_P 171 [0xbab3ababbc122d2f,0x32db262f2110333d,0x202220200023e033,0xe202cd2333202333,0x20022243f222525a,0x2f5e2522502f003e,0x8b8b02001e201e20,0x83b3b55f75f75fbc,0x2f75f07d58b8b021,0x216066843b58b11c,0xe8b3b3b8b0220055,0x1044114081840a33,0x7d7418d8d01a4f50,0x3e355519c352f02f,0x513302]) (by decide +kernel)
def n34_d6_8 := decStates xRoots6 wBank 10 48 [0x5004ed0002b004ec,0x1a0003c00a1a000e,0x50d00002004ed0,0x10029281a00004,0x3c00008014942000,0x768340000400a581,0x7d004ed0007c004,0xa1a0020c009da00,0x6a004ed034001240,0x1da00148009da000,0x5000013b40010c01,0x276a0e000027694,0x11c00004ed420000,0x9da84800009da,0x343a000013b50a00,0x28694c000027,0x42c000013940d04c,0xa4a068200000286,0x525080100000,0x216000028685e080,0x13b48a000013a40d,0x5200002768d00000,0x4ed22c00004ed0,0x22f800009da63800,0x13b4260000139,0x76a18000027687e0,0x400004ed17400004,0x9ca2a000009ca86,0xd000013348c0000,0xd6009d831802569,0x13700012c013b000,0x1f0027601a1080,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_8 : LevelN true n34_T 6 n34_d6_8 := n34_g6 (decHints n34_P 224 [0x13b9c81e3003e355,0xf00082f00bb040f0,0x6c25f001008b74,0x843b7218b3b03204,0xb10a1f2166f483b8,0x13b0112f4813b813,0x75e30340f8d40f10,0x4f2e1f28d8d33003,0xe2f3f20e8d1f1f20,0xf720d1f222020278,0x2315262f70244831,0x3b8023371f2325e3,0x3b291fd3f24487,0x82e03b3bb2f08088,0x80881e0220208e2,0xb3000882e03b3b6c,0x233302323e322e33,0x221b2223302323e3,0x22f202e20be20202,0x22]) (by decide +kernel)
def n34_d6_9 := decStates xRoots6 wBank 10 48 [0x52c29400004ec,0x7400002960348700,0x401a000014b01a0,0x2760121400000a58,0x6c000052c1b00000,0x57812028106f0121,0xb643c082bc30020,0x413c180105705804,0x82790f020ae0a40,0x105b3320416ccc0,0x23b400014223b426,0xf044768002c84,0x88ed000a7088ed0,0x209800111da00004,0x8803b410000223b,0x56800010c2768000,0x4ad0149b2ec00440,0x132579e03f8004d,0xe000a83ad9a1fc0,0xa768003f00a771,0x70d800014ed0d8c8,0x29d6068000299,0x3cc5d000053ac3f0,0x4780a770401400a,0x10ee0003e014ee00,0x768008895e000041,0x512164af2a400164,0x4159dc0022657,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_9 : LevelN true n34_T 6 n34_d6_9 := n34_g6 (decHints n34_P 110 [0x3b0008b03b08b3b,0x14f2012f74f7d020,0xdb21213b0ee254f0,0x4b7b0e8b200ab04b,0x24b7b0e8b24b4b00,0xb3bdbdb4bdb8b8b0,0xf20bbbb03b3bdb23,0x7bd84e373e3550f2,0x312e336f3e35536f,0xe3faa4f85146f1a6,0x31aa0f30111]) (by decide +kernel)
def n34_d6_10 := decStates xRoots6 wBank 10 48 [0x32bc02300be66c7f,0x7400004251dc0017,0x19c2bc130084a3,0x40033c57800ce95e,0x19f2bc09000753b,0x3680476982d015e0,0xed000aa008ed000,0xec011da3b34201,0x239c00188023b40,0xdc0000473858000,0x8cf45000008e7,0x1e13000011ce1480,0x23b45d000023,0x60115ed10045793e,0x8ee0c013008eb18,0xd6011dc000f00,0x23b80012c023b8,0x78d800004770001f,0x2f000bc2bc0068ca,0x15e0022a578005e9,0x70bc0010ce700116,0x5e00348578982195,0x2b4003dcaf001a52,0x61d172001da4e990,0x3d18000af45c0029,0x67b4e0015ed30005,0x403a000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_10 : LevelN true n34_T 6 n34_d6_10 := n34_g6 (decHints n34_P 34 [0x3b63b85f06174f1a,0x377b074f3aec30e,0x36220449e20112]) (by decide +kernel)
def n34_d6_11 := decStates xRoots6 wBank 10 26 [0x7464002bda8000af,0x5e4d00057a340015,0x2bd1b000af17c002,0x57b520015e8e000,0xad6ac002bdaa00,0x3b93ed600076a3a0,0x51e29c0918caf45c,0x381a4593ed68de17,0x5f2dc2031cb76b87,0x35e3b81a1312e100,0x60b0212d86d084bc,0x18042573601095]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_11 : LevelN true n34_T 6 n34_d6_11 := n34_g6 (decHints n34_P 74 [0x203e2552661123b6,0xec3b35d3b33b3022,0xb663b3b8221211e2,0x1e321373337104b7,0x5b1e2333240f31b,0x1e24b7b3e2004b5b,0x4b7b]) (by decide +kernel)
def n34_d6 : List (List Nat) := (((n34_d6_0 ++ (n34_d6_1 ++ n34_d6_2)) ++ (n34_d6_3 ++ (n34_d6_4 ++ n34_d6_5))) ++ ((n34_d6_6 ++ (n34_d6_7 ++ n34_d6_8)) ++ (n34_d6_9 ++ (n34_d6_10 ++ n34_d6_11))))
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := (LevelN_append (LevelN_append (LevelN_append n34_l6_0 (LevelN_append n34_l6_1 n34_l6_2)) (LevelN_append n34_l6_3 (LevelN_append n34_l6_4 n34_l6_5))) (LevelN_append (LevelN_append n34_l6_6 (LevelN_append n34_l6_7 n34_l6_8)) (LevelN_append n34_l6_9 (LevelN_append n34_l6_10 n34_l6_11))))
def n34_x6 := toC16 n34_d6
set_option maxHeartbeats 0 in
theorem n34_len6 : 554 = n34_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n34_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 554) (nx := n34_x6) hs n34_cfg n34_l6 n34_len6 rfl
def n34_d7_0 := decStates xRoots6 wBank 10 48 [0x4018cf02c0c018ef,0x7c0e818031de0201,0x2c063bc0102c063,0x40317c2b00c5f800,0x6c063bcab018bf15,0x317e0d80c5f8000,0xe700025018ef1c0,0x60240316e0002403,0x2c018bf00411018f,0xc778020a00c7f1,0x701404018de00014,0x200313e000080319,0x64063f8230189f2,0x47b0020500c7b802,0x7c0a018b70040a01,0x180c6f0020180c6,0x4063f8030189f004,0x68000080c7e80a00,0x1018fc00001018e,0x1fc00002031d8000,0x5004063f82800406,0x420317e3980c5f83,0x18bf00005018ef1,0x31de3100c5f8fe,0x3c1d000063bc1a00,0x3700c5b8760000c7,0x4290189f0c0062bc,0x1300c5b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_0 : LevelN true n34_T 7 n34_d7_0 := n34_g7 (decHints n34_P 737 [0x231f0dcd3f733073,0xf3e200222045f202,0xf8b04b7050feb201,0x91f73f8cf4f08b90,0xf64f0ac85f933093,0x28c22ac67fb66091,0x26ac8c677ab666ac,0xcab22abac8c8b8b2,0xdb18cac73f8c8ca,0x60ac08b8b67141f1,0x60d1f220dc63b3b6,0xdc4b11022063b3b6,0xd0e2f63b733022ac,0x1441603b6fb0803,0x3f0f3f0022733,0x1fb0803d00ac0220,0x2e02260867330144,0xb8b0022558b1e022,0x1d10dba8b08b0008,0x8fe1fdb0dac8b006,0xf6b6b1b2e1fe4f0f,0xd0f01f6bb1fb1f01,0x1ff1f1e201f6bd0f,0xe20261df205b01f0,0xfbab4e2f1f3e2002,0xf01f22663d3dcdcd,0xfeb1b4d1b5bac01,0xcf2f226b6b7730f3,0x4144124f14f8b0d8,0x444012f28ba1f001,0x70df08b002204400,0x22f8b008b000e8bf,0x14410c04050f41e0,0x73f1e02210817330,0x6c10002208b8b73f,0x13f8ba1f02016c10,0x8b08b5e06c8b022,0x32f8b00e8b014f8b,0xbc3301001ab02200,0x2f00022010bc11e0,0x42f033c008b8bdb4,0xcdc10811db34f08b,0x5128b90f90f8b8bd,0x3010c12df184f015,0xf0dcdc0022044073,0x8bd1fd4f8b13f012,0x22e0e1f91f23f34f,0x3e03b055f3f00200,0xb08b02e8b08b8b22,0xe08b90f90f8b1e08,0xbbe0d32df0005057,0x2f2e024f8b44f2e8,0x2f8bc4f8b32f2e02,0x70df4bde003f2e0e,0xb4f23f73f4b44ff,0xd1ac8b001db15fd1,0xe4f8b50f0010d150,0xf34ff2f070b730b0,0xcac8b04b1104b1f1,0xb33f8b014b154b1d,0xf23f3a2df0dcd4ff,0xf5a2df330052f033,0x10c0054f04f05fc4,0x1081807b07330144,0xb1fb1b0002200022,0xb76acac6733714b4,0xac8c8c8b8b2277b7,0xc1b221b1bf70dfac,0xb4b0e1bb60df71fa,0x1bf4f7b7b6b6b334,0x1f1bc0f1b220e01f,0xb30c1b31f64f01f0,0x8387b7b8733733b3,0x1b1b73f1bb4f2238,0x50f52f1b22]) (by decide +kernel)
def n34_d7_1 := decStates xRoots6 wBank 10 48 [0x14443bd1f018be,0x7e2213e130885b80,0xd4ef068002e0ef0,0x6008061a9be00036,0x10d4ed00c3527,0x2a9be0d0001a9de0,0x4ed00c5527c0100c,0x70086497c000022a,0x6f0d9b12b402324b,0x16061de0110c061,0x43bc0202c0c3bc04,0x419018778120581,0x30ef0101c030ef0,0x778f20615601038,0x837030ef0081103,0x61de010080619e0,0x4ad0100c3bc02010,0x78060611e6501857,0x21000c3bc03030a,0x185780400818778,0x2030ef1280c2bc24,0x1e0e804061de4700,0x1f80c2bc090080c3,0x647818578d40615e,0x3c4b030af1e00c2b,0x5786c0615a208185,0xa40c2bc91030]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_1 : LevelN true n34_T 7 n34_d7_1 := n34_g7 (decHints n34_P 929 [0xac8b8b2266fb1b77,0xdf71862df11b1b8c,0x5179c70be52df562,0x332b2df7b5e32323,0xe321b3e323b2e388,0x3ffb3355321e34b3,0xc63b3b22022043fe,0x6c1076f163f073be,0x53f11f000c1dfbb1,0xc010014d1df22033,0xc13e1df000bb000b,0xdf1df100330010b,0xd12df1612df2201,0x3532df0044400701,0x3f72f53f07077003,0x92df220033070006,0xb1015f0772f3becd,0xdf082f9d0016c10b,0x10013d1df2209a1,0xbab0010bc100bc33,0xef1df109d002b02,0xe12df1512df2201,0x2f084882e4073301,0x244404884003b3b8,0x622fb2663311022,0xb1b633112002602b,0x7fe1b20dffb226f,0xe120202020233e0f,0xe0df1e030303030b,0x2f0c0e8f065f7cbf,0xdf324d20f0dfeb30,0xf7302f07303cb1f0,0x374b35cdd0df3209,0x2f75fb2f194f17b7,0x35b056f223730c06,0x730c065fc2f73737,0x3030300b32322e3,0x30302e300f32303,0x320202020322303,0x4e201054e030303,0x1df2021e0222022a,0x551332e2a2a73206,0x3220202044273321,0x6c202003fe102023,0xb00bbbc33bc1e16c,0xe1202bb233bc1e1b,0x22056e1a1a303bb5,0x1044073371551550,0x3bc1e121e0255f1,0xf10055f0c0051e03,0x15055f00c0515184,0x51330b0b0e8ca8ca,0xe370278448233715,0x1555e1a1a56f65f1,0x11202b2f24482557,0x3eb9c9c3c1262f33,0xf0022203e200c8c7,0x55e1a1a5e245f2d8,0x1125502440233715,0xeebaeba0102219f,0x440233715513300b,0xa1a113e0330021e0,0x71551022570df6e1,0x1a1e125502440233,0x571551275f336e1a,0x210d202a4f244825,0x2f32321e32e2a2a2,0x448203237215512c,0x50111a1a1120272,0x3715512002015005,0x61167e1011044073,0x2020233e0f01fe1,0xe030303030be1202,0x5f2b2f111a1a1e11,0x5050111051512223,0xa5ca0b0b11044033,0x5131f02f27270e5c,0x84483330304b4b51,0x7b7b33]) (by decide +kernel)
def n34_d7_2 := decStates xRoots6 wBank 10 48 [0x70340c23c3f030af,0x1c6597a788ded90d,0x1fdb31fc0232cbf0,0x49097e012405fb68,0xdb527c044889f00,0x41385f0104e17e0,0x4961fc851bcba1fc,0x4431de3210c5d,0x702ced1980b2ec0,0x1f60a80e059fa000,0x73300b2fc1001c0b,0x1c059fa0201c059b,0x2f4090380b37c010,0x600028059d633816,0xc0b27c000100b3b,0x816768060597e0,0x4fb04c0102cfb000,0x4802059fc0800205,0x802cbe0200b2fc0,0x167d80001016778,0x33ac4302cbb04c02,0x2000016758260001,0x2cfb0240002cef0,0x65f86c0597a0982a,0x340b27cae02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_2 : LevelN true n34_T 7 n34_d7_2 := n34_g7 (decHints n34_P 986 [0xeebaebaeb00f0b0b,0x33515122202000f1,0x2fe1338448333030,0x2020202338d1e100,0xe0303030300ae120,0x23300fde16661e11,0x30300ae120202020,0xde16661e11e03030,0xe120202020233d2f,0xb1011e0303030309,0xc11166106005511d,0x81f0cb11ba107c17,0x233765566116fb6,0xa55a6aa2a6122b2b,0xec10b20df1112111,0xa2b2ba73371551ac,0x6060eec1e22baa2b,0x626fb1403b13b122,0x6822200222ab2262,0x336e1df233bc3226,0x33bb01e313316c6c,0x3abab1331fd1df9d,0xdffd3c7333db3ab3,0xc4b66f3db3db0642,0xb443b4b4b8b558b3,0xf8b4b3bfd3b4b8b3,0xfab4b0004b8ba42d,0xf66f4bdb4b4bb42d,0x1b4bdb4b7b4b4b46,0x82b2b8033015511b,0x8b8b111b02216aa6,0x90f1b1bf70df1b1b,0x61e135f29f1b221b,0x9f27b272337de166,0xf7dc0dfae1271f23,0x77b7373700f37349,0xb8033015510c1b7b,0x50f025b36aa682b2,0xf1b5b5b1b1b59f88,0x8c1b86feb1b50f69,0xb79f5c1b1beb1e1b,0xf0fb482df762df7e,0x3082dff72df0b72d,0xb224e7b777b7b79f,0x5b7b9770b77b7b37,0xd5125977b71e7b5b,0x17d3b89f3b7d13c7,0x6f007d3b443b22ad,0xe7d227d227d4b339,0x217c107da6f7d7b2,0x2317c0113a6f0b72,0x7c5051df32cdb6f2,0xf99f2cd1b36bdb01,0x43b223c4b52253c6,0x24b3b83f3b4b23b4,0x22e4b1b004b141df,0xdf20b4b1b4b7b4b2,0xf292e23320b27961,0x4b2f51dfd6f3e2a9,0x1bc36c3ea1df3323,0x37c3319d30333133,0x32333dbe6f93f113,0x317c034d53b9f33,0x5513db93f374bab3,0x31133832df331731,0x7d3c22df30384433,0x3f1e391ff6f329e3,0xb77b2d2d77307f3a,0xf71ba3fb9fc0f77,0xd2cd2007f2db1b7c,0x755374bf6f93f6b4,0xb373db0542dffd3c,0x58b3c755574bc6f4,0xb8b3b443b4b4b8b5,0x842df8b4b3bfd3b4,0x942dfab4b0004b4b,0x4b4be6fc6f7db4b7,0x82df73034bdb4b7b,0x682df93082df0fb5,0xe1b91b1b7777b77b,0xd779a9f227722320,0x7b2d2dc9f2d7b7b2,0x7b9227ba3f43437b,0x334b4b0b7b0b7b77,0xf0090e0b7797b7b9,0x3991e0b7722a6f07,0xdf3f6f0a2df217f3,0x77b2d7b9394b34d0,0x15b303331331e0f3,0x2331b30311337c33,0x2cd230131b35b2e3,0x333113303318d332,0x311337c33140f30,0xb3c0f1b1e32331b3,0x1b331]) (by decide +kernel)
def n34_d7_3 := decStates xRoots6 wBank 10 48 [0x601c182fc2102cbe,0x7e020305f0220c17,0x2f801060be004182,0x43f8000c15e01030,0x7c0e158bf6dc7f6d,0x5f05a2b17e010ac5,0x5b81fc601bc09158,0x78043297e008ca5f,0x3e054652fc00194a,0x106477842dc9,0x56e87f04c020c8fb,0x7e071565e81c9197,0x1fc02490bf008ab2,0x206877b783fb76,0xc342fc030d09f00,0x1a1de000021a1da0,0xbf19c382f400008,0x417c040705f0101c,0x6d01407070fb0843,0x80e1de0000e0e1,0x1070fb00c1c27c00,0x7c000020e1da0280,0x5070eb0201c2,0x40e1de]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_3 : LevelN true n34_T 7 n34_d7_3 := n34_g7 (decHints n34_P 1060 [0x3b443b2225523c4b,0x2df24b3b27f3b4b2,0x4b774b6b1b004b6b,0x1551154b1b4b7b4b,0x551b5dd9fce0df77,0x1de9f1b1b4e71b02,0x3e79e0df1b021b4d,0xf1515515c37feb1b,0x5557f9f1bdb1b7c0,0x7771d1b02db55db7,0xf7e0dfab2e78e0df,0xbdb772af71afab0a,0xbab1b001b702b07d,0x47f5c1b2e7eb1b71,0x30155163b3b677eb,0xde0df0b023844803,0x9f2af1aff9f0e0df,0xf7737f47f1e7e9fd,0x331155171139be0d,0xb5536aa682b2b31,0x8a33a1551acab3e3,0x2266fbaaeb682b2b,0x51557f25ebfbabab,0x6fb267ee0df2221,0x557f22167ac22fb6,0xb4d6e2ab1e276225,0xc50dfc50df227275,0x3932ac266264d222,0xf3737b2e36333637,0x34b4b32f0df33f0d,0x77b7b7797300f377,0xf0dfd3f09f1f0df,0x3974b34b3734b2e3,0xb77b700f37397937,0x32b332b15518c7b7,0x7b6aa6887b2b2b7b,0x1515517b7b5b5b5c,0x7b3af6f0dfc0f87b,0x3b3b68887b5b0800,0x7b8443433415516,0x1e8777b3aff92df0,0x225523c4b100197b,0xb27f3b4b23b443b2,0xb1b004b5b2df24b3,0xb4b4b224b224b4b6,0x82df14b1b5b4b4b7,0x72df782dff62df1e,0xb740172dfe72df00,0x2b0055015511b111,0x2200010216aa602b,0x700055111b101000,0x11f31df141f1e10,0x6d63d3d7741f41f1,0x4b3b3b2216d11661,0x62df1bab11b16d11,0xc0c3b13b1fb670e,0xb2b0055015517117,0x61162e05536aa602,0x6122b2b8a55a6556,0x3b1112202ab6aa2a,0x23d61df35d115d3b,0x7334e51df02067f2,0xdf233ab3da1df3bb,0x1ec1dfdc1df335e1,0x3bb01331bb333133,0x3305e311fbb9d11f,0xfc1dfdbab31f1df3,0xbb9d02b8734ab303,0xf2331133752df331,0xd02dfc02df33932d,0xb22df30343441331,0x43300372e341e344,0xdf3092df34844433,0xdf0c62df882dfb62,0xb4423b2e25225972,0x23b3b1e21b202223,0xdf8bdb8b767624b2,0xe40df8bdb8b21e40,0x8b3b440e3b8b558b,0xb3b3b0e8b2ab000e,0x3b22552e23b4b3b8,0x1e2a0f202223b442,0xb7fc2224b223b3b,0x2521df27d54af6b,0x13b3b177f227d55,0x3307d87f07d4441e,0x7d7d07d4af7d0,0xd51df0205af22393,0xf233bc3111339330,0x331cc1dfdb336e1d,0xad1df9d33bb01e31,0x33db3ab33ab01331,0x1b7c1f720b852df3,0x133952df3316afdb,0xaf7af33a32df2331,0x2df834441e313318,0x30036af5e3037352,0xe0550db4bdb8b02e,0x3b8b742df04b4442,0xab04bdb04b8b3b,0xb71e0b2290b0004b,0xaf6af003377970b0,0x982df73930b0b774,0x72df0872df0762df,0x93d]) (by decide +kernel)
def n34_d7_4 := decStates xRoots6 wBank 10 48 [0x3004792ec21070be,0x7e03a4a5f8003c95,0x106627dbe1fdbd1,0x6000cc578023317e,0x74243c8bf001bf2b,0x5f8c85797e1b95e5,0x40006c073b5262bc,0x100e728001280e76,0x3d0001601ced0001,0xa0880e7e02c039,0x52b0072f43701cbd,0x40a00e7f24e0397,0x1cfe0001401ced0,0x202808039fc01072,0xc072fc00010073b,0x39da0100a039fc1,0x415014073f400014,0x102e039fc1200e5f,0x73b400008073f40,0x17e9400e5f800010,0x72f44101cbd10c07,0x5a0d000039da3f80,0x73b410000073,0x65b8760000e7683a,0x1cbf0c0072bc2c01,0x1300e5b8520]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_4 : LevelN true n34_T 7 n34_d7_4 := n34_g7 (decHints n34_P 1110 [0xdf24b555026b224b,0xb2df04b4441e03b2,0xb6b06b04b23b3b24,0x1e324e30004b004,0xf033003e310f0330,0xf0df33023332df0d,0x306e30b3230333e,0x22ef0df332230303,0x300b32020202030,0x303030303030b030,0x16226ad6752252e0,0x22b2b8a0323a2155,0x4d1e260266aa2a62,0xdf2257f4d1e24d5b,0x2b2b8a55a6556c52,0x1b61166aa80fa618,0xf114b3b3b80f1e1,0x5bab5b5b85b85c88,0x75c5b7005b002c00,0x5b2c0e5b5c85b5b8,0xba52df10e5cff0df,0xab080351102df217,0x6b52df227b001df0,0x34117b5550163b3b,0x1df080b07b440343,0x8ff0df0097b9000,0x2a1e22e077b00090,0xb284427332aa2555,0xb50b8c31223b4e2f,0xd71df1b0101df6b6,0x322001b0251df1b0,0x6cb8b7c451df721f,0x211121df22111a11,0x23b2443b23b23b2,0x1125253b22212212,0x3b3b7d223b223b3b,0x3b7d003b3b443b11,0x3b3bad13b17dfcad,0xb5e4ad4413e43bad,0xb7d3b444401df223,0xfc12219af003bfc3,0x3b13b120297f27d2,0x125257d00fc3b101,0xb01df223b223b01,0xd110440fc3b7d3b0,0x1013b03bad223ba,0x11550051e2001122,0x3c01013bad223bad,0x7d4b4b3c3c22116b,0x6b1b9c9c221b6b7d,0x111552012201112,0x5661263d2111221b,0xb1122880dfdb2e15,0x1b11155122711125,0xe2b7f22a7f229c9c,0x2023b4423c212213,0xb1222a7f7d2e2aaf,0xf6bb1f2be1df74fc,0x15e2ce1df22b1fc7,0x2020442fc27d2122,0x525001e201e2c7f2,0xf5130f30f471df72,0xe7f1b019f1b30fd7,0xd7d225d3c73c1525,0xc3b443b2213b3b17,0x27d7d27d7dd7f00f,0xcfc9cfcf7fc7fe7f,0x15156b104affc9c9,0x1cb77f6b150b8c3,0x4f13b3b113bcb74f,0x2df084f0152574f7,0x7dfc13b3b1002238,0x74f74f220440fc7d,0x2597f02002a7fe7f,0x73525ad15226cb25,0x2211aaf22292df,0x3123e1221b1b5522,0x24b15514b2124b23,0x1114b7b4b111ad11,0x3b222111212a1122,0xbaf2443b27d2fc22,0xf2fc25255d070202,0xc03b13b1a6ffc2d9,0x337d1e07d044000f,0x211e27d27a2df1e2,0x424caf3b227d2221,0x223b3b1120208f24,0xaf3bdaf7df7f2525,0x1ad1801df3b23b2e,0xfaf3b443b112e3b,0x7330803b000333b0,0x5b031e00b3008803,0xe087f3b03b04bfc3,0x117c126233712111,0x12124b24b24b2766,0xb7b4b111ad112fc1,0xf514b4b0b5c25254,0x3b28233722334b96,0x23b23b0b32282232,0x22caf2223b223223,0x3b2]) (by decide +kernel)
def n34_d7_5 := decStates xRoots6 wBank 10 48 [0x7014cc2fc3f01cbf,0x4f15e000044f1d,0x3b41606caf2787f0,0x8367600000836,0x6cef0000506cef00,0x778040d97e000040,0x41a06caf0400006c,0x79e83fb803f9e63f,0x2f000702bc021c0b,0xe25e9ea3fb82381,0x52bc020107137c37,0x5a00008129de0b04,0x8253bc00004253,0x2578120004a77800,0x1c00010123bc1a09,0x20245b800020247,0x41239400004123b4,0x7800438247380000,0x2048e700002048e,0x24738040916e000,0x711c00048e700129,0x91ce5f000091c,0x108fd024122dc090,0x46e86e0717a01002,0x804038dd0040403,0x71be02808071be1,0x59010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_5 : LevelN true n34_T 7 n34_d7_5 := n34_g7 (decHints n34_P 1157 [0x10208f220beb2525,0x2fb3b2cf1df62213,0x7337a55a3b3bac3b,0xe3b223b95f228448,0x2b2b87337a55aac2,0xb3b1e2663baa3b68,0x3b13b13b66200023,0x66113b223b20026d,0x2213bb11df1a11df,0x233712111552a1e1,0xf112120295f2448,0x11df111b3f124e17,0x2d11df2ec23b233c,0x1511a11df1112d1f,0xb23b2333b1b3f115,0xf13fe1203b023b23,0x3f318f3ec33bb11d,0xc76367ec3bec3b36,0x63bc11df0b63b223,0xbd11df63b220cb60,0x3b270763b2206063,0x1212660e0df218f2,0x16612b3f1223ba66,0x55211120bf2170f2,0xa2622b2b85335111,0xf1e1212023b661aa,0x4b18c4b3b111221d,0x82b2b85335114b55,0xb4b1e2664baaa4b6,0xb853351115521114,0x554b661aaa2622b2,0x1421df1124b11212,0xb22fbcb1014b4b11,0x11661151f1261114,0x24b2448533515525,0xb17d3e1271211120,0x7a123e14b7b14b14,0x1124b24b24b27233,0x155113214b7b1127,0x506aa622b2b05335,0x22521df1e2322325,0x13301311301302,0x110b3b300030525b,0xb113bb21df300366,0xb6d3b1bf663b333,0x3b637321e128f2bf,0x332371e128f7313b,0x113b130373448111,0xbf37111921df5e17,0x37371bf2e131e2f3,0x3b62bf3bf323763b,0x110b333bec7373b1,0x1921df660b3b333b,0x3b173b10b5d6613b,0x23bc21df33b33b11,0x844214c51df0283d,0x31df20283d2bbbb0,0x4421622622031df1,0x202e2fb273321124,0x41225b5b20283d4e,0x222fb26226733214,0x4ff1df2281e11e20,0x1444bf0084173384,0xe410024482e14411,0xf2283e1484834482,0x31df87338444331d,0x704fe1444531df86,0xff3f5bf2431df233,0x28282237375e1203,0x416446883d9993d9,0xb231df003d733714,0x877401df331df3b3,0x83d8084483d83d88,0x7144163b3b61e03d,0x297f431df22733,0xfb03d83d80cfb2,0x222688673371441,0x6e292922280cfb20,0x7214424112644627,0x2202931df20b3239,0x1df0808993e03d92,0xdf2201df23d9af53,0x3b464688031dfa31,0x7337413d143d413b,0xdf09000899007788,0x2831df131df00631,0x7414146463b00820,0x8a31df0200030370,0xbf22892df23d2292,0xf22626265e202225,0x274241412122f21d,0x285b020200b23239,0x202229a2df23d228,0x323727424141215e,0x57c20822626260b2,0x251df1b00010084f,0x6c11005501e101b0,0xc113e202226c6c22,0xf6bfbc6e26c6c226,0xbcb1f99]) (by decide +kernel)
def n34_d7_6 := decStates xRoots6 wBank 10 48 [0x389f2b404038df,0x32071fa1181c4f92,0x374010280e3d4010,0x20081c7e8020181c,0x38dd0a001038fd01,0x4802071ba068020,0x473038bd0880e2f4,0x480a071be3081c5e,0x62038bd1b40e2f40,0x580716e1b01c4e8,0x70a40e27c30038af,0x7a028ce5e84c0716,0x3bc3119cbd05c672,0x202c678000a02c,0x589f00004058ef00,0x768001e02c778080,0x401058bd00001058,0x102c778000282c77,0x6f0003e058ef0000,0xb1de003840b1,0x627c090001633c10,0x4e3f8001395e0482,0x70c7f3e06f09c6f0,0x6e28fe7c8fee20fe,0x2c0af010b027]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_6 : LevelN true n34_T 7 n34_d7_6 := n34_g7 (decHints n34_P 1214 [0xbcd0eab16661cd23,0xab12261ab63d3d1a,0xe30f1717111cd111,0xfc1f7730f30fdb0,0xb1ab30f12230f6d3,0x481df1b6d30f30fd,0x4b91df241438fbd1,0x1148f011e414112e,0x6c6d1df16c112002,0x1116c16c21c1df2,0x6b56b11016c22001,0x1b16bdb01b702df,0x3e10102b32df201,0x8f011001138f11b1,0x22001200202e14,0x1c20105e26c4e202,0x2155111552e10102,0xc6db21c2db11b200,0x27c1101155116617,0x70d21c20d10d7c12,0x11552e10d10dbd7,0x20a5fb6f442df221,0x3e1013310023b2df,0x314b4b21c24b554b,0x201022552e14b13,0x10112e0330101002,0xfe12020233a5f4e,0xb2df5b005e130300,0x3b000742dfdb004,0x880377030b3008,0xab04bdb0db330b3,0x26b2df24b4b03030,0x714b842df542df4b,0x6611ca2df14b6733,0x1e1224b11174b7b7,0x1e4b7b114b1dc0df,0xb1334b4b942dfdb,0x1224bdb0e4b7b131,0x1c23b3b4b4b1b14b,0x373b3bd42dfdb3b2,0x3b8883b383b3b873,0xb224bdb3bdb330b3,0xe3c25251b33b33b3,0x3b23b443b224b4b1,0xf24b4b26b001b23b,0x1b9c9c6b1b6b180d,0x4425b24b5e25256b,0xb2180df5b202223b,0x252283f2261f2e23,0x202223b4423b7e25,0xf283f1e24b3b3bdb,0x63b351df223ba81d,0x2241df226262610,0x1122162262200222,0xdf263b622228f4e2,0x262626021063b851,0x1221222000222ab2,0x63b3b2cd4e26226,0xe1241df441df3b62,0xdf2c32df27bf95f1,0x710af1df9f1df441,0xdf7e101118448733,0x208bf02b11df1a11,0x1c2db1e101111bf1,0xc4e1011155105db2,0x2df711017c120027,0x7bf1df662df73b49,0x63b6d341df03b60b,0x263bcf1dfa82df62,0xf010627bf3bac23b,0x63b736203b0b741d,0x63b70b63673b3b00,0x8bf2e2ac00222022,0x12126626222bf4e2,0x1218e2ac20006e21,0x226266261e2cd221,0x22337a5525aa2226,0x5f3e260262442490,0x223b23b283f1e2b,0x2260202f21df0220,0xb8022337a5525a26,0x62aa2a26222b2b22,0x83f8e2c5f2260266,0x20202200223b3b22,0x3b23ba2022a83f2e,0x220202002e21df02,0x2022d41df0a41df,0x202024d0df2e41df,0x202020202022020,0xe3a333a333b33bae,0xf41df3303030301,0x2e35e00b330b300,0xe030303030030303,0x351551554b224b51,0x22116aa682b2b853,0xb18c4b5551e4b1e1,0x82b2b85335111554,0x224b111661aaa4b6,0x74b5554b7114b111,0xb682b2b853351551,0x51df1301664baaa4,0xb4bdb4b7b1b3e4b0,0x2b053351551db223,0x122e122116aa602b,0x2112200222ab2212,0x61165f1df224b227,0x1044053351115501,0x71102e122011]) (by decide +kernel)
def n34_d7_7 := decStates xRoots6 wBank 10 48 [0x12f9c61fc092c09f,0x22778540893e9502,0x2f824044be000050,0x600004089de15822,0x30112dc10000113b,0x468224f8a80896e1,0x41e0dcbf334372fc,0x186e5f8000106e77,0x481fdc71fd2a1fc1,0x4e497e011585fb,0x70092b2fc2a7289f,0x1a3fb983f804e597,0x3b4030509f7387f7,0x6040285f00000828,0x78142f800008143b,0xa1ce3d0000a1de3,0xaf160142bc2f000,0x213e67028578980a,0x40190bf73c7f0341,0x1f63f800010c8778,0x527dd01fc002dcaf,0x5e00002229da0188,0x100cf2fc00008453,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_7 : LevelN true n34_T 7 n34_d7_7 := n34_g7 (decHints n34_P 944 [0x7211214e28c001e2,0x155251212213e272,0xaa622b2b05032352,0xb1e01e2022210216,0x1e5008b8b1b8b08,0xdddd785b1e0bbbb0,0xbb092f8892f80087,0x33c74bbbbb0bb05b,0x330256b531b4e34b,0x9c531b33382e33b3,0x84f09c5b1e3005,0xe9f270b71e92df17,0x330b333837b33303,0x5b35b331b302e373,0xa40df705b0033003,0x88a40df1e07a40df,0x5b8e05b1e0a40df,0x88d70df1e07dddd7,0x5b6e05b1e0d70df,0xdf00441151df0400,0xd82b817b10105151,0x733715510505002,0x1b15516aa602b2b,0x20028b8b1b1b00,0xb2b0711715510550,0x55e01b10316aa602,0x2b2b07337155105,0xb2e05b12b2b16aa6,0xb61d0cbcb10a0005,0xfb67cab10cb15af,0x7dddd7bbabbbbb1e,0xbb92f8892f8008,0xb0c0402b0ebbdbab,0x155175530c010152,0x36aa682b2b31551,0x35d39c33233c31b3,0xb312b2b115518553,0x3e31b3036aa682b2,0x33115510b5539c5b,0x371136aa682b2b31,0xbc2122133ab2db23,0x3222db212219d202,0x337a2df1e211f232,0x2df2028442721221,0x22e1f2723238e2b1,0x3b3cdb8b558b4b4b,0xab8b3b3b8b3b44,0x3a2df0d0ddb233ab,0x9f21133a7f652df0,0x2101b2223320111,0x2258f22633392df2,0x4429c21124442166,0x323222192df202bd,0x21622633bdbd7222,0x23b4423c2112555,0x5513322323222ab2,0x2023b4423c262261,0x55133223232292df,0x20262263b4423c21,0xd21221332232321b,0x1b202122140f2028,0x12318d21b2223232,0xa682b2b271121551,0xdf4b1b2e275526a,0x51023079f73bc794,0x6aa682b2b8733715,0x38cf8f221b8c7032,0x6221125552162263,0xc82df20284427266,0x2ec23232801df3e2,0x510550220b22204f,0x6aa602b2b0711715,0x2bb20001b000552,0x21bb2bc332122122,0x12e41e20222bb212,0x12df202427332122,0x24024443e242244a,0x9d804552df00]) (by decide +kernel)
def n34_d7_8 := decStates xRoots6 wBank 10 48 [0xe4be0000233cef,0x220216e960085f81,0xc0427c0a010b77,0x213e00002021da,0x8043b408010be02,0x21de588085f8001,0xef090042f800014,0x70560217c000b202,0x78043bc4a010b,0x86780053808778,0x700002010ef00002,0x5ee90084f8920213,0x43bc13000043,0x7795a0000877820,0x3c00010af0ec0001,0x8738f4000086,0xaf2a400010ed0bc,0x213e41808578b002,0x42bcd0010af4b40,0x85b8980215e890,0x6010b71a00427c2c,0x260215e488084f8d,0x254042bc30010af7,0x60019457800ea15e,0x409f1dc5f0087727,0x44]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_8 : LevelN true n34_T 7 n34_d7_8 := n34_g7 (decHints n34_P 1022 [0xb8b8b558b3b3b084,0xe8b3b443b21f8b4,0xd1e8b2afda8bab00,0x32122122025b205f,0x2225b5b0c2122173,0x3321441220442e20,0x2225b5b0c212217,0xbc332122102202e2,0x2226c221221bb202,0x332122102201e200,0x1e20ae284f284427,0x2220022002bbbb,0x55000222bb26bf22,0x8b044021f4b4bab0,0xe06c0220ab8b3b3b,0x1221022522000ab1,0x152df202f42df332,0xbbb1e208e2252df2,0x2e42df3c0a2df00b,0x6b3e36b6bf1fc7f2,0xb56f5af06b201f1b,0xdf36b6b01f01fab1,0xe35b5b22f42df962,0xf05b05b0c5b33881,0x5b6b5bd0fd0f5b67,0x122260df1bd0fd0f,0xb1e202221b211331,0x52df40d0fd0f6b6,0x22152df04bbbb042,0x2e201e2a02bbbb0,0x2020252df003e20,0x22204e2002220221,0x2df422001e2bb21b,0xdf08477b827b235,0xb730b2452df0bbff,0xdf273234b037f270,0x672df3329313bd21,0x3211255521622622,0x5e202e202044273,0x6e2021122166220,0x2444216226220022,0x2e2020442933211,0xb215e21e01e20222,0x2e2020442962df24,0x5521622622005e20,0x20204426d3321125,0x26155122003e202e,0x222020442733262,0x775b5550551e03e2,0x2261551226e05b00,0x2022202044273326,0x326226155122001e,0x222020442a62df3,0x26226155122003e2,0xe20222020442fc33,0xb787b7b830031e03,0xc5b3883775b30b35,0x5bd51df05b00e5b0,0x335b33005b5bab2c,0xe5b33885b3885b5b,0x22005be51df001b2,0x221827b273321441,0x25b5b1e202220c21,0xb222112111233112,0xc332122122001e21,0x22fb2dd27b262265,0x226b6b5b5b1e21b2,0x27b2622673321221,0x5b5b1e21b222fb27,0x2673321551226b6b,0x1e2022202044262,0x2112555216226220,0x203e206620442733,0x2555216226331e20,0xe202020442733211,0x29b203e202023303,0x5b1b6b6b1b200200,0xf161df25b5b25b00,0xb6b1b20029b220d8,0xe25b5b25b005b1b6,0x203e2025b26b26b2,0x45f22261df202020,0xb0225b5b25b005b2,0xab5b225b622b0625,0x6fb5b63d3dabcdac,0x5bfb]) (by decide +kernel)
def n34_d7_9 := decStates xRoots6 wBank 10 48 [0x227dd51fc2d2409f,0x544f9401517e5005,0xa89f0042a2fc010,0x1515e0005447804,0x6dd61fc150a89f00,0x3fbb03fbae3f9843,0x4fe08cbf3f47f3f0,0x78041193e008465f,0x1f3fc232fc0008ca,0x3b23f97e3f85a119,0x37c691f4011a4bd,0x7c019104f8020191,0x2fc030649f021da2,0x2000020c9da01832,0x4193f81f004193f,0xc93e068325f8120,0x5001fc20064b7034,0xa5c5fbb83fbb63f,0x4337d2c1fd2e1fcb,0x13e019864f802019,0x225c03028bf00c0a,0x181]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_9 : LevelN true n34_T 7 n34_d7_9 := n34_g7 (decHints n34_P 1306 [0x3dab111cdcd1e122,0x6556a55acd66163d,0x60fa6182b2b87337,0x5b1e15b61166aa,0xbbab00bbbb0bb0ab,0x81f0bb0bb87dddd7,0xf81fbb92f8892f88,0x880015bbbb361d,0xcbb1e0bbab461df8,0x5b00bbdbbb0bb6c6,0xb4e80bb0bb81e7bb,0x2b889bf8bb5b00b,0xf0bb00ab80514240,0x82bb2b000bbdbab,0x7151df00ab002c22,0xc80c0bb02c87dddd,0xbbbb000c68f0c880,0xbb0bb92f3b3b92f,0xf80087997361dfbb,0x9bfbb92f3b3b92,0xb71e80087997bbbb,0xe0bb07980bb08793,0x163b3b6422480082,0x2733711461df5550,0xbb0068f0abf08044,0x71e03b0092f9008,0x550850550bb1e090,0xd07000dbbb00abab,0x22050008092f2e0d,0x2b2b073321551550,0xbc4e06b06b6aa60,0x26ba61df27220b00,0x1b6b1b6b27727997,0x221b21b2e29271e2,0x1b22922961df2729,0x1727297972772db2,0x2b2b273321551122,0x16b6b3e21b26aa68,0x2b2b275521551122,0x6b6b221b1126aa68,0xb2b8733215518223,0xbf5b5b0c5b6aa682,0x182235b5bab1b5bb,0x682b2b872b2b2155,0x5bd61df0c305b6aa,0x7c1f6b151b5b6b5b,0x1321001abcbf730f,0x7db78fab1b7c1f5,0xf8c1b6b226b722b,0x5f6b6b7eb6b730f3,0xf163b3b60b223ebd,0x733211cbf555371d,0xfd5fd7f78f778448,0xf171df9271df77f2,0x6b997730f30f341d,0x7571df30f371df15,0x1b30fb0f1122730f,0xf30f7730f6d0e30f,0x1551722330f30fc1,0xa682b2b87036b322,0xdd6f6b6b2273076a,0xe6b4d5b4db6f1b4,0x2b8755215513c553,0xc3c3c71176aa682b,0x6b1552db113e59c9,0xa71df412e4971df1,0x1dfdb11c71df03e1,0xe426b2871df1e5b7,0x26b26b202db12211,0x11e42021b12211e4,0x15e46b001b15b5b,0x81df8d6c2dbf5b1,0xdf2bc033e71df11f,0xbc10016c6cbc29e1,0xeab1bcbc19d000e,0xbbcf71dfdbbcbc33,0x43b3cdb8b558b4b4,0xb00ab8b3b3b8b3b4,0xd0ddbdb4bdb4bdba,0x3bc3e13230303bc0,0xbc3181dfebf1e130,0x3bc30373e13bc11,0x2351314febf730d3,0x10d1303734483e15,0xf111881df7111311,0xdf371e1781df681d,0xbd971df1e124f581,0x81df381dfebf211b,0x81df30373038d0d5,0xe132307137138f16,0xb3038d1e130340f3,0x111781df1e138d11,0x142348d138d1138f,0x371e132b2b811144,0x1881df1e1371bd30,0x155152351137bd11,0x632b2b32b8831551,0x7f333232303ab6aa,0x155ab22ab50d333b,0xaa682b2b87557155,0x34b511331e122116,0x2b875571551550d2,0x24b4b12016aa682b,0x22050335000d0d2,0x2b2b07337155155,0x500334e0ab336aa6,0x2b2b013311551523,0x201e30035506aa63,0x2021e0fbf9dbb06c,0xbc33bc10016c6cbb,0xbbbb01bcbc1bbab,0xbbbb9d3ebbdbab0,0x1bc33bc1e16c2200,0x29d9dbbbb9dbb03e,0x1e13bb39d3e12bb,0x84484ab00bb2b04,0xdc81df9dbb9dbb9d,0xd1e1091df22bbbb9,0x20cf2bb1e111f339,0x11f1e1e81dfd81df,0xe123311f5e111f33,0xf]) (by decide +kernel)
def n34_d7_10 := decStates xRoots6 wBank 10 48 [0x30040a3dc03028b7,0x147b890008147b8a,0x1028ed008010,0x2051ee00002051ca,0x581f0040a3d4c400,0x10145b812008147,0x40d0289f0000a29c,0x38120516e068145b,0x7f008c52dc0d0289,0x17cef8feef0feee8,0x77887f7847f021e0,0x3e0089a019bef18f,0x37c4d00cbf134032,0x6510064f80251006,0x200100cdf288032f,0x19fc04002019bc0,0x4050040337c08004,0x8066f83c008066f,0x6d0000100ccd0080,0x2019be00002019,0x337c100040337c13,0x3e008066e8ae0080,0xc9f0240100cde0,0x197c040064f010,0x14032fc0500c9f02,0x3c0193e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_10 : LevelN true n34_T 7 n34_d7_10 := n34_g7 (decHints n34_P 1291 [0x1df9d391df9d4048,0x44144f81df220419,0xcf02e5f3e173371,0x311f311f3e120a1f,0x91dfd91df4441e1,0x91df41410591df14,0x1df791df04191dfe,0x140e5f1cf4141069,0x73381e15445442cf,0x411144002df00841,0x24481e13a1df012e,0x3e48483448144100,0xdf873383e1591df2,0xfae1444691df8991,0xcf23377e13cf4a1d,0x75e1222f12f4cf22,0xf04141391df00373,0x1a71df412e41991d,0x204a91df44114411,0xf03e26b1e2791df0,0x244202e24cf1e20c,0x441000c404201e24,0xf200222188173371,0x3812e43e11e40c5c,0x371e4141e1900873,0xe45e14142025cf23,0xf1e102203037415,0x240f1e03e18d334,0x40f01113a1df3e12,0x40f011e01e1303,0x42021cf4048e91df,0x8f04e14a1df11242,0x373038d04141114,0x8285b00211807e13,0xe202226b22242424,0x2323727424141215,0x220208221212110f,0x18d3340f1e1d91df,0xd1e1f91df0040f1e,0x12022a1df1e12338,0x8d1e148f7e13cf4e,0x1000c8007c2e1303,0x22218817337100,0x55155022050c6cf2,0x16aa602b2b073371,0x50220511003e1221,0x602b2b0733715515,0x152256e05b05b6aa,0x22b115b733712b2b,0x3e02205506aa612b,0xb8b558b3b3b0005b,0x8b3b443b21f8b4b8,0xb23bfd3b8bab000e,0x5655ab22ab5fd1e8,0xa7c682b2b8733765,0x7c2e1227c11161aa,0x3b511780dfabbcbc,0xb87337655655fdaa,0x166161aaafd682b2,0x1e26fd111221fd11,0x2b2b27332155166,0x2001e20222026aa6,0xdfbb16c1076f18d2,0xf3b1dfbc4b1dfaa1,0xb1df7cf330b1df11,0x321df22bc3ab3bc1,0x9dbc0bb01ebc1001,0x2b1df1bcbc1ba1df,0xf0ab721f311fbcbc,0xabbc7cf1031ca1d,0xb1df9dbb16c10bb1,0x22bb0bb0abbb0006,0x1bbabbc33bc10010,0x2bbb9dbbbb1bcbc,0xb0020bbab0100108,0x7b1df8b16cd81dfb,0xf0e8b006c8b22000,0x8b8b181df8b5c1d,0x1e8be81dfbb8b0bb,0xb8b8b1df0e8b006c,0x8bf81df058b208,0x6c18d6c8b9b1df02,0xf9c1dfbc8cfb1f01,0x16c16c009cf16c11,0x150bb1df16c9dbb0,0xdf16c0e5facf016c,0xf2bcf26c188f1cb1,0x71df1e18b1df7b1d,0xfbbbbfbf0b1df33e,0x9cf04fe16c116b1d,0xf7e12bb2bb1df233,0x1df20205103bb3cc,0x1844873371e1559b,0x1df1e188f03e1011,0x1232f013fbcf02cb,0xb1df353f3eb1df3e,0x10e1df10bb82fbbf,0xccf16c9dbb2d2dbc,0x211fdcfbc1dbf110,0xbb10140eb1df0af,0x212db10fb1df029d,0x2220124e1b71df21,0xebf2ecf1e28b0020,0xbcf5e20cf0220022,0x26c02005e26c3e2,0xb00bbbc33bc10010,0x1df8b008b1bcbc1b,0xbbb00bbdbe6fdb3c,0x6c6c8b90f90f8,0xfab4c1dfab8b008b,0xb90f8bbb00bb1b1d,0xdbfa1df8b008b8ba,0x90f8bbb00bbdb46f,0xc8b2e08b08b8b90f,0xf8bbb00bb06c8b06,0x51e0bb08b8b90f90,0xb044021f4b4bab05,0xb8e08b08b8b3b3b8,0xf0ab008b1e0ab00a,0x3c1dffcfbc6ced1d,0xbc22100133dbbc,0x32b1fb1f1bcbc19d,0xcbc8c1dfd0fd0f23,0xbc0b73c706b511fb,0xe0dbbc42ffcfab00,0xbbdbbb0bb6cbb6c1,0xc122bc33bc100100,0xbb9dbbbb20021bcb]) (by decide +kernel)
def n34_d7_11 := decStates xRoots6 wBank 10 48 [0x70080327c1e00cbf,0x3e00006578000191,0x27c1300cbf04c032,0x65f9120193e08006,0xcbf0a00327c8900,0x193e0e8064f8500,0x49f00c7f00c5f15c,0x193e048064f81a01,0x32dc2000c971bc0,0xa45f0120193c100,0x32fde41fc521fc01,0x425f0105097e1220,0xad052fd041fc082,0x60425e5f0109797e,0xbe0f07f0003c2b,0x2017e028805f8102,0xbf00002100ef078,0x297e688805e82620,0x672fc7d798bf1f1e,0x25f9460097e353,0x5004ef120012fcc6,0x7a0000a009da0000,0x15014013]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_11 : LevelN true n34_T 7 n34_d7_11 := n34_g7 (decHints n34_P 1249 [0xb0bb00ab2b844005,0xab2201222b010bbd,0x33bc11b06c01b100,0x8f1bcbc19d00abbc,0xc3e16c6c202055f9,0x2b1df33f71df1116,0xc1df16c5e1bb00bb,0xbb03fe1202bb2338,0x161165502205303,0x1110440733711155,0x16c07e121e0298f0,0xcbb2e03037d1df11,0xc9d1dfbcabdd1dfb,0xbc26f0df2bc9dbbb,0x3ebb0101bb9db9f,0xd2d30031bcbc1330,0xc082b77b87b7b842,0xb1bcab09dbbab00b,0xbc2bcbc33ab13310,0x1dbbc2bcdb9e1df,0xd00bc00bc7d1df01,0xc1df7e1df1bcbc19,0x330d1df3bc333ab4,0x39d39d1df2e31312,0x3ab4b17c33311330,0x10317c13ab7e1df7,0xbc4b1df35c1dfecf,0xe12336c38cf76f33,0x337734b1e13039d9,0x33abdb2303abecf0,0x9d3e3131323332db,0x13313bb0332e1df,0xb2b012b02b2b1bb0,0x1010db21e02abab2,0xc01009d0303bc2e0,0x3bc1e16c6c20201b,0x33bc5e1bb00bbbc3,0x303bb00fe1202bb2,0x37155155022055e1,0xab116aa602b2b073,0x1e0303bc3e121e02,0x1011100022001e1,0x1103e11e08d338d1,0x5e188f1121e026c1,0x7c03e11e0303bc0,0xcf2e26c002202022,0x21216e2020293f2f,0x323cd1df2bc6c221,0x224e1df20df0df2,0x33007c2212121bb2,0x332335d1df36c1df,0x3131310330333131,0xdf1e1bbbb20207c3,0xbb00bb3b1df33081,0x202bb2339c1df5e1,0xe1bb303bbbb00fe1,0x7337144144022045,0x1e02acf3e102b2b0,0x11e0303dcf003e12,0xfab7e1dfab20021e,0x206c02abcd21e07c,0x2022022020202020,0x22002cdcd22e022,0x2220200220020020,0x2252522255252220,0xdf1e2002e2381df2,0x1251e250002e2ae1,0xb22b802233715525,0x215251126aa622b2,0x1df2203e2be1df1e,0x515235006c02e2ce,0x6aa632b2b0133115,0xb51e300331033113,0xdf316b8c1b6bc1f4,0xbdb0ee1df44b33f1,0x58b4b4b4f1dfbc7d,0x1f4449c3b0ddb8b5,0x8b3b3b8bfe1df3b2,0x1dfab21f00021f8b,0xf4f1dfdb4b4bdb2f,0xdbdb9c9c3c3cfa1d,0xb2b8733715514b4b,0x8b118c02216aa682,0xab22ab8b8b4b4b8b,0xf1b89c3b58c5f1df,0x3ba6f1df319c0f1d,0x3b3b28bfd16fddb0,0xb21f8b4b8b8b558b,0xab8b0001e8b3b443,0x8b28b3b3bfdde1df,0x155160063b3bfd1e,0x66ac022684487337,0xaf1df8b9f1df3b3b,0x51dfbf1df8bb01df,0x51df22cf1df3b3b3,0x5513b3bacacfdac8,0x66aa682b2b873371,0xe40df8b8b66ac022,0xfdacab22ab1e3bdb,0x8b4b8b251df08b00,0x6a1df08b4440021f,0x226c08b8b3b3b8b,0xbc79c70b0101008b,0x5ab0bb82b02b2b1,0xb817b110098f6cf0,0x1bd71df0ab00bb82,0x8005006c0abab01b,0x1df07005103d1df0,0x5d1df06b005104d,0x1df1841576f07001,0xf1df1415bb0800df,0xf0104ab0802b141e,0xdf79c70b5151002d,0x513c15518c1df162,0xdf7502df773c3c51,0xf1339cf202df7302,0xf00784482217022d,0x2332c11df802df78,0x7602df34f902df77,0x10e0f6af1e7402df]) (by decide +kernel)
def n34_d7_12 := decStates xRoots6 wBank 10 48 [0x5004f703405004df,0x7c1400a009f61000,0x90012fc09014013,0x4158025f8480097c,0x1e004ed0ac012f,0x9be0a83c009fa0,0x400008013bc0d078,0x100276800010027e,0x137c02004bf0000,0x40010027b81a010,0x71f4012fc7c004bf,0x540097e06892009b,0x10c012fca4004bf1,0x6810025e8820097a,0x13b410000013b,0x7682600002768340,0x4ed04000004,0x9da0e800009da14,0x57000013b43b0000,0x9da00002568,0x13b409000013b40d,0x5e00002768f40000,0x4e503400004cd1,0x217800009ca10000,0x4c15004fd160012b,0x96e06826009be0,0x4f703410004df0b0,0x6a16009be1002000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_12 : LevelN true n34_T 7 n34_d7_12 := n34_g7 (decHints n34_P 1082 [0xbc8dc1f8d1b0101,0x7462df4141202df1,0x302df149c1dfc1f7,0xf18cf1b7462df711,0xdf2be1dffcf0502d,0xbc1f51519c33c902,0x350b57af315db1b6,0x3556bcc1dfab8e35,0x5151db3338af3302,0x2df315dc1df1b89c,0xdf2e384e353585c0,0x3003559cec1dffc1,0x9c8339c333d02df3,0xff02df8488445454,0x3818122df144bb1d,0xbf80732df0884273,0x840024443b3b9bfa,0xf00101db01004848,0x51f02dfbb010bb40,0x1551098f05cf051,0x5151188111b0cbcb,0x12df2cfa8fcbcb00,0xf322df1000cb1df1,0x2df2284487337195,0x312df2002d11df41,0xab00c05151431df,0xab1cf0010184f15,0xcf00c4141112df10,0xdf0805151a8f140a,0x705151512df153d1,0x612df154d1df0,0x1812df1006c2a1df,0xf155d1df06b00515,0x204ab0804141912d,0x940df4b11b1a12df,0x5501b12df03ab1b7,0x1e120025051b51e1,0xd1df1b1e141b11e5,0x1a2df4e120022e56,0x11af207d1df07071,0x123e1ad22e121515,0x3b233802df111b3f,0x212d4f2412df2ec2,0x2448233711921df1,0x2df18844202222df,0xcf422df842d781d2,0x8a3f723af283b3bc,0x842d781232df1004,0x3444001df0084344,0x5f71f22df1770084,0x42dfeb1df622df7f,0x7f9f242df72718f0,0x432df10007f722af,0x338448007822df71,0x3e13132e17d13003,0xf142df25353502df,0x3e22df34487e144,0x33323e3b7f1e3233,0x2df83e313123f232,0x1303132df3443403,0xe02df3602dfbe13b,0x13111c4f342df233,0x303332df34481e13,0xfb1df08481018844,0x1004822e0283b3b,0x402e408430388481,0xe12e42e1a1a11555,0x2000284f1e42337a,0x30371e42e12e41e1,0x111681df111011e4,0x10188f01e14a1df0,0x5002522e02112df1,0x22df841df09e1250,0x114042e030373036,0x902df1e2ce1df7e2,0xe20020220202f6f2,0xf27a41df22121214,0xef0df2323a22d,0x1012042424632df2,0x2e02712df200029e,0x1404030370102e12,0xdf003331313e3031,0xf331313133233912,0x13043401e303f41d,0x1df4e1781df8e101,0x2df3e188f113cf3a,0x2df202f02df23320,0xf941dfce12000281,0x303922df303422d,0x414881df8e14441e,0x8f1e4233302df9e1,0x42e12e41e120002a,0xe47e14e4303f5f3e,0xf1e4233402dfae12,0x14141e120002312d,0x1e4303822df3e41e,0x2df8e12e45e1555,0xe120002db1e42337,0x4303db1e41e11e41,0xd40f1da2df11001e,0x422df10bb40f02d8,0x38833ea2df81e303,0x5bad1dfab332c07e,0x522df33380037333,0xbc8d08d11b1db333,0xb2df1622df7e0df2,0x5f8e0df2dcf07710,0xbc8d08d1b8d11b1f,0x922dfed0df2]) (by decide +kernel)
def n34_d7_13 := decStates xRoots6 wBank 10 48 [0x71a0012fc8a004bb,0x7e458025f8520097,0x2dc5f004bf31c012,0x25b87e0097e13002,0x49f230012dc5400,0x97a230025691a0,0x4be0341f004dd1ec,0x978258025f0d600,0x7c06800004ec0840,0x9d804800009,0x12f8090a0013f809,0x105f00a0417e3600,0x20be05c082fc050,0x20417e010105f02e,0x44082f8090209f0c,0x740105f0200417c1,0x5a020be074082f9,0x780a1117e048104f,0x3f078222fc59088b,0x15a010445f94e111,0x22fc13088bf00022,0x7e630fe518fe0804,0x2fc027a4bf008b42,0x10e6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_13 : LevelN true n34_T 7 n34_d7_13 := n34_g7 (decHints n34_P 1128 [0xe2702200227272e2,0x272e2cd1df022003,0xb10222a22df22020,0xdf059f2ab080ab11,0x1b10fc0f01013b22,0xdbc22df51f4f72ab,0xe1dfda2df87b82d7,0xdf717144d22df150,0x22df02ab1b10ffa2,0xf52dbf1b70b2df7e,0x3306f85e3231f22d,0xdb331b2df1b3e388,0x8b4f23233322e1df,0x1b1db333032df333,0x2ab1b10fe60dfab1,0x1e705b003132df0,0xc1df2e02e8082e,0xdf82e05b0003e1df,0x227272e21e0532,0xe1df022003e28022,0x22632df220202e24,0x8082e01e705b2e02,0x5b0006c06c2e02e,0x500081e0732df82e,0x2336b8e12e45e155,0xe11e41e12021b1e4,0xb0551e43031b1e41,0x112211db0a91df4d,0xc71df21214401b55,0x120122e101111b1,0xe1dfdb2e3884e323,0x33932df330232555,0x56e1dfab8e323bd3,0xb333a32df3302325,0x2e4481df26b2555d,0xb2b32df02e2b91df,0x21e426b26b1c1dfd,0x25b5b21e42021b1e,0xe15b2025e46b001b,0xdfbe1b3f00fe1ad3,0x32df23b23b233e32,0xdf3ec33b20e3f02f,0xec3bec3b372f3042,0xdcd2c5f1e2001fe2,0x2020222002001e2c,0x81df2142df3e201e,0xcf020024cf020025,0xf2342df20ae1df2b,0xf020025bf020023b,0x41df0b5f2202028b,0x6b2e0227e0227e0d,0xe272224b142dfecf,0x2559e1dfab2e2772,0x702e2db222242df2,0xfdbdb04bbc70b535,0x34b53c53c6bf442d,0xc1df442dfdb33db5,0xb443b0ddb8b558b3,0x21fab8b3b3b8b3,0xdb9c9c3c3cab21f0,0xfdcd03b16a6aa6db,0xaafd5a3baa58b28b,0xb4b8b8b558b8b28b,0x1e8b3b443b21f8,0x2b050fd0e8bab8b0,0xf01b5500ab000500,0x44021f4b4bab251d,0xb6000ab8b3b3b8b0,0xe0dfdb8b16a657fd,0x6c00222028bfd8be,0x2c6f2442df1e212,0x8bac0dfdb8bee202,0xb8b58b58b8b28bfd,0xb000e8b3b440e3b8,0xd8b8b3b3b4b3b3ba,0xab0dbdbabdbdb8bf,0x3b3b8b0444e05050,0x4bdb0ab4b1e04b8b,0x58b58bdbdb4b0d0e,0x444b4c42df3b2e4b,0x4b00ab8b3b3b8b3b,0xb58b58bdb24b0d77,0xb444b4d42df3b2e4,0xb4b00ab8b3b3b8b3,0x508b2fd8b8bdbdb8,0xd8b8b21f4b8b0050,0x1e03b1e040400abf,0x66fdb4f1df20023b,0x206c02cdcd21e0db,0x2022022020202020,0x22002cdcd22e022,0x2220200220020020,0x79c70b570df51010,0x76b5101e42df10bc,0x104f42df10bc7c1f,0x52dfbb010bb82b5,0x2dfbb10bb8052b01,0xdf100ab0c0550115,0xe1a1a11511151252,0x52df233e42df03f,0xde120002252df202,0x303452df303352df,0xbb82b2d7817b11e0,0xbc70714b1352df10,0x5225452df09e0df2,0x70e2b0071171551,0xe01176f03316aa68,0x733715515225331,0xb2b016aa6080e2b0,0x26063e081e011bb2,0xc611b00cb5acb102,0xfb11b0cb511b1fb7]) (by decide +kernel)
def n34_d7_14 := decStates xRoots6 wBank 10 48 [0x714d302fc0021caf,0x545f8042997e980f,0x200ad008802fc027,0x6011625fbd63f800,0x3402184bf009ec2f,0x4d8fe880fe000c25,0xa83bded1fc991fc,0x29de471505d80001,0x6f1f8052f8000080,0x29de0a800029,0x53bc09000053bc1a,0x5e0000a738f40000,0x14eb07400014eb0,0x25f8b00295e1d800,0x14bd0d8052fd3101,0x297e2600a5786c0,0x52bc46014af2b8,0x680a4f99c0295e99,0xf014be0fc052ec0,0x41217c1080a5f1,0x12fd111fc00090af,0x41597c898fe548b,0x542b2fc000acaf0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_14 : LevelN true n34_T 7 n34_d7_14 := n34_g7 (decHints n34_P 1054 [0x2673371551644688,0x3b8a1df003d66944,0x82287760fff1df3b,0xc84003d1e93d88,0x1733712b2b10005b,0x5b6aa6110c2b2b0,0x5b00c5050005b1e,0x5141100c52b01084,0x1544454552df140c,0x3376e12e42e1a1a1,0x41e1202552df1e42,0x31e430371e42e12e,0x2b33133113555310,0x33300036aa68030e,0x1b511b1350ab0535,0xc01b510d111b0c00,0x1511151652df10d0,0xd27233701fe1a1a1,0x7be12e4f2652df2b,0x325bd7bd73737373,0x312b2b32b1315515,0xab3036aa6830e2b3,0xd333752df2e373bd,0x115515325bd81e3b,0x6aa68830e2b33133,0x3852df36b7311133,0x7b33db333952df33,0x82b2b8733715517b,0x2df888c025b86aa6,0x5bab8c8c7b7bdb10,0x1fbab8cb52dfab5b,0xaa682b2b87337155,0xcacabab8b8b60266,0xeb7d52dfd5f47f38,0x2df6beb86f1beb1b,0xf70bd5f03007ebd5,0x11221131110be7,0x1b1b19fe52df2332,0xb610011b19f1b19f,0x6f223c75d802df33,0x2dfe41df0b902dfd,0x171df09c70b73c06,0x3b6330b7771df007,0x99c449c22144163b,0x329c402df271df00,0xb99c9c770b0b7723,0x297ae2961df29330,0xf221166332262df2,0xb0b1e722f7f602d,0x3b3b6330b362df77,0x6d3b443b2215516,0x7723323c702dfab0,0x10010b6d9c9c0b0b,0x2df8d70b10011501,0x22100133a5fe0f06,0xf1e0fe0f15b00e0f,0xff52df23326b00e0,0xbe0f5be0fa5f1be0,0xb2263b3b61551336,0x32471df00fc3b443,0x20010bfc9c9c7723,0x2263b3b615513322,0x3c6b6b005d3b443b,0x5d9c9c5d0b772332,0x5b004d221001330b,0x23326b004d60b0b6,0x1330b4d0b4dd2f0b,0x3b3b63b443b22155,0xc9c7723321b001b6,0x40f221001330b1b9,0x8d140f40f140f00,0x1b8d162df23321b0,0xb0b8d1b1b0e8d1b,0x22eb262df1e21eeb,0x200112211331e277,0xb1f570df562df233,0x4b6b570df5b5bb1f,0xb23b443b2225524b,0x33c6b6b00a0f23b3,0xb6ba0f9c9c3c3c3,0x31b336b006b302b0,0x5f762df6b6b331b3,0x113f1df63b3b6336,0x4482337155101df5,0x7f8af37af3390278,0xf0b5af762df3337,0x211715513110e0b0,0xdf75576aa682b2b8,0x512530f30fb0f862,0xb7a62df22962df25,0xb872b2b7155150f1,0x62df1e5b6aa682b2,0xe35b005b300080cb,0xcc62df5b5b33881,0x63b3b6331b0c1b0c,0x4471559c5116f1df,0x3bbf00b62df84482,0x339cd02df3c02df3,0xb9c8867fc62df883,0x335110019c99c0b0,3]) (by decide +kernel)
def n34_d7_15 := decStates xRoots6 wBank 10 48 [0x72ec7f3007f7b87f,0x14578042517cf78f,0x1d4af04c4a2ec001,0x43fbe23fbe03f800,0x78ef00002334ef7c,0x3f8820f17e000040,0x5f42fcd14ccbf7cc,0x397e0f8040b9fc24,0x172f87b05cbf1241,0x9e011defa8fe108,0x2008bf1b4022fc00,0x6c0117e3f8045f95,0x7d8022fc76008bd1,0x400004778c40117e,0x8ef06800008ef29,0x8000011de098000,0x23bc8e000023bc,0x7876000047783a00,0x90000233c00008a,0x45785e00004738,0x8af20c022bc58,0x740115e26004579a,0x7dc022bcae0089f3,0x8c0115e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_15 : LevelN true n34_T 7 n34_d7_15 := n34_g7 (decHints n34_P 852 [0x22b2b82557155111,0x65565e12023b6aa6,0x1aaa2622b2b82557,0x2e62df1211202ab6,0xfcfcf31df111ad11,0x8755715511b1bfc1,0x62df1e26aa682b2b,0xb82557155111b2ff,0x4e12551b6aa622b2,0x133112002101011b,0x172df62f072df221,0x715525116116111b,0x1202f62df2448255,0xc4e12072df33122e,0x2bfc447772d9c9c3,0xfc9c9c2d2d2b2b9c,0xc6b172df2d2d9c0e,0x3b633fc9c9cfc1e9,0xdf84482667155167,0xdf3b3b861df00372,0xc33eaf3bdaf3be02,0xb0b7705f572dfece,0x2b2b071171551000,0x5152252e06b6aa60,0x6aa602b2b0211715,0x551ecec6e06b0550,0x66aa682b2b873371,0xb22ab8b8b66ac022,0x408068f0450faca,0x14ab040408468f04,0xb2b8233766155261,0x212023b61aaa2622,0xb6cd7c3b111ad1e1,0xcb8b0161bcd03bac,0x5b60616acd0a6a6,0xf24b2255222a65b,0x2225b202223b442a,0x3376556115b1e2aa,0xcb61aaa2622b2b82,0x111ad11219f11255,0x14b4b11514b4b1db,0xf1413b3b1872df10,0xcbfb14b14b01972d,0xfcbfb14b4b114b51,0x4b4b11b1be8fb72d,0x1dd7b7bdd1b331b1,0x2df21b1b22217c7c,0x4b114b154b125fa7,0x263bfbc72df14b15,0xb7b80cb412dffbac,0x82df70b230b78487,0xdff8f73d52df47fb,0x3372df0182df0c72,0xb6000282df651df3,0x4407337155163b3,0xfb00cb2002084f22,0x61df2161df002e20,0x144163b3b600de22,0x312df2204409339,0xb3b64e0fb0fb2002,0x4406d336d155163,0x15511e020020db22,0x222044073376886,0x776155100fb00020,0x200222044073376,0x33fc63b3b615511e,0x11e02002220440fc,0x1df33ab63b3b6155,0x2000200222044045,0x3e244252b502550,0xb331b63b3b615510,0xe0200201b2204401,0xd335d63b3b615511,0x200201b2204405]) (by decide +kernel)
def n34_d7_16 := decStates xRoots6 wBank 10 48 [0x71b8022dc2c008b7,0x5e1800457a280116,0x2dc290089f7e0022,0x44f92a0115e13004,0x8be7e4022f53400,0x117c358045f0f00,0x22f821008be12c,0xf857a6a0117c36,0x1f8af0007d2bc0,0x622497e0020c578,0x70008f2bc001a8af,0x7e0026e578009b15,0x7ec7f000a42bdfa1,0x3c15e5e8fe5e0fe,0x2caf4587f4547f00,0x7e0fe00086578003,0x7f7f47f0004b2bd,0x417f000feff8feff,0x7f8087f8047f1053,0x4083f8009495f018,0x8147f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_16 : LevelN true n34_T 7 n34_d7_16 := n34_g7 (decHints n34_P 1381 [0x733787b7b8300300,0x5b1b1b5b5b3883,0x71441000cd72df5b,0x222188187b7b8733,0x350f1b0ce72df200,0x387b7b8733733b3b,0x2df5b1b1b0e5b388,0x3714b4b1ac1b0cf7,0x2277b7b76fbfb673,0x682df39ffb21b1b2,0x33eb14b4b1ac1b1b,0xdd7b7bdd6fbfb6eb,0xbcc0dffb21b1b222,0xb01b331b4b4b1b1,0xdf21b1b27b7b232b,0x3b3b350f1b02f082,0x2388387b7b873373,0x182df21b1b21b1b2,0xb3b673371551000c,0x51e0200222044063,0xe020024425550335,0x304401b331b35531,0x1b006b1e06b33b3b,0x82df00221133111b,0x33881e350f1b75f7,0xb0c882df001b1b22,0xdf001b1b223e31b1,0xba0f255200c2f982,0x23b3b20440a0f4b4,0x78c1b77222e01b22,0xe1bebebb82df221e,0xb22ac1b663311000,0xfb1bfb1b1bb20dff,0x7155163b3b61e01b,0x512df24400440733,0xb62e0990081e0770,0x4407337155163b3,0x700770612df2300,0x5525116116110090,0x2e12550244023371,0x102e1022e52df12,0x37155163b3b60001,0xb3b2266600044073,0xfb20021e0712df3,0x316a657f1b600fb0,0x2337155163b3b63,0x912df0b0b21e044,0x1000b000b1e0331e,0x6116022562df123e,0x2440233715525111,0x2602271e25e12550,0x4023371552511262,0x260220276e203024,0x4023371552511262,0xb1a5a5002e244024,0x2b2b873376556221,0x11161166aa1ba618,0x90a12df40401b11b,0x337155163b3b6220,0x52e090082204407,0x7337155120025005,0x1000226aa602b2b0,0xb2b8733715512210,0xa4fd82df226aa682,0x5715512210101b1b,0x111b6aa682b2b875,0x3e194fe82df1b1b2,0x1161162782df3312,0xdf24482557155251,0xb1b30201e1202d82,0x2b2b873371551221,0x200cf82df226aa68,0xb715515b5b1b1b30,0xc6aa682b2b872b2,0xc1b0c0c092df230,0x3232932df321e31b,0x1262262882df2832,0x4482442472155251,0xf30202e202f82df2,0x3b622a9f9aafb12d,0x284487337155163b,0xb3525779192df772,0x2b875571551221b1,0xb0d0d21176aa682b,0x232a32df321e30d1,0x11262262982df323,0x2448203237215525,0x1b1b51b51b2e2029,0xb875571551221b15,0x3c53c3e16aa682b2,0x5514b4b3c6b54b35,0x16aa682b2b825571,0x6b6d9c9c3c3c100,0x3715512002500505,0x336aa602b2b073,0x1331155100535033,0x3335506aa632b2b0,0x505084ab02b0404,0xb073371551220150,0x50503e16aa602b2,0xb073371551200250,0x502200226aa602b2,0x33712b2b15b00050,0x25506aa612b2b17,0x62282273e20000c0,0x2397215525112644,0x592df642466220b3,0x5abdc5ab5cb4e202,0x2b87337655622db1,0x5a3e161aaa7c682b,0x115b60f153ba560f,0x682b2b8733765561,0x5b1e166161aaa60f]) (by decide +kernel)
def n34_d7_17 := decStates xRoots6 wBank 10 48 [0x12fc00104af8187f,0x5f038fe208fe0988,0x2f4001b4ad0003e2,0x5515b040fe0f8da,0x347f2f4131fcbb00,0x56c123f8003115a1,0xaf294002bc36320,0x1da8400057a0e00,0x2f0d8002b41a2e40,0x15e8f0005788e001,0x2bd39000af82800,0x5e0d21c001de9d00,0x2bd09000af4ec002,0x60d074001de85000,0x3ca6000af0e8002b,0x16000538200d0007,0x2ac2f0400039c,0x7000538d00015e45,0x29000af244002bc6,0x2780015e13000538,0x71b0002bc3f000af,0x5e2e80057a180015,0x243b000ef434002,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_17 : LevelN true n34_T 7 n34_d7_17 := n34_g7 (decHints n34_P 1650 [0x51200207c6006060,0x6aa602b2b0733715,0x20150050500022,0x4407337155161162,0x5082b87b7b845e10,0x7155120020150050,0x3e16aa602b2b0733,0x3115510030335350,0x10316aa632b2b013,0xdf22c32df5e23033,0x2622a82df23b2662,0x3972155251126022,0x262442498220b32,0xdf1e122b21df2226,0x202dd2330b2e1421,0xfe1a1a11202872df,0x11e03030b3037b09,0x8c20121113321112,0x53351551220014b1,0x10216aa602b2b0,0x423372e1221df1e1,0x1a1a11202972df1e,0x71e42e12e45e15e4,0xb10f7b2d771e4303,0x2d2b2b2d2d7b72d7,0xb2d2d7b2d2dc9f0e,0x332d7b1e2dc60df7,0x4b2e14b1b2210f7b,0x4b17b4b334b7b4b1,0x2723372e15115111,0xa11233f2c72df27b,0x73737373709fe1a1,0xe4b25254b57b77b,0x82b2b85335155122,0xe1334b4b10316aa6,0x2020233f52df105,0x303030300ffe1202,0x2df63b6ac3bac1e0,0x3b002200d32df0c1,0x37a55a003b03bac0,0xdf3b0b6026044073,0x7000d12df23b27f1,0x667a55a003b07770,0xdf6036903b444007,0xdf23b28f1df3ba30,0x3b0077808000e12,0x666007337a55a009,0x12110003b644603b,0x1113b170f23e121e,0x2df23b2823371152,0xf151152e1243f279,0x120202020233062d,0x30300dfe1a11a11,0x1df23d04bf1e0303,0x64608c51df009230,0x513d150513b0904,0x9008669440673370,0xb275e26361e22e07,0xa2a525a3b22258f3,0xe23b202844276625,0x2981e23b3e246461,0x7332225a2a525a3b,0x26223b2028266622,0x2152512e26262e26,0xc3b2844273322251,0x5a3b5e26261e2ece,0x62844273325a2a52,0xfc73b3b6e32df3b6,0x6161127111211223,0x24485335525153e1,0x22df3b0b202992df,0xa3b3b3e76360b3b0,0xa92df844826675a5,0x3b122df3b16f3b00,0x3b3b8772e8226464,0x6663b873375a5a98,0xbec3b3b00b92df22,0x792df0bff32dfec3,0x222df0bffb220baf,0xb6b8ffb226060baf,0xbfbfbc21dffb3b63,0x28448733751513b3,0xbfb3b3b15fc92df2,0x3b2260603b322df3,0x5a5a3bfb0e3bfb1e,0x2df266fb84487337,0xf0df2707de0df204,0x3b3b30c92df0b729,0x7b8387f00522df33,0xd72df70b339787b,0x830b3b3883d51df0,0x2e303033b302e30b,0x30377b0080338030,0xb92be0df290822df,0x4141073b63b6070,0x2e23003003304400,0x2029272022a22df,0x2002729207220202,0x202020202020290,0x2df0b90b22dfae02,0x608e51df0269f2b6,0x335151330b03b63b,0xe100330440334040,0xf27b2823371e4141,0xde4be1414202e72d,0xf62df017b0083037,0x53e16161122229f2,0x1104403350501151,0x82df292796fc22df,0xb3b63b600f0b64f0,0x330304b4b51511e0,0x332237b7b3384483,0xb33973caf22032df,0x52f2182df27b2820,0x30b830b3b2e38832,0x33b3833b2e33b33b,0x7b87b8373737383b,0x226261e282e27222,0x4342422525151212,0x22a2df34240b8223,0xb262df08f132df20,0x63b600f0b2220200,0x30335151330b0b3b,0x2df1e23384483330,0xb82df271e2722224,0x2515121222626222,0x2442498223230205,0x3b232df3b0b3020b,0xec3b23b2272df7b9,0xb3b88873b973b888,0x43b3b5a5a3b3b983,0x6663b8333b64643b,0xf3bec3b004a2df33,0xdf0b362dffaf332d,0x54f282df236f2372,0xb763b60b0b00f0b,0x603b3b51513b3b0b,0xdfecec3384483360,0x3b2472df0b93b432,0x5a5a3b0b3b3b3e72,0x2df3660b84486060,0x393b13b62572df34,0xec3b3236a2df]) (by decide +kernel)
def n34_d7_18 := decStates xRoots6 wBank 10 48 [0x74f40029c54000a7,0x1e06800479180014,0x1fc9f000ad234002,0x7058fa080b05794a,0x5c680549f0b0152d,0x3787e0a93e1302a5,0x47f8347f8307f18c,0x7a723f8202615e8e,0x7f83c7f8387f4e87,0x202315f080fe8c0,0x11ecbf2987f0e87f,0x580f96e080f64f86,0xc0132ac3007caf0,0x7098ff090ff088fe,0x547f8507f0246e2d,0x3f8124893f0b0ff0,0x7f4647f8607f85c,0x78121815f0c8fe8d,0x21a1fc2d0c0a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_18 : LevelN true n34_T 7 n34_d7_18 := n34_g7 (decHints n34_P 1581 [0xf0a40df3b3ba40df,0x86e079971e0532d,0xe10afe092e0793b7,0x20202023371e4141,0x30309e4be141420,0x22632df2e21e4303,0x8220202020292720,0x202902002723b20,0xe1ce020202020202,0x2020233162df105,0x2e102e1000fe1202,0x1e03030303002e10,0xf0d70df3b3bd70df,0x86e079971e0732d,0xbe09ee092e0793b7,0xa12a21121df22ad1,0x2382df1e427d25d1,0xad5e43b13b155520,0xdf1e427d25d3b101,0x47d005d1e42028a2,0xbac000db63b6ac1e,0x2b2b07337a55a223,0xac0060266a0a6600,0xb6d2db26d0db003b,0x51513b63b6000,0x3e0f1e1300333044,0x1b17c1e125b25b23,0xe0f3e0f04fe121b2,0x13e0f3e0f17c1e13,0x31e1db5b1b5b1e,0x306e30301e3db033,0x52e3db033033033,0x2233353053303535,0x3b2e3837b5e32233,0x52e322332331b333,0xf333531b5335350b,0xb3b3389f3b3b832d,0x3becec3b5d335d33,0xf51df85f17f582df,0x3b33b33b3e3a33a3,0xb33b33b33b2e33b3,0xc3b35d35d3ec33b3,0x25151222121ec3be,0x26aa682b2b20332e,0x22515121217b7b4b,0xa2a66282b2b25335,0x535224b7b4b1126a,0x227a2df225151222,0xaa682b2b251154b2,0xc2ce0df2fc4b2026,0x3b63b65151000bf,0x2262630033304400,0x2b2b27332e251512,0x2626ecec3b26aa68,0xb2b27332225a5a22,0xb23b6626a2a66282,0x350051511310b333,0x5506aa602b2b053,0x1512253574b6b04b,0xb82b2b851154b4b5,0xb4b001b6aa4ba664,0x1512210104b1d4b7,0xb2b80330eb992df5,0x51221010226aa682,0x82b2b853354b4b51,0xb25d01b211eb6aa6,0x63b65151000b5d21,0x1b3003330440003b,0x15122b8ffb60601b,0x82b2b87337b8ffb5,0xb1b1bb8ffb226aa6,0x23bfb60603b1b3b3,0x2b873373b3b5a5a2,0x66fb6a3ba663b82b,0xa66ab063bfb3bfb2,0x50500551b1b2201b,0xb333035b2e033053,0x377003b081e04b5,0x1e0388000b3000b3,0x337112125d111211,0x1b27b27691216612,0x2d7b7b2d4b7b21b2,0xb7b972d97777b7b7,0x60df5b682df726f7,0x2dc9f2d72d7b75bb,0x72d26f7b72d49f2d,0x72d77b77b2d7b2d9,0xc9f7b77b77b70b0b,0xb7c9f2dc9f2d972d,0x516fb6ac7b9726f7,0x82b2b8a33a8cac51,0x5612616160266aa6,0x5a5a41f111ad1156,0xa2622b2b81fc3b3b,0x11e2fc1202ab61aa,0x2525002225151212,0x506aa622b2b22b80,0x24141215e2022235,0x8285b00b23237274,0x2121218f0df27b22,0x51222db23b012082,0x602b2b050503e151,0xbdb1cab2ab1e16aa,0x1e15656222bc0dfa,0xaaa6d682b2b85757,0x6d257f2d62df1161,0xb3b3b5a5a1156561,0x61aaa6d682b2b814,0x2211217e26d11661,0x11212221b000b233,0x152101e202121222,0x200252502022525,0x216aa622b2b22b8,0x1512d2d58587b5b1,0x2b2b812b12b7b7b5,0x157577b005b6aa63,0xb810101de92df515,0x8283110b6aa682b2,0x5cf92df51515b5b2,0xa682b2b830307b7b,0x7b515128281e7b6a,0xa632b2b832b32b7b,0xb2224d227b005c6a,0xf22121215e21b226,0xb23239275b5b141d,0x9276b6b922626260,0x21b222ac26f27b22,0x74b7b4b14b2e124b,0x5f0df4b161616373,0xe2626226117b74b7,0x2b23732e25151ab1,0xb650dffb26aa682b,0xa]) (by decide +kernel)
def n34_d7_19 := decStates xRoots6 wBank 10 31 [0x21fc2d0a49f86c7f,0x3e3f9163fc383f93,0x80282dc0d0a09f1,0x23fa363f85a1316e,0x7f87c7f8787f87,0xe93f108fe8e0ff1,0x7f88c7f8887f034,0x38ff130ff128ff12,0x282f8c11bc9d1be2,0x825f0431497c10c,0x84be0c4212f821,0x2d0425f02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7_19 : LevelN true n34_T 7 n34_d7_19 := n34_g7 (decHints n34_P 1001 [0x25151750df1e2626,0x282b2b25b5c3a3a2,0x225c2fb6626a2a66,0xb1e32e4b11b14b1b,0xb6b2327224b4b7b4,0x9f1b5c0a2df51516,0xb5c5b5c232305c09,0xaa5ca666b82b2b86,0x5157576b6b3000b6,0xb84b7b35354b4b51,0xb6aa4ba664b82b2,0x2d77b825257b7311,0x12b72b87b87b5151,0xe2b7b888332d12b,0x787b7b00ab6aa633,0x71a2df515125251b,0x82b2b83310101b1b,0x31b331111b0b6aa6,0xf31b1e11b6e12330,0x7c13031b1e130340,0x41411124343462df,0x132b2b7b1137b1e1,0x224b1b303fa2df1e,0x3b31b33b3b23b21b,0xb3b33b83b837370e,0x201beb3383b8380,0xe60df5151221b0c2,0x83030220c2a2df0c,0x7beb1e26aa682b2b,0x51515b5b7b0c2020,0x32b2b832b32b1e7b,0xb06fb602000c6aa6,0xebfb515121b1b261,0x226aa682b2b83737,0xebfb51511b1b6060,0xfb6aa682b2b83a3a,0x121313332ebfb266,0xb88331311b333515,0x3550b6aa632b2b32,0xdf51512220301beb,0x682b2b83030eb3a2,0x25254b1b3200b6aa,0x4b31b34b4b515122,0xb6aa682b2b83535,0xb1e3131323332311,0x331b2df40f3331,0x23b1b33031b13313,0x37371e15656222db,0x61161aaa062b02b0,0x23732e2515122262,0xec26aa6ecec2b82b,0xba37322251512626,0xec6622baa2b2ba2,0x7370cfb515122606,0x60226aa62b82b83,0xa3737ecec5151226,0x266fb2baa2b2ba2b,0x1611ad1161612111,0xb03237cd10152565,0x55a10a16a2a62b22,0x2dd0df24d022202a,0x2020202002e2020,0x2622692df620202,0xaf0df224d2e0202,0x3730032023e0222e,0x51df33772df1e073,0x3633630302e31e07,0x30702e30300303,0x24b4b3033e033003,0x3b3b23b443b22255,0xb4b23c6b6b00a0f2,0xea0f9c9c3c3c2224,0xa0f24b22552226b0,0xb6e25b202223b442,0xf4b4ba0f2552005,0x1b2223b3b20440a,0xb2225258e2002002,0xb3bab202223b4423,0x2a0f01ba0f1e24b3,0x42e052521ba0f21b,0x24b1e04b23b3b204,0xf22a0f4b2225256e,0x22020222404227]) (by decide +kernel)
def n34_d7 : List (List Nat) := ((((n34_d7_0 ++ n34_d7_1) ++ (n34_d7_2 ++ (n34_d7_3 ++ n34_d7_4))) ++ ((n34_d7_5 ++ n34_d7_6) ++ (n34_d7_7 ++ (n34_d7_8 ++ n34_d7_9)))) ++ (((n34_d7_10 ++ n34_d7_11) ++ (n34_d7_12 ++ (n34_d7_13 ++ n34_d7_14))) ++ ((n34_d7_15 ++ n34_d7_16) ++ (n34_d7_17 ++ (n34_d7_18 ++ n34_d7_19)))))
theorem n34_l7 : LevelN true n34_T 7 n34_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n34_l7_0 n34_l7_1) (LevelN_append n34_l7_2 (LevelN_append n34_l7_3 n34_l7_4))) (LevelN_append (LevelN_append n34_l7_5 n34_l7_6) (LevelN_append n34_l7_7 (LevelN_append n34_l7_8 n34_l7_9)))) (LevelN_append (LevelN_append (LevelN_append n34_l7_10 n34_l7_11) (LevelN_append n34_l7_12 (LevelN_append n34_l7_13 n34_l7_14))) (LevelN_append (LevelN_append n34_l7_15 n34_l7_16) (LevelN_append n34_l7_17 (LevelN_append n34_l7_18 n34_l7_19)))))
def n34_x7 := toC16 n34_d7
set_option maxHeartbeats 0 in
theorem n34_len7 : 943 = n34_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n34_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 943) (nx := n34_x7) hs n34_cfg n34_l7 n34_len7 rfl
def n34_d8_0 := decStates xRoots6 wBank 10 48 [0x702c062fc0c018af,0x7e1c00c5f8640317,0x2fc11018be044062,0x44f8720317e0a00c,0x18be004062fc0401,0x317e0280c5f8020,0x62fc4f018bf05c,0x80c5f8000315e00,0xc110af074062fc3,0x282217e058885f8,0x7000442bc05110bf,0x7e0886a5f83a2217,0x2fc000d4af004352,0x2578022a97e088aa,0x2c0c2bcc91fc0015,0xe018578640615e0,0x404030af0440c2bc,0x78040615e0081857,0x2f0740c2bc15030a,0xfe3781857812061,0x21fd211fd201fccb,0xe0597e0110c5fa4,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_0 : LevelN true n34_T 8 n34_d8_0 := n34_g8 (decHints n34_P 3545 [0x10cb00a000dc0a0,0x700000f00010505,0xdc01edc2e040400,0xc31f91f8cbe01edc,0x1b0308fe071f6e08,0xb31b1b0b31b07099,0x7971b30b31b734b4,0xc8c6b6b377377b7b,0x50f1b1b15f001b8,0xac1b0edc1bac50f0,0x5f1b1b0001b1b45f,0x3f8c1b1b8c1bd3f5,0x1b6b6b1b8c8c73f7,0x1100e1bc0f31fd1f,0x1b0111e0431df1b0,0x1071044073301551,0x8f01b5e08c1e1b22,0xc0224e0acdcdcacd,0x6ac070778c665e08,0x8733714b4b1cb1b6,0xc8cac226aa687b7b,0xacdcdc8c00ac8ca,0xb8b8c00acdcac8c0,0x50f8cdcac1b221b8,0xb0de1df1b00edcac,0xd104401d33015511,0x1b1b8c01b0022101,0x1e0acdcdcac1e08c,0x1e01e1b000a1f01b,0xe0200208b90f1b8b,0x1fee050500fd1df2,0xe8b1e01b8b1b8b0a,0x8b90f1b8b0afe01,0x2eb1b602df8c1bde,0xbdbd770b0b720d0d,0xf008c1b8c2227727,0xcdcac50f000e8c53,0x8c1b22f1b008cacd,0x1c1b221b0e8c1b8c,0x1cb1bcbcb1b8c13f,0x683d3d8733711bdb,0x63f00acdcdc226aa,0xc50f00ac8cac1bac,0xc8c8b8b1b00acdca,0x21b0edcac50f50f8,0xc9b9bdcacdcac1b2,0x6c021c9b9bb32df1,0xb0bb009b09b026c0,0x26b2e2002205b20b,0x232f6b5e25b2026b,0x20203e2025b1c26b,0x5b271f2242f2020,0x1025b0225b5b25b0,0xbd2df01105505501,0x440733011055501,0xb1b8c01b00221081,0xcacf4f023f2e08c1,0x5f0b4f2e0acdcd,0x3f43f33fa1f01b00,0xb90f90f8b1e022fd,0xe052f64f00200208,0xfe05052e050554,0xe044f8be3f8b0a1f,0xe0e4f3e01e8bc4f2,0xf90f8bce085f54f8,0x4c8c1b07ee08b90,0xc3c1beb1b778c00b,0xc0b4c0b1b7943df3,0xb0b770b79c9c7778,0xe8c1b008c1b8c4d6,0x8cacdcdcac50f000,0xb33fd4f1b8c0008c,0xf1b6b6b1b2e8c1b1,0x1b8c73f8c8c72f32,0x1f66acaa0aadc660,0x87337160f60f1cb6,0x266acaaadc683d3d,0x1bac12f00acdcdc2,0xcdcac50f00ac8cac,0xb8b34fdbac000aca,0xc0edc50f50f8c8c8,0xcacdcac61f2261fa,0x5c3df4b0110eb0d,0x44073301551111e,0x8cf1f1b8c221071,0xdcdcac4e08c02200,0x660cb3e08c3e0ac,0x1551661e03f3df3b,0xa0aa066004407330,0xfac04f1bac22660a,0xacdcdcac0054f064,0x8cac1bac0dc0220,0xdcdc6e024f0ac2e,0x283df7e0acdcdcac,0x50106000cc3df060,0x90000b0001050,0xace1f25fac2e0404,0x5f72f2e085f052f0,0xc0042f6e013fd1f3,0xf2e0f2fac56fac0d,0x41f1cb80f0afe014,0xd04dfacdb660180f,0xd3d8733766ac0ac0,0x8b2266acaaadc683,0xace2fb2fac1bac8b,0xf2280facdcacf3f,0xac0edcac003f0ac8,0xcdb00acdcac50f00,0x1bdcacac0edc50f8,0x1b1b733734b4b31b,0x2377377b7b7b24df,0xe8c1b8c1b1b43f2,0x1b221b8c8c73f73f,0xe1b91f35f01b082f,0xc50f001b065f50f0,0x1a11b001bacdcdca,0x9f1112af111a1611,0xe4711100f111515f,0x1e15151e15559416,0x4233b0f1e53e11e4,0x1e42e516e520201e,0x21df331311e43030,0xe31b36b30b331315,0x33a2f7b3393330b2,0x55531b0f34b2e397,0x7c33181f44333113,0xb3e32331b3031133,0x2df2212131b3c0f1,0x2221c22272212130,0xbd22720b222cf1df,0x330d2e27722670df,0x2181f442b0f21551,0x1b2e232321b20212,0xf1753dfb0f1b171,0x3df6b1b1b77b0f1b,0xd1b043df1b1b6b35,0x777b0f0b4c0b1b7e,0xb771b9c460df9c1b,0x21551333c3c0b770,0x81f81f181f4481f2,0xf62f23321b00b0f1,0xf1bb0f1b3c3c1bb0,0xf1113a3df1111bb0,0x151561a1a161f93d,0x3df416e491110b11,0x62f1e5151e1555ee,0x1e151520201e4233,0x12e542e5154e12e4,0x3231e430301e42e5,0x331310b331313e32,0x973306f7b33a24df,0x351513233324b2e3,0x434e8f81f3331b2e,0x3302f1b3133134,0x11e0ee1df1b01103,0x4001d015511b2201,0x33101d17e1df0044,0xb1e070b0b701b00,0x335e01b1e00b77,0x1e0823df7c2df011,0x55501fd2df22011,0x503df00444007011,0xe01e701b00331081,0x94f0a4f2e02e7072,0x32e0d2f70001b000,0x93df0004a3df1e03,0x106000dc3df060e,0x40441e090010505,0xf36f0b000de3df00,0xb0b71e0d2f00bc2,0x92e070b0b7076e07,0xf5b0113e00b07fe0,0x545b220111e0fe1d,0xe4101d1401d33045,0x42b2b47dddd745b1,0xb1e0a30df88a30df,0x444045b44004445,0x1e0923df8c2df011,0x55544ed2df22011,0xb1e4108140733014,0x2e8480e2b441e745,0x5b44466f046f2e0,0x444048404429f840,0xd93df0005a3df000,0x54446000ec3df060,0x40490000b0004454,0xa30df3b3ba30df1e,0xe01e479971e429f4,0x1e092e4793b74841,0x62e4041e01e49ae4,0xb278c1152521166,0xb20df2b2850f720e,0x2adc66a6a666822b,0xb28c112211a20dc0,0xe62030df250f20e0,0xc0df2dc2bc0dfdb3,0xf1030df18c10b1a,0xdb1b20df16dc1e65,0xc0b8c1e60b8c0b8c,0xfb20df50f1e60b8,0x1df00f93a31e6db5,0xb0b3939393a9a3b2,0x1377793937372e30,0x47b83900f3135353,0xf03000f00f38743,0xf37734b4b3ce0df0,0x9f49f77b7b779700,0xb3734b2e339f31f5,0xf373979373974b34,0x61a111a17b77b700,0xf4e11e43e15151e1,0xe5150e0df1117e0d,0xdf11101119416e41,0x69f1e423371e5be0,0x41e515546e515202,0x3a393a31e430373e,0x9339330b0b393939,0xf00f00f393037303,0x13d9f00f00f38e0d,0x400f083003135353,0x9730037779897434,0xf00a6f7007700f33,0x303703030302e379,0x1a111a12e0700377,0x1e11e41e15153e16,0x4711100f111511e5,0x159e0df11101115e,0x2e6f1e42331d2e5,0x31d1e42e545e5200,0x2cc2a2cc2a21e430,0xcc2f5fcc2cc22cc2,0xccc2cc02cc202cc2,0x7f7212525212002c,0x2408275c00f200f0,0xc1e2cb93fa3f85b4,0x3fa3f2025b239f25,0x2020202071f0029,0x5c5b005c6c026c02,0x1a1bb00bb0079f00,0xee2df5153e161a11,0x11511e51e11e41e1,0xe19416e4711100f1,0xc6fa9f1e1ee0df01,0xed0df1e4233713e5,0x71e41e516e520002,0xcba0ecbacb1e4303,0xbcb002ecb283df7e,0x501dd0df000cb00c,0xf00fe9f7eb1b9f50,0x4080c7eb00fdc0d,0xd0dfcc93fa3f80c4,0xeb49f37febe6f00e,0xa3f0000af00c000c,0xc6e069f0eb93f,0xa2e11e0a6f00eb0c,0x11e41e151561a111,0x33ed1e515110106e,0x1011151520201e42,0xe542e514e55e4011,0x231e430301e45512,0x3a39339330b0b323,0x2239393737393a39,0xb277727200f37973,0x5312e3291f237f27,0x34b34b3734b35313,0x98973737373700f9,0xdf00f834400f7b43,0x7b700f3000f03de0,0xf220f2020f2e27b7,0xa220f02002020220,0x434df020f2a202a0,0x20259f24d022202,0x20cc2020000af02,0xf012002002020202,0x9076e05052125247,0xe04d0df000f00202,0x3930004040024296,0x303030302e300b39,0x3534df093a303a0a,0x3031af6e07337300,0x303030302e3f6f00,0x7030305313531,0x4003434e09303,0x666273df1111c111,0xb12b11171110b111,0x1a166aa16a1e6812,0x1f233b0f1e1a1515,0x22f0df67c1e62028,0xdf2e16613e65e120,0xf67c1e630381f1f0,0xe60661e01e6303b0,0xec0b277115252113,0x6a22bec2b2a8720b,0x209fec2b6a6a62b,0xb271221f24df20ec,0xf0df3e682ec28820,0xec171ec12030df25,0x778ec1ec1691e681,0xec81e60b70b71e68,0xdf1111c1111e6ec8,0x471110b111666b63,0x6a62b66a42b42b4a,0x4df11101112b6aa4,0x1e61e4233712e4e2,0x64e411e42026f0df,0x371e65e4146643e,0xfec1e61e46664663,0x63dfdb1cec1cdb09,0xc0b0b77115050117,0x6a82b02b0a8770be,0x10016662b6a6a62b,0x2c1e6800870b0b7,0x10101013af2c02c,0x1e680080101691e6,0xe60800801e60b007,0xb553df1b1b7ebeb3,0x73df1b0693df01b1,0xc01b0c1b1b873df7,0xb1bfbf83df0c1b02,0x1b1b193dffb1b0ec,0xb34b4b31b1b293df,0xdef0dfeb1b0b31be,0xe6b3ebeb3dd7b7bd,0xc0dfff0df6b1b1b0,0xfc557113924b553d,0x471df14b5554b13c,0x70f3b4b13b443b22,0xdf004ba71df14b3b,0x230b3274b4b33b71,0x4b7974b374b7b797,0xb3b11df4b1b4b0b3,0xdf7d4bfc22fc36b4,0x7b4b201df7d4b101,0x4b301df4b]) (by decide +kernel)
def n34_d8_1 := decStates xRoots6 wBank 10 48 [0x30440b2fc0e02cbf,0x7e020165f8280597,0x2bc0202cbf0040b2,0x65f82a0597e00016,0x2cbb04c0b2ec1f02,0x597e048165f8200,0x47f1587f0607f0b4,0x10645f8081917e32,0x130c8bb000322bc0,0xfe918fe048645f8,0x7044342fd241fcab,0x7e008685f8081a17,0x2fc000d0af008342,0x5f80e1c17e0a868,0x60bf010382fc0e0e,0x1c17e0f8705f8041,0x41c2fc2d0e0bf024,0x8385f81c0e17e03,0x1070bf0101c2fc1,0x40e17e028385d8,0x70541c2fc00070af,0xf23d83e0e17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_1 : LevelN true n34_T 8 n34_d8_1 := n34_g8 (decHints n34_P 3739 [0xb4b39d1df4b4b553,0xb4b15513c4b554b0,0xbf0f3b4b13b443b4,0x4b4bfb1df14b3,0xf6b4b4b0c1dfab4b,0x4bbafaaf4b4bd11d,0x74b374b7b773374b,0xe4b9af330b34b79,0xb34b4b97fa7f4bdb,0xdf334bdb4b7b1b34,0xb4433315511d35f1,0x31b30311337c3315,0xb31b2e3737b4e34b,0x331b6b323336b331,0x7842df94c931b35b,0x97270b9720b4c277,0xb0b24c0b4c0b4c27,0x92992e2972792e20,0xb21b2e29271e2caf,0xb22922c7f2729221,0x727297972772db21,0x25c5c352df6b6b,0xecc6b25b005b222,0x6b1b006b632df26b,0xb32397234b4b36b,0xc1b6b377377b7b77,0x9fd7f1b0e6b5c225,0xe6b1b5b5b97f1b3,0x3173113553553113,0xc331844333113555,0x4b3ff2df30311337,0xa2f7b3393330b2e3,0x33c11df1b3e39733,0xf322e36bb01dfe7f,0x9af333f7f33d3fea,0x9b90b1b33daf377f,0x1bebeb7eb70039,0xb0c000c1b1b673df,0x93dffb1b0ecb1bf,0x93df1b1b09b01b1b,0xb31b734b4b31b1b2,0x377377b7b7971b30,0x1b6beb1b1beb6b6b,0xe1b96f49f87f6b1b,0x3df0b0b36390b0b0,0x535313660b30b3af,0xb4347b0b30b0b313,0xe3df0b0300b0b397,0xf4b4bf7f330b0b34,0x7f0b0b30b0b3101d,0xf89f87f97b7b90bc,0xb330b3390b3d7fd1,0xb30b30b0b30b7b30,0xb4b34b34b34b2e30,0x3faf0b0b37b308f7,0x13ed37b97b90b30b,0x3315511130330331,0x311337c331c8f443,0xdf33401df6b3ab30,0x2e3737b5e3233201,0x3db395f331b3334b,0x4df4b4b15513c5d,0x1f3b4b13b443b222,0xb004bb04df14b3b5,0xb5d225d3334b36b1,0x34b77b4b773371e4,0x4b1b4b1b3974b70b,0xb4c7b7774b1b4b7b,0xb794c7b7c3df0e7,0x9797b72b0b7b2b7b,0xb4c7bc04df94c0b7,0xc7b75b7b7b77f4c7,0xb7a2f7b7b97977b1,0x75bc0f5b96f0b770,0xb977ba2f7b777b7b,0xf7b95f7b97708f0,0xb77b92e70b0b77bc,0x97a2f7b2e7001df7,0xb4c0b1e70b70b7b,0x7970b70b9794c94c,0xaf4c00b04c0b4c0b,0x791c971b301df1bd,0x71e1b0b770b79979,0xb977faf0b7997799,0x7977797db1b1bdb0,0xb70b9792e70e0b1e,0x5b2220024d4d70,0x4df26b0e20f6b25b,0x14df6b6b1b006ba1,0x6b6b4d224d6beaff,0xf89f1e6b1b6b4d4d,0xba11df6b3a7f1b59,0xb5b5b801df6b4b34,0x6b0b6b37396b76b1,0xa2f6b7b77b96b76b,0xb6b1b96b7370b6b3,0xc3df14b5554b13c4,0x3b4b13b443b4b4b8,0xbb14df14b3b770df,0x3e14df1b4b0004b4,0xf4b4b553554b0b4b,0xe1b4b1b4b4b024d,0x4b31b34b4b6b4b4b,0x7394b74b1b4b7b0e,0xb4b37b74b70b4b3,0xdb11b7773394b737,0x70b90b9071db51b5,0x7a769872b92b9877,0xc1b01b01b0b1b69a,0x18f1b221df121df4,0x77991e79977b3f1b,0xe1b321df1b91e79,0x21df9799779970bf,0x6e7db1b1bdb99774,0x66679799792e7979,0x20e0b2a711525211,0xa9666822b92b287a,0x57f0228f57f1e6a6,0xb2771221c14df20,0x2bf1e69666292772,0x710b12f3fe2f3bf2,0x1921df1691e67191,0x70b71e69777971bf,0x88892e697971e60b,0xb2b717b57b57b17b,0x2b7b882b70b7b0b7,0xb69a8a867b882b7b,0xdf5b07b05bc21df7,0x775b7b7bd21df814,0x89887b7b88777b7b,0xb75bc0f5be21df98,0xf21df987b7b877b7,0xbc0f7b031df7b988,0x87b77b7788787787,0x2212189897b87b2e,0xc2221c22121a42df,0x220222c12df2221,0xb03e2332df5b222c,0x155122432df1b229,0x21b2122174427332,0xb6b6b1e25c222022,0xaa3df1b1b11b1bbb,0xe1bf53df1b1b11b1,0xb163df0e1b793df0,0xc1b02c01b0c00ebe,0x1bfbcbcbfbe83df0,0x4773371551001b00,0xeb200222177174,0xb331df69f231dfeb,0x63df111ba3df1111,0xe41e51561a1a1612,0xf11101112e3df416,0x330b1e5151e13e3d,0x1515202231df1e42,0x3e4ae5152e12e43e,0x2d4c4c2d1e43030b,0x2b2b4e474363df4c,0x2d92d7792d942b4,0xe49477b7b71e44c0,0x6b00331df2d772d1,0x2e740bee4544544,0x4e27002d495e47b0,0x3e2014df02200220,0x22121414df02200,0xe20222514df22121,0x700525151211e204,0x424920000b232392,0xc111209221212142,0x15153e1063df1111,0x198112b12b2b1e17,0x4c151511161a1a16,0x1b1e1202723371e1,0x7531dfce172e1202,0x1e01e130371e1303,0x666e53df1111c4e1,0x2b12b111a15151a1,0x11166aa16a1e681,0x723371e1214df111,0x3f25bf666966292,0x613e611191172e12,0x6937397631df2e16,0x97971e6373766696,0x53df1111c11192e6,0xe42b454542b4414d,0xa1a16194142b42b1,0x14114df111011161,0x1df1e11e423371e4,0xe49100fe41420283,0x131e15e430371e16,0x331138336f1df331,0x55443e1df5b331c2,0xb303133143441435,0xb473330b33343441,0xb44431b302e342b2,0x45b3344431e40035,0x85b3c42df5b5b823,0xb5b21c25b5b1c25b,0x5c5c002002b12df5,0x5b09b05b5b2cccc2,0x5b7344300232df2c,0x8382b2b8775b30b3,0xdf05b00e5b0c5b38,0x5cbbbb5bb6f6b650,0x3f2cbbbb0e5b05c0,0x13833933df33113c,0x3d2df33b03df2331,0x331434445544d2df,0x7334344ef2df3031,0x38430e2b4430b333,0x44438f48f332c03e,0x4344a5f344400373,0x1b0c80c348334443,0x3df1b0c80c3da3df,0xc0c893df1b0c0c95,0x73df000ca53df1b0,0xcfbcbcbfb0c0c005,0x873373443002c000,0xb1b5b5b388382b2b,0xdf1b360df5b005b1,0xc0e0c0eb00c0cf31,0xb0b3ea3df0b0b32,0x4630b30b363b53df,0x46c3df40b454551e,0xdf0b03000b340b1e,0x1e4a5f433b3b31e3,0xf31df1e470b3397,0x430b330b3484b6f0,0xe40bce43b3030b2e,0x3df3231e49430372,0x44113033033113c5,0x3313314344143555,0x4330037f3df03300,0x2b2b41e3433d50df,0x334443435e41e34,0x1215516167216564,0x1113b4413b115512,0xfc2823371211fc10,0x124b24b661aaa262,0x13b3b4b111ad1e12,0x161674b1656170f1,0x13b115516d16d155,0x24b4b6d101113b44,0x1df141df4b2341df,0x684b7b8733714b24,0x1224b111661aaa4b,0x614b113b3b114b11,0xcc6e272262672262,0x21225c202225c202,0x26aa6827b2733212,0x225b5c1e21b222cb,0x67eb76fb66b6b2cc,0xbebfbebfb7eb76fb,0xb0c00fbcbcbeb00f,0x4b1dc1beb00fbcbf,0xaa687b7b8733714b,0xc0ccbfb21b1b2226,0x6155121210ecbfb0,0x413b172165655161,0x1e12115d101113b4,0xa66127b282337112,0x113b3b21b21b6aa2,0x224d20220f6e215d,0x226260226264d202,0x22121215e21b2227,0x727220f225b4d99f,0xb227286b6b0b2323,0xca2a6a626f40df27,0x13b115511b11b12d,0x516161b101113b44,0x24b21b2274b16565,0x4b113b3b4b14b2e1,0x6a6167b84b837371,0x91df24b55311a4ba,0x61df224b5500b230,0xdf04b4441e01551d,0x330fc13b3b1971,0xb30097031e07330,0x4b441df36b031e0,0x553000fc1e07bf7d,0x4bdb4b550113904b,0xbb1df14b55501db,0x3b1eb1df04b4441e,0xd41df6b0004b13b,0x30b31e0a41dfdb0,0x330b30097031e097,0x30300ab04bdb0db,0x37f1df331130004b,0xf6b331c2331130b3,0x41e3113555312e1d,0xd313316e1df5b344,0x730393330b2e3031,0x36b36b331b302e3,0x6b396b90b2302e30,0xb6b21c26b6b7270b,0x6b5b002002912df6,0xcc2132df5b6b02c0,0x6b73003005c5c2cc,0x37737007976b30b3,0xf8bf09b00e6b9b6b,0x6b9b05c05cab9b79,0x130b33a33df33113,0x1d2df33c03df2331,0x34441e315512d2df,0xe3037313319f2df8,0x339b03e397332c05,0x41df3336b741dfab,0xdb333941df330038,0xb1c4c0b94c90333,0xc9774c0b4c0b4c4c,0x7770b770b97970b4,0x907096e797970e0b,0x976b441df6b841df,0x6b1b6b1b0b770b79,0xdb0b977b5f0b7997,0xb70b9792e7db1b1b,0xb1b391b90b1b370,0xe1b993df0e1b7eb7,0x473df001b553df0,0x3df0c1b02c02c0c0,0xebebfbcbcbfbd8,0x7971b30b31b73003,0xb1b1b9b6b3773700,0xeb0eba6fc5f6b009,0xb0b31b3df0b0b30,0x3630b30b363653df,0xc3df10b353550b31,0x7b43440b00b30033,0xb390b0bed3df90b,0xb37bf00941df330b,0x5f90090b0b33b5f0,0xb02e390b38bf00c,0x302e30b3030b0b3,0x30b0b3037b0303,0x553113db3232e00b,0xe311355531113553,0x313316f3df034441,0x33303e3db0330030,0x2e3033302e303030,0xf14b555016b224b0,0x4b5535500b034c3d,0xf04b4441e0104df0,0x36b05d13b3b1a04d,0x303972e04b6b3330,0x1e0397000b33e00b,0xb4c0b4c0b0005d,0xc002e0b4c000b4c0,0xf0010f1c00e41df4,0x9b0b080df1c0b10,0xdf0f41df0b1e09b0,0xf00b2e04d0df080,0x9b000b2e01]) (by decide +kernel)
def n34_d8_2 := decStates xRoots6 wBank 10 48 [0x22bcbf1987f4947f,0x280397e0880e5e80,0x10072fc3901cbf0,0x60b80e5f80a0397e,0x340001cbd008072f,0x5f82a0397a0000e5,0x4bf040072fc3101c,0x60fe2d00e5f83a03,0x7f06c7f0001b2bcc,0xe25f8083897e380,0x416cbf000252bc02,0x915e010b65f80,0x2fc121dc00048a70,0x45f8022117a02084,0x38bf0500e2fc0210,0x717e0201c4f8720,0x40e2fc01038bd010,0x101c5f82e0717e02,0x10038bf0c40e2fc0,0xb40717e0e81c5f8,0x62bc671f4090389f,0xb0fe0002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_2 : LevelN true n34_T 8 n34_d8_2 := n34_g8 (decHints n34_P 3631 [0xfdb1cab1cdb28fab,0x15ab5050df11c33d,0xb987a70b0b00ba71,0x12e6a6a666872b92,0x9770b0b71051dfdb,0xb1abdbdbab1e679,0x180f1691e6719171,0xb770b771e61e7ab,0x21df7b3e697971e6,0xb33dfdb1c7b1cdbc,0xb002b017b505017b,0x2b02b2c0882b70b7,0x88869a8a867b9898,0xf7b7b97db00451df,0x988982c00987001d,0xb07351df2c02c02c,0x980f8f99002c0007,0x7778879809082e0,0x9802c08008087b70,0x13dfdb01ab080090,0xcbcb3e0eb01b0007,0xa83df00983dffb00,0xbab851df01b551e0,0x3b3bab04406bf4b4,0x500ab0006c0ab5af,0x3fe5155652df1c5,0xd111ad11e46b16b1,0xf6b371df1b101c1a,0x2211e41c26b2061d,0xb15b5b11e42021b1,0xf225b1015e46b001,0xd2720d271e2262d,0xd20d002df22271e2,0x3b4423c215512220,0xc1e2271df2021221,0x222461df22fc2221,0x12117c120d2229bf,0x61aaa2623d282337,0x515ad112121b2db6,0x1113b441fc14b115,0x3b2fc1121171df10,0x111ad112abf12112,0x1e23b2df2270f1db,0xf222cc1e20202020,0x1e26c0226c02032d,0x42fc24b2155251c1,0xe268f1e202122104,0x6c02e2861df2203,0x17153c54cfc25750,0x23c4cfc273c3c73c,0xc7773c3c73c9c777,0xdf3c1b3cc43dffc3,0x1fc5553c14bfcd43,0x3b13b443b22361df,0x3c3c961df00fc13b,0xc2fcfc2061df3c6b,0xffc3c68fa61dffcf,0xc9c9c3cbbf3c3c86,0x1aa5aa2665441dff,0x623d282337121166,0x1260f260f661aaa2,0x4b1261df11555112,0x1cd101113b441fc1,0xcbf111223b2fc112,0x570f160f111ad112,0xf01ab15059b9b250,0xb3e0eb01b000bd2d,0xb020883dffb00cbc,0x5550100a83df0209,0xfc4b4bfc161df11b,0x1b002213b3b10440,0xbfcbf461dfa61df0,0x51e0d5f78f02002a,0xe5a55aa9e5ad5515,0x427d2fcad121c213,0xad170f270f2ad11e,0xd2e43b13b120278f,0xf51df3b10ad1555a,0x70f3b70f3bad11e4,0xad19e47d00fcad1,0x5ee2df5570f3b010,0x571dfad9e52f3df5,0x1df771df86fad67f,0x1df00d5f1e49bf10,0xc51dfad871dfad86,0x51df00add51df2e4,0x51e47bf00d6f1e4e,0x20215550de505515,0x1e42201df2bbf1c1,0x11e4010120201221,0xc7c11e45550111ad,0x121101015e41e017,0x661515e04df12665,0x61aaa262fc282337,0x2211121280f241f6,0x1f111ad115151121,0xdf101113b4413b14,0x70f1e170f3b3b051,0x5f04dffc25050070,0x773e070fc077250,0xfc01b3e0ef3dffc0,0x5151301dffc218f2,0xb3b10444e0d6ffc0,0x3372233fc1e0fc13,0x22324b27df3df222,0x322324b24b0b3229,0x71df2251511e2fc2,0x71df3b224b4b2227,0x2d71df122124424c,0x6520202330121120,0x26661515334df126,0x2111212020661aaa,0xd1151515ad112112,0x170f11fc4b10111a,0x52524e1010111404,0x2b20072000b20011,0x25061a2a261022b0,0xe71df11221152000,0x122120202401df2,0x1010101010102020,0x17c7c12e0101101,0x1e601011e010011e,0x67f252aa70f16b7f,0x920b3b0b293ba155,0x81df3b9243b4293b,0xf6664d3df203b020,0x81df1381df1666b7,0xb2581df1167f224,0xe1f2681df2ec23b2,0x13b1ebfce670f662,0x3b3b13b13b13b13b,0xc2f0b881df3becec,0x2a1666ec3bec3b0b,0x20b3b0b273ba1525,0x666822b3b2b283b7,0x181df3b1e6a6a70f,0x12211ff3df203b02,0x6662ec23b20b2fc1,0x204f2781df1e670f,0xf1e63b13b13b13b1,0xbecec3b3b13b1670,0xb1e60bfc0bfc1e63,0x2e170f2e6ec3bec3,0x20b4b0b257115252,0x9261822b4b2b2875,0xbf4b66f81df1a2aa,0x2211bf3df204b02f,0x2127b27724b27711,0x14b12f1f2d81df12,0x1911e81df1714b17,0x17719777974b14b1,0x7b77b717714b74b7,0x2dff02df35257171,0x12df2201c2350576,0xcccc021e022007,0x33715513e0e22df2,0xe5f0e5f177104407,0xb35053e05c202000,0x33dfab35055b3df1,0xeb000533df01b04,0x783dffb00cbcb3e,0x7191df11b555013e,0xe0e5f17710440733,0xb39700eb000e5f1,0x15353a160b60b397,0x3970b3474397666a,0xf16662cf660b3070,0x971c51df3b3b591d,0x691df7ecec770b33,0x667660cff2f791df,0x11311391dfbe60b6,0x37373b13b1713b13,0x5b0525ec7ec73737,0xb2201c20505f72df,0xccc02225c06b0005,0x9b000c22df200c,0xb4b7155100d22df0,0x88102b2b22b80274,0xe02020005b2205b1,0x505bb1e05b005b2,0x3dfab05059b3df1b,0x1b000033df01b0f2,0xdffb00cbcb1e0eb0,0x74b4b715513e0683,0x5b1881800c0e2b00,0xc3e05b0000c00,0xf998ab3df998000c,0x8a45454a4646d23d,0xe098666970b80b79,0xe44cf41e61d3df91,0x1df92e49470b0b71,0x45e6466991df00f9,0x70b2e49ee44e64,0x2a1df9449444940b,0xb91441646e91df9,0x63a1df94a1df990b,0x1d51df44d91df11e,0xf14f3cf5cf90b0b9,0x4141415e6966a91d,0x144198980b90b941,0x4198986664667878,0xdf1cf1e670b0b714,0x64141b91df24f6a1,0xb70b71e64141691e,0xc226267c22622e60,0xf2202025c26b4e27,0x11255521220202f5,0xe2026aa604427332,0xe57c55155003e202,0x15557c2e5ee2df1a,0x374e1a1a1112e41e,0x200026cf1e11e423,0x1e15e430371e11e4,0x7cab06067c1b0606,0xb01b000a23df01b0,0x513e0283dfcb2e0e,0x226aa60440733715,0x525cb000200206cf,0x20d50d5462df6d0d,0x1dfdb0d21c20d0d7,0xdbd770d0b70d0daf,0xff1df20d7770d270,0xf16d5550d14b4b22,0xb13b443b3c6d9b1d,0x6d0ddbab006d13b3,0x20d20d0d224bdb4b,0x515282df1db6651b,0xfdbdb21c2dbdb661,0x3d3d8733711be02d,0x3b111661aaaf0f68,0x14b18b1df1155511,0xb1ab101113b4416d,0x111b111221f0f11d,0x17fa8f6c6c2f0f1,0xf6c6c26c26c0126c,0x6c06c06c6c0412d,0x6c206c6c206c0bb0,0x1aa1df226c212002,0xb202ca1df2da1df2,0xdf26c229a1df2e2b,0x3e202bb297f2ba1,0xbb26c226c2020202,0x52bb022cdcd2bb00,0x12150558fab052,0xb000512dfdb021c2,0x200cccc021e05c06,0xab555010022b22df,0x406d4b4b6d7b1df1,0xab0db0ab13b3b104,0xb00ab026c0023e02,0x5e2df55ab2021e0a,0x101fe5d03df1c555,0xb1df15551556f2df,0x11b1df2e40b1df14,0x1dfdb019b07cf02e,0xe4db9afdb3b1df2b,0x6b1df0db17c7c11,0xc7c11e49a1dfdb00,0x7c1015e4db00db17,0x53c53b3df6d3c575,0xc453df6b3c3c773c,0xc3c413df313df3c3,0xc3c73c9c773c0b73,0xd3c843df0b3c7773,0x43b0d6d15514b4be,0x6d6d13b3b13b4,0x3c3b1dffa1dfab6d,0xba1df9cf6d4b4bdb,0x65db6d9c9c1b2e3c,0x661515cb3df160f6,0x60f2173df260f60f,0x37160f613df513df,0x1aaa60f683d3d873,0xd14b115513b11166,0xfab11001e13b4416,0x22111f0f60f1ea1d,0x505f0f11160f111,0x1ab15050c3df1b,0x713dfdb00a93df1b,0xcbcb3e0eb01b000,0x555011e0583dffb0,0x6d4b4b6d8a1df11b,0xb6c0ab13b3b10440,0x241f41f3e0ab1e0d,0xdf813df41f2934df,0xdf141f665180fa13,0x3d87337661515314,0xf111661aaa6d683d,0x512216d11bfdb141,0x80f1115631df1151,0xb101113b4413b111,0x1b006d1e14b3b3ba,0xb13dfdb00a34df,0x1715054c6d0505,0xb00773e077004c0b,0xbdb6d0db004f3df0,0xd15051ab0db6d6dd,0x3b10446e05531df6,0xb4b06d4b1e04b13b,0x4bd13dfdb4b21c24,0x50b34b54b573374b,0x4b7b7ac3df4b4b53,0xdb330b34b7974b37,0xb1224b0d0e4bdb4b,0x4b4b54b515cb1df4,0xc1df3b0e4b1b34b3,0xab13b3b13b444b41,0xdb02b34df2004b00,0x651e0733010e13df,0x1aaa06661aa5aa06,0xf0f11dbdb1011166,0x1151f0df11515122,0x6df0f116d4b11101,0x110101110040410,0xf13df913df002020,0xb1df21e020002ae0,0x2a7f29cf0202206,0x202020206c3e202,0x2122ccf012202202,0x20022002cdcd22e0,0x5022202002200200,0x1c801df1cbcf06fe,0x1c83f83f3c1df1e4,0x3f4c1df1e49b009b,0x5e49b009b99f83f8,0xdf081df3b83f009b,0xf651df3b2c3dfec1,0x50a1606cb2df9c1d,0xf0b3b0b0b93ba150,0x693b404093b9fc1d,0x51df008cf16ebf4e,0x5c1df0b0bcc1df1e,0x98f0dc1df3b003b,0x2e6f0f666c1df76f,0x10166606e6391df,0x3b003b0110110101,0xdf3b1e00b000d1df,0x2dfdb1c3b1cdb181,0xb0b73ba15050a1db,0xb02b083b76d0b3b0,0xf14e6a6a066683b2,0xb0b6d1f51df00fc,0xb6f0f1e63b003b6d,0x1018c1dfab0acf0a,0x10116f0f1e601010,0xd6f0f1e63b003b01,0x606661e01e60b006,0x1e]) (by decide +kernel)
def n34_d8_3 := decStates xRoots6 wBank 10 48 [0x1044bd8a87f2c07f,0x3c0897e028225f80,0x34c112fc02044bf0,0x6208225fa700897e,0x7c13044bf000112b,0x5fc560897e080225,0x112fc111fc57044,0x48225f0de0897f16,0x7f0dc7f008372fc0,0x17e938fe958fe560,0x42bc02050bf00414,0x285f82a0a17e0002,0x2d47f008642fc2d0,0x60108a5f8022297e,0x7c15114bf000452b,0x5f8041c97e0119e5,0xbf009262fc2d0e4,0x217e110085f80202,0x42fc59010bf0140,0x85f94e0217e0f0,0x20109f8b4042fc17,0x10085f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_3 : LevelN true n34_T 8 n34_d8_3 := n34_g8 (decHints n34_P 3151 [0xfdb1c4b1cdbfbf4b,0x50115050118b2d,0x872b02b087570b4b,0xb71001e161a7a761,0xf0ab1771700774b4,0x10101dcfab0dd1d,0x10111911cd1df101,0xb700771771700701,0x101171011e017014,0x2b12b11171110b3e,0xc3df1161a1a16181,0x25b2336b11c1e10,0x2fe1200021b1e12,0x1e13031b1e13035b,0xe15552b5551e11e0,0xe15554e2df9e1442,0x445b2336b9e14142,0xb2a1f1b1c21b1e12,0x14131b31b1e13445,0xdf1d6b1e145b45b4,0x70b0b776b3c3c204,0x1b6b0b770b79c9c7,0x441d221551331b6b,0x6b6b001d11d1d15b,0xc2332061df3c6b3c,0x5b1d1ddbf1b6b9c9,0x7dddd745b2e46b1d,0x5b16f8816f42b2b4,0x31d455444a63df00,0x5b5b11d1d1421d3,0x45b0e1dfdb5b0ecf,0x2e045b45b440023e,0xceb1b1bebbd2df1b,0x1bfbcbcbfb0c000,0x1d331d15510001b0,0x1b2211d1d15b445b,0xe6f4e1df200201b0,0x9c1e132e10b313c1,0x15351d1b11b2e171,0x1115511b6b2316b1,0x1e13031d1e13441d,0x1412b1e431d1131d,0xf102e11e414171dd,0x40021e4154546b3d,0x5b1e1411d331d455,0x145b1445b1e4db00,0xb11b14e2df110010,0x11104e16b3df1011,0x211b11500051b51b,0xb1d331d1551201c0,0x1a1615557e15b445,0xb111ee2df51561a,0xdf11101115e49111,0x33dbf2e5153e1eb3,0x15200024e1df1e42,0x1e49e52e12e41e15,0x8145b3e43035e1df,0x1d17b1614df7b5b1,0x4771d7b4c7b5b788,0xb0b880b845b0e2b4,0x21d4445bfb3df005,0x54540045b5b1d25b,0xb001d11d1d1435e4,0x1b005b42d2d3444d,0x1d1714df1d1b1717,0x1d0b4c0b1b7771d1,0x1b0b770b700777,0xb1c1d21d01b01b1b,0x151001b1d2b3f1d1,0x5b441d001d5e1df5,0x14b130033311d1d1,0xb2e1dd17b173135e,0x5351d2316b111b11,0x35b1e15151111b6b,0xc131e13445b31b11,0xddd745b443031b17,0x4805b1010001017d,0x88140df845b0e2b4,0x25b4445b1e0140df,0x1e454540045b22e0,0x411d01405b43031d,0x110b111511e5401e,0xa161442b42b44471,0xc3df111011161a1,0x1e11e42331d2e515,0x11e400fe5200021b,0x1102e15e43031d1e,0x107e101011b11b1,0x1b2000210110c3df,0x31d5152e15000505,0x304e3033e1404030,0x1310331310302e30,0x36b0030331c3df33,0x3401e30351513323,0x1c2307c33131314,0x2e202026b26b2,0x250522520201c02,0x2002202202020202,0xb5b22e0522520200,0x5e0200200223e025,0x3e02220202020022,0xb1bebab1b9b1b005,0xbcbcbfb0c000ceb1,0xb0111b0001b001bf,0x1df1b331b851df01,0x1b2217c7c11b009e,0xfbe1df1b1b20021b,0x19b15151111b1bb9,0x2b12b11171110b3e,0x51511161a1a16181,0xb1161df1e10c3df1,0xb1e1202ae1df2331,0xe1191df2e1200021,0xe1303ce1df8a1dfc,0xa2e11e01e13031b1,0x110b111666a15151,0xa1e6812b12b11171,0x3df111011166aa16,0x2331d1261df1e1bb,0xdf6667c66260f25b,0xb80df3e1212f20f1,0xf31d1e16613e6111,0xb1e631d31d1e6360,0xb47c2e660f5b60f5,0xb1114142b454542,0x61442b42b4447111,0x3df111011161a1a1,0xe11e423371e4147b,0x91de4142023f1df1,0x4e15e430371e16e4,0x11715153e14c1515,0x61a1a161812b12b1,0xf1e12b3df1110111,0xe129c2723371361d,0x97be172e121b21b1,0xc71e137371e19373,0x33df3df221e19c79,0x212218442721551,0xf7227272e23e2df2,0x2df1b3e27722670d,0x232e28f1dfdb2220,0x229f1df2222f2723,0x1bebb24df1bebdb2,0xcebeb733df00eb,0xb00ebfbcbcbfb0c0,0xb0b720d0d28c1b1,0xf1b2227727bdbd77,0xdf1beb1bebeb461d,0xebbf1df21b1b2940,0x2922d3df2620b0b2,0x33df192525592126,0x992974247929978,0x9f1df2e2fa3df902,0xc7f0b0b29729bf22,0x13f2bf1df2bd270b,0xf1dfbd2720b27722,0x5c1df2df1df2972e,0xd20d2720d2720d2,0x33bd7bd70b70b2e7,0x5521112022022112,0x221c8f442ed21125,0xb2223234e2ab2021,0x2220d2e272bd2720,0x3c1b15514b4b221b,0x1b13b3b13b443b,0xd1b552550d70d21b,0x224b1b4b1b0b3df0,0xd21b20d0d20d21b,0xd2bd70d70b70d70e,0xeb2270d727102df0,0xf00eb9beb1b00b1b,0xfb0c000cebeb633d,0x8c1b1b00ebfbcbcb,0x77eb1b6bf1b402df,0xdf1b7ef0dfeb1beb,0xeb5c1beb77eb7940,0x51bebeb502df2e1b,0x44471d120b0b728e,0x262a2a262442b42b,0x3e58a3df1b02001c,0x1b1e23e420e0b21d,0xb21e400fe520002,0xd2025e40b001d20b,0x2214273324553e41,0x27242442e2df2021,0x2c03e28420e2b447,0x4422444902dfdb22,0xe042447af2444024,0xc1b0c233df000c2,0xcfbcbcbfb0c0ceb,0x7dddd72442002c00,0xc00c22288282b2b8,0x40c8af0c2c200202,0xe462923d3df26244,0x792333df49454551,0x20092494970b20b,0x1e47af41e27a3df9,0x42028af2e4942927,0x3b20292e4723b248,0x21123e4900700fe4,0x1425554411202202,0x20202122142ed332,0xb44020242444242e,0x425e41e28420e2,0x33df000c9b0c002b,0xbfb0c0ceb0c1b0c1,0x2df002c000cfbcbc,0x880c7dddd71b00c0,0x5b5b0c880c2c02c0,0xdf0c2c5b005b2c0c,0xbdc2c0c2c0c0cd02,0xc23df00fbcbcbdc1,0xfb0c00fbebfb1bfb,0xb1b1dc1bcb00fbcb,0x6aa683d3d873371d,0x1b20ecbfbabf1b22,0x513b1cbfbcbfb21b,0x1113b4411b14b115,0x1b16565516161b10,0xb21b2211b116a3df,0x7371b11b11b2e121,0xa1ba6a6163d83d83,0xfb0ecb0acbcb11,0xfbebfb1bfbb23df,0xc1bcb00fbcbfb0c0,0xceb33eb15af1b1a,0x221ecb66fb0c3d3d,0xfbcbfb21b1b2cbfb,0x5112022022cbfbcb,0x1221844273321552,0x225c26b2e2bd2df2,0x3e2112df5b222c0,0xf2204e2a8fab229b,0xbb9a1dfdb2e2312d,0x1c222112022522bb,0x323df202123df332,0x26b4e2423df21221,0xe284f5b222c0225c,0x202e2a8fab226c03,0xaa1dfab2e2612df2,0xd6bf14df5c6bbbbb,0xb772023df3c3c6b4,0x70b79c9c774c0b20,0x220026b5ceb6b0b7,0x5c2cccc25b005c2,0x6b25c5c268f6b6b0,0x1b5c812df32f1b2e,0xc1e6b5c5b5cba1df,0x6b853df6b4d6b0b5,0x71c5c25c772123df,0xceb6b5c775c76b6b,0xb005c2220026b225,0xb226b005c2cccc25,0xdf1b5ca12df1b0e6,0x2e00e6b5c5b5cca1,0x27dddd7223df445b,0xf8816f82b2b22b88,0x6b5c2002000c5b16,0x5b5b2cccc2225c5b,0xb2002c3f2c5b09b0,0xbbbb5bd12df05b05,0xc3f2cbbbb5b6b5b,0xd7323df005b002b0,0x885b2c0208827ddd,0xc20020225b0c5b5b,0xb2cccc2225c5b6b5,0x22c3f2c5b0bb0bb5,0xbbb5be12df05b05b,0xc3f2cbbbb5b6b5bb,0x2733212212220f22,0x2cb26aa2a662823d,0x2225b2025c25b4e,0x5b5b1e261f6e2cc2,0xc332122122a22cc2,0x2cc2226625b23d25,0x25b2025c25b6e2fb,0xb1e261f2e2cc2022,0xb22bcbcc9bcc25b5,0xb25b26b26b2e29b9,0xcab6c1b20e9b1e25,0xbb2c5b1b6b6b1b26,0x6b2e25b5b25bbb2c,0xf26b3e25b25b26b2,0x3f224bf25b22c2e5,0x25b5b25b6b6b5b29,0x3df001b00025b5b2,0xc000ceb1b1beb42,0xc2002000fbcbcbfb,0xcc25b005b5c6b6b5,0x22df9b09b9b022cc,0x9b9b1bab29b2a3f0,0x5b25b22c5b9b5b6b]) (by decide +kernel)
def n34_d8_4 := decStates xRoots6 wBank 10 48 [0x7138042fc4f010bf,0x7e00008578000217,0x2fca9010bf054042,0x5f8620217e09808,0x10bf2b4042fc1001,0x217e420085f85c0,0x42d0109f0107f168,0x79203f9943fc5c3f,0x3f08c7f0a87f0a85,0x16e008145f8020c9,0x100c9f028770040a,0x7e018be008065f80,0x1007f008402fc031,0x60f0025f80a0097e,0x7400004af008012f,0x5e8000095a000025,0x4bf04c012fc15004,0x97e140025f82000,0x11fc57004bf0740,0x120097e068025f8,0x340127c6f004bf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_4 : LevelN true n34_T 8 n34_d8_4 := n34_g8 (decHints n34_P 3684 [0x1c22cf3df2211222,0x1744273321551112,0x2022204e2eb2122,0xdcfab229b03e25b2,0xbbb650df5c3e25c2,0x111244244211222b,0x22102b2b27332155,0x20202022204e2021,0x3e202bb022bb03e,0xc22004df22662220,0x7332112555216621,0x662aa2aa26628442,0x25c26b2220ae2cb2,0x1e2b91df5b222c02,0xc1e28c1dfab229b0,0xbb2cc022cccc1e2c,0x3df262002cc202bb,0x2df21262651df25d,0x3df1612df25255a2,0xdf0b20b522df9252,0x9e12df4240929a12,0x2e2283df4bf022df,0x2df2861df22312df,0xf202d12df2d7f281,0xc2042f0024bf022d,0xf020cf2622df2ccc,0x2a91df991df2922d,0x26c1df76f2822df0,0xf6c026c020202020,0x422dfb6f00322d,0x11222bb00bb008bf,0x1255521112552552,0x212210442ed3321,0x2022203e20220222,0x202226c02e202020,0x212225521c1e2002,0x2e20442853df24b,0x2e2a22df1e206e2,0x22df22020202026c,0xc0226c0222cc222f,0x882623df445b1e06,0x5c1c7b2914df7b5b,0x8775c7b4c7b5b788,0xb880b885b0e2b5b,0x1e5b5c25b25c0c5b,0x5b2c6b5c020205b0,0xb5c00bbbb5c322df,0xc09b05c5c2cccc25,0xe5c005c351df2c5,0x22122bb5bc3f2cbb,0x21c22d14df226621,0x2a662823d2733266,0xc6e280f6e2cb26aa,0xb5cab202225b202c,0x650df650df222cc5,0x72723df001b00cc2,0x775c0b0b24c5c1b7,0x7775c0b4c0b1b7,0x5c25ceb1b0b770b7,0x1b1b5c20bf5c1b1c,0xc422df02029b09b0,0xcc25b005c00ab9b5,0xc9b5c005c9b5c2cc,0x1c5c234b4b36b6b2,0xd7b7bdd70e5c0b32,0x25c221b6b35c5c3d,0x2df02021b0e6b26b,0x5b22da1df1b07f52,0xf26b5b005b6b1b5b,0x1b2cccc6bcc532d,0x273371551000e6b0,0x63df06b5525501c0,0x26b06b177104406,0x224e025c20006b2,0x2cccc00732df22e,0x266273321441223e,0x2b26621c22034df2,0xe204e2cb26aa682b,0x29b01e2cc225c6b6,0x22bbbb22203af2c2,0x2662820273321221,0x662aaa26662aa2aa,0x2ac0df221c222cb2,0x2cc225c6b6e203e,0x2202cc2222c9b25b,0xb6b7212525212002,0xb2b22b08275c0b20,0xcb1c9b62a2a26285,0x2e2025b26b25c1e2,0x2020209b0021c9b,0x26c022cc22f5f202,0xc2cccc25b005c6c0,0xbb002cc029b005,0x122212002cc202bb,0x6c1e2bb2021b21b2,0x21b21b1e26c222df,0x2122df6c2e202bb,0x226c20202020226c,0xb2bb00bb6c6c026c,0x2bb026c006c2cd1,0x6c6c206c2bb006c0,0x476b0b20b6b728e5,0x2a2a262442b42b44,0xb3e5cb9b1200cc26,0x29b1e21e426b26,0x25b5b21e400fe520,0x25b2025e49b009b,0x20b0b72125252120,0x85b2b22b08275c0b,0xb0200cc262a2a262,0xe0b25c202022cb9,0x29b2e200025b2,0x2932df2020202022,0x20b005c02022f6f2,0x25c020b005c20b0b,0xcc05bacc5c2021e0,0x75c1155b5cd11a0e,0x5b2b5b85b75c1e0b,0xb12e6a6a66685b2b,0x1e5b5c0b0b5c1cd5,0x4fdb5bc32dfab1e6,0x1980df15c10b1cc3,0x32df61f16cc1e65b,0xb5c0b5cea1dfab1d,0xb1e60b5c0b5c1e60,0xdfab5ba80df61f5,0xfc3fc3f2cbb3e6a8,0x997f32dfbbbb2f1d,0x142df98898bbbb87,0xbb879970e1dfbbbb,0xbbb879bb798898bb,0x778bb988442df98b,0xc2c002b01e878878,0x42df50501ab2b2cc,0xb088770b90b97710,0x8869a8a869882b02,0x87997db00242df8,0x2c0342df2c988980,0xf92e0907c3f2c2c0,0xb0642df00980542d,0x778878008bb02c0b,0xbb08008089970907,0xb6b88908099bb080,0xf16b4c6bcc6b06b0,0x771d42df56b5152d,0x72b92b987770b909,0x42df77769a7a7698,0x9779976b961df6be,0xb6bf42df1b977979,0xf9799779976bd4f1,0x52df1bab9977052d,0x7797e7fa1dfab1b2,0xb137979997992e79,0x1344811155152350,0x2e132e10d130371e,0x2df3e17711162df7,0xdfb52df11062dff5,0x2df37111d52dfa52,0x111c52df1e144fe5,0x454452b44110b1df,0xf0081e1417338455,0x4141717141449c2d,0x2df11872df03e13e,0x24481444a62dfb6,0x484144172df12e40,0x442b1e4848414134,0xe173381441e62df2,0x444f62df8372df81,0x2df9e1711110f3e1,0xfd62df1e1b72df97,0x711444472df4c62d,0x72df2072df1e1233,0xf11141412c4f23f5,0xdf4141114114272d,0x8441e137371e11b1,0x8981881787814419,0x2df1881799714419,0x1112dff4fa72df67,0x1414914772df1414,0xdf18181979718814,0xf2692df26c9b1ca2,0xb1df1e1b82dfa82d,0xdf482df33752df12,0xc3e1782dfbbbb862,0x52df1116a2df3e16,0xdf1e1fa2dfbb1e1a,0x592df6e1c62dfa62,0xe82df233d82df2e1,0xf2e1092dfce12bb2,0x50105e13bb3292d,0xdb511155c82df202,0x104e184487337155,0x11b52df17a2df11,0x62dfb62df110b2df,0x1db111ca2df05e1d,0x4f692df02f82df11,0x5e1192df112e4f0b,0xa4f3392df2b1dfdb,0x1e1bb46fbb492df3,0xfa8f1b2dfda2df6c,0xf16c6c1892df792d,0xdf8f0df4a2df852d,0x82dfbbbb962df582,0x2df16c6c117c7c18,0xf1dfb01df8a2dfa9,0x1902dfbbbbc92df8,0xc16c16c16c117c7c,0x2df1c6f11f92df16,0x117c7c138fbbbb1a,0xdbccab0005017cbb,0xb1150501155992df,0x2df0bab0b5a2df7a,0x82df2b02b08ab768,0x1e161a7ca7c6189,0xdfdbe7fdbb92df10,0xfab17c7c1db00d92,0x1b2df0da2df0e92d,0x10101a8fab005f0,0x111a9f110a2df101,0xf002a2df6c0116c0,0x3a2dfab17c7c148,0x741dfab94f0ea2df,0xf0bb09a2df017c01,0x7c7c117c011bb066,0x1b1beb1b1b000500,0xdf0cab02c0ab0ceb,0xfababfbcbcbfbc72,0x3c2df01b000e92d,0xab402df33ab111b,0x22217c7c1c02df0,0x1011dd0df1c2df20,0x12b2b1e171110b3e,0x1161a1a16198112b,0x33fb2df1e117f58f,0x2ab1e12020c2df2,0x3032c2df00fe1200,0xe11e01e1303ab1e1,0x3c3c575171575172,0x2e74c7fc2df71d6b,0xdf5e7460df7ec2df,0xb153df1bdc2dffb2,0xa92dfb92dfd82df1,0x8448221175557133,0x3c6be42df0071881,0xf0d2df7723326b3c,0xf77bc2df7ac2df33,0x41df7773b1dfcc2d,0x452b2b42b2b54448,0x80e2b441e745b445,0xc07d2df0c2df2e84,0x92dfd92dfe82df02,0x4273381485551e4c,0xdf80703df0881881,0x4445b444142df242,0xd2df445d2df84002,0x159b51ab1484846,0x1b1beb1b1b005051,0x2df02c0dd2df0ceb,0xbcbcbfb672df0c07,0x82df09b0cd2dfabf,0x551b1000e92dfabf,0x88184487337111b5,0x2df20021b001b221,0xd0dfad2df9d2df8d,0x1a161555dbdb6cfe,0x491110b11151561a,0x3df01e1772df416e,0x1f92df0a2df1e10f,0xe4233ac2df15e53e,0xe1515200028d2df1,0x5551555152e12e41,0x4551555155545554,0x5551e43036e2df1e,0x3e14144e1a1aa111,0x3372e11c7e1aa11a,0xf117c17c11124482,0x54f64ff03df29d2d,0xf2e1555114142e12,0x117c17c1113448fc,0x848447c144113737,0x115557c1117c1114,0xc52df1ae2df11a1a,0x2df172df44f2df41,0xdf13f2dffe2df127,0xdf7e2df1092df192,0xdf1481df381dfe03,0x9f1dff7fbe2dfbc2,0xfad2df7af445d2df,0xf85f52f013df0f2d,0x591df1ce2df1312d,0xd91df4cf45f2df41,0x48e2df8cf11f2df1,0x2f2f2df9e2dfa5f4,0x429f4de2df941dfd,0xe14146e19b1e1555,0x3cc2df2e11c3e106,0x2db1e12446d2df23,0xf5554e1442e12000,0x1303db1e13447f2d,0x145b441e14040414,0x181124df8003df18,0x2b4474c72d1e7888,0xf2df2c2df2e8480e,0xf2a2df292df02c08,0xd21df285b4441a2d,0x1845454004877f72,0xf2df448e2df82e45,0x1df0081881434447,0x1d1b008488344445,0x71224df7203df171,0x4e702c0bf2df5e71,0x392df09b0af2dfab,0x7271b001b3a2dfab,0x221df7121df213df,0x6e2df515100daf72,0x4800dbdb779e2df7,0x14b1300333188184,0x1424df7b1173135e,0x1324df1b3e110f71,0x1116b6a2df7a2df1,0xf113df25353fc2df,0x1ae2df11515111e3,0xe134481e14b1df11,0xdf5e323303103df1,0xe3973306f7b33262,0xa2dfdb33d24df1b3,0x143f232333233328,0x3db333be2df33515,0x33134434303df833,0xe745b44303403df1,0xb448081010001011,0x492df2e02e8480e2,0x2e0285b4449a2df0,0x2df8444545400482,0x1408430384044de,0xb111511e5401e418,0x42b42b2b1e471110,0xb01e161a1a161941,0x3713e517f58f1e19,0x2bd2df1e11e423,0x513e5ee2df17e520,0x15e430371e11e41e,0x11f52df11b11102e,0xdf08e1972df01100,0xd2df111058f01ca2,0x112505002522e02c,0x51117cf05e1fe2df,0x3037303af2df5051,0xe2117c07e14042e0,0x2df02200224d26b2,0x2da2df022003e2a7,0xd2df1c2e23b2df2,0x200203e20202eaf2,0x6b1df02e20f2df2e,0x3df2df2752515121,0x3df2000e41df232,0x7c2212121424246,0x3e39033005e3032,0x1033131ea2df0330,0xf0033304b2df3313,0x332f2df332331e2d,0x1e3035351513103,0x11307c3313131434,0x62df111324df3e10,0xf872df1e12c01e10,0x117fca2df7e1b72d,0x233dc2df2e1a03df,0xe2df1e12027d2df,0x7e13f2df8e120002,0xdf1e13038f2df7cf,0xc2e11e01e1303cf2,7]) (by decide +kernel)
def n34_d8_5 := decStates xRoots6 wBank 10 48 [0x607c012f420004b7,0x103f0103f8120097,0x1cc7f2d07f0887f0,0x6588fe400fe298fe,0x14bf008a82fc611f,0x297e0000a578040,0x4052fc1f014bf054,0x680a5d85a0297e04,0x4a1fc2b1fc241fc1,0x17e0119a5f9a43f8,0x62fc00078af0081e,0x2e5f8049997e0a83,0x5cbf07c172fc020,0x60117e1682e5f812,0x22fc4e008bf13,0xa8045f8000115e0,0x41f008bf344022fc,0x78620117e098045f,0x3f238022fc10008b,0x17e170045f83a011,0x5a008bf21002]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_5 : LevelN true n34_T 8 n34_d8_5 := n34_g8 (decHints n34_P 3489 [0x111424df111411e4,0x12c09e19414162df,0x13e4fa2df0b2df1e,0xdf1e11e4233ec2df,0xf2df17e420002dd2,0xbf2df1e17e413e44,0x52df1e51e15e4303,0xd52df16b1652df55,0x3df02e1472df2e4,0xb26b515592dfdb1a,0xe52021b12211e426,0x5903df3e5803df17,0xb001b15b5b11e41e,0xdf201c25b1015e46,0xdf02002e52df2113,0x692df020002e2572,0x20202b2df21b2df0,0x13dff03df0202020,0x200020002020220,0x2cdcd21e05052252,0x225e0200200223e0,0xe51e022202020200,0x9f0df0bdb76b2df8,0xf442b42b4447db0b,0xdb6dbafdafd6ab2d,0x92dfdb000913df01,0xf313df5e517f58f7,0xafaafd13dfdb413d,0x513df5e4af1dfdbb,0xe02dfdb1efd613df,0xdf0913df0713dfdb,0x12df412dfdb00f13,0xfd813df1e400fe55,0x5e4db00db141dffd,0xdf7b2df1e5fd00db,0x1e4952dfaf0dfc13,0xdf082dffdfdbb2df,0xf992df0f13df0eb2,0x13df1e400fe5892d,0xb13df241dffdfda,0xe13df5e4a41df0,0xb3e151119b151fd,0x112b12b2b1e17111,0x5151e161a1a16198,0xf1111c1117f58f11,0x1202223df233023d,0xf8e120002423df1e,0x23df7b1df9e1523d,0x1303723df1e13036,0x5a5556661e11e01e,0xb444720e0b27755a,0x7c66a6a666442b42,0x73e5382df200027c,0x2a23df3e61e420b2,0x41e5651e65e52000,0x1e41e60b0071e61e,0x1166651a1a1511e6,0x12b12b11171110b1,0x1011166aa16a1e68,0x371111c11182df11,0x67c1e62680df2823,0x3e65e1263f2c23df,0x637388b1df2e1661,0xdf81e6373767c1e,0x2b3e51e6680df868,0x4770b90b977552b5,0x8a86994942b42b1e,0x1e0f23dfe23df69a,0x7799773e5e72df5b,0xe0033df9889493e4,0x8871e49400fe55b1,0x80091e492e490077,0x111414542b42b454,0x142b42b1e471110b,0x11011161a1a16194,0xe4233712e4d72df1,0x11e4202233df1e11,0x5e413e4333df18e4,0x8e51e15e430371e1,0x42b444730b30b313,0x3df363a3a363442b,0x662df562df030043,0x37731e47733773e5,0xfe5712df1e0533df,0x35e430371e31e400,0x53e151114c151730,0x112b12b2b1e17151,0x11011161a1a16198,0x3371111c11362df1,0xf2733df1e12bd272,0x3df3e191172e1253,0xe137379b1df7e183,0xe1bd7bd71e137371,0x321df1beb0b1beb1,0xc000cebeb1b00eb,0x42df1bebfbcbcbfb,0xb1b1bab1bab8c1bf,0xb1b777ebebe33dfe,0x1e1b5c1beb77eb7a,0xc9beb7eb7ebd33df,0xeb1beb0b1b0b0074,0xfb0c000cebeb1b00,0xeb09b0ebebfbcbcb,0xfb2df8c1bf42df1b,0xb0b4c0b1b71b3c3c,0xb0b770b79c9c777e,0xeeb1ba61df1b5c6,0x3df6b1b1b6bc1f1b,0xe0b1beb1bebebf3,0xc1760b978d3df967,0x7474797997195753,0xf0b052df90709979,0xac2df0b581df243d,0xbdbf86f3c3cbc2df,0xc9c7970e0b643df0,0xf72f343dff33df79,0xb743df0b1e7812d,0xb979c543df9c797,0xb3c7cc1df0b443df,0xf3c143df79c3c770,0xb70b979777973c62,0xd117339c79c7b5f0,0x22155111ed00700e,0xed1eded1c8f44ed,0xbe71df6bfb2dfab0,0xf1b2332bbfcc2df6,0xb79c9c770b0b7b0,0xced143df3c3c0b77,0xedd50dfed3c1b1b3,0xdf3c5d15514b5ddb,0x3b3b13b443b225f1,0xc1d0e3c6b6b005d1,0xc6b1b5d5d25d5d23,0xc79c3c775d3c71e3,0xb3c773c7e43df5d3,0xd6b5d9c9c3c1b3c1,0x25b004d2220026b4,0xb4d6b004d220f20f,0x4d26b0d2df352df6,0xc6b6b1b6b4d4d24d,0xf9cf1b4d343df6b5,0xc6b3cb43df6ba43d,0xd76b4d5b4dbcf6b3,0x76b6b4c6b0b70b74,0xb460df6b9c79c76b,0xc74d70b7f43df6b0,0xb0d1b15514b4b6b8,0x1b1b13b3b13b443,0xc73c7252df1b1b00,0xb452df3c6b557553,0xc6b3c3c1e1b4b4b1,0xb1b9c9c1e3c1b0e3,0xc74c3c0b73c73c71,0x3c7053df3c0b9c73,0x7920e0b3cb0f73c7,0x7721e7842df4c992,0x2e2927772e297972,0x43df27293e21b21b,0x29797db21b229226,0x2253df4c1e2724c9,0x272979727724c24c,0xdf56b15b2df0e0b7,0xc00e0b78c16b5751,0x86b2b6b2b6b86b78,0xb78c60ba8ca8c60b,0x2df1d2df96b01b06,0x2e1df6bd61df6b2d,0xb0b1e6b8c1e0b8c,0xb553df1b0b0b8c8c,0xb0b8c912df6b1b6,0xdf0b6bc1fc1f6b8c,0x1bdb0bd9f8c8c653,0x8c2e0b8c0b8cdb1b,0x6b0b8c8c0b0b8c0b,0x888c0b8c0bdb6b1b,0x15b59c59c19b2df8,0x9c88772b9c2b0b77,0xba8a860b882b9c2b,0xb01b05b953df1b60,0x4d2df3d2dfb42df5,0x1e0b73e1df5b9c9c,0xb880b0b889c9c887,0x5b1b5ba53df1b0b0,0x9c9c870b9c7b12df,0x3df9c988b53df0b8,0x878977989c1b9cc5,0xc89c92e80b70b778,0x22e180b80b460df9,0xc7253c527fc11525,0x2a261822b9c2b28f,0x201b02f53df1b61a,0xb2fc112211942df,0xb11221129c2fc20e,0x1c12df21b2163df1,0x63df13c13c13c13c,0xc3c13c110e0df112,0xc14cfc9c9c363dff,0xc9c10bfc0bfc1fcf,0xfc1fc19cfc9cfc1f,0xb4447710e0b778e5,0x60ba7a760b442b42,0x42df6b1e0563df1b,0x70b3e471e0b73e57,0x400fe56b1e01b0b7,0xb5e40b002e71e,0xf1df000c0002b007,0xbfb0c0ceb0c1b0c4,0x342df2c0cfbcbc,0xc7dddd79e1df00ab,0xb0c880c880c02c02,0xc80c863df5b000e5,0x2b02b0002b9b2b80,0xc1b0c3f1df000c00,0xcfbcbcbfb0c0ceb0,0x342df2c0c09b00c0,0xd7ae1df440c2df00,0xc880c0e2b2c87ddd,0xb0c002c5b5b0c880,0x2c0c0c963df5b005,0x9d3df3b684442c0c,0x7984454544463b98,0xf09098494970b80b,0x2df542df99001f3d,0x2df416f3b3b16f44,0x3df93e479971e45d,0x93b7484d12df0096,0x9ae43b0016f92e47,0x1183e49490071e4,0xd33ed455411c8f3e,0xc8f2e01eded142e,0xdf5b000c2df642df,0xb40dd074021e46d2,0xf403e408016f42b2,0xdfdbfbacbcb404c8,0x1bfb1f1df00fbbc0,0xfbcbfb0c00fbebfb,0x63df1acabc32dfab,0x3d3d0ceb33eb1abc,0xbab22266fb1ecb0c,0x6acba6cb6cbfb2a,0x1df00fbcbcbacba6,0xc00fbebfb1bfb0f,0xabfb09b0fbcbcbfb,0xf60f1dc61fc32df,0xacb683d3d8733716,0xcbfe63df2266fbaa,0xfb261f61f2fb0ecb,0x7c21155121cbfbcb,0x101113b4415d14b1,0x1223b25d1112115b,0x233711212e63df11,0x3df6aa2a66123d28,0x5b4e251f1261f207,0x25b202225b2024d2,0x61f3e25b24d22cc2,0x73c1df22121215e2,0x29285b5b0b232392,0x62620f2280df23d2,0x115513b12dca2a6a,0x1e13b441970df14b,0x1616d32df61f1100,0x1be32df60f165655,0x1260f2f63df22111,0x3d8373760f160f2e,0x60fa6a61661f13d8,0x4df4b1b11eb0011a,0x1b111ebfbf4bab40,0x174477337111b555,0xebd81df1beb22177,0xc000c001beb2002,0xb0ab00ebfbcbcbfb,0xdfebeb373df0ebe,0xc440440110c0036,0x2b2b07337155111,0x20020c000c221881,0xcb0fb0000c00c00,0xb704df3b1b66fbae,0x155166fb181df3ba,0xaacb66fb84487337,0xdf1bfb2266fbaacb,0xbfb78f9d2dffb781,0xbfbcbcb2002fbcbc,0xcfb02c0fbfbebfb1,0xecb0ab00fb001cf0,0xcb0fbfbcbcbfb01,0x73df6fb000cb00fb,0x81dff71dfcd3dfb,0x1df505011c2df6fb,0xbf73df9d33df1be,0x3df9502df0bff0df,0x2df9d02df4040986,0xfc73dffbf5f4bf02,0xad2df8d2dffb681d,0xff33df4e1dfd5f00,0x63dfbf1df87f083d,0xf000383df08af009,0x3dffb0ecb4bf022d,0x83df0fb691dffb18,0xdf00fb5cff91df04,0xe0231df0373dfdc1,0x3dff31df00d73df6,0x5011ab3e0c5f00e7,0x11b55501111b5505,0xeded10440ed33ed1,0x20db1b3e0ab221,0xcb0fb2e01b0eb002,0x3c2df01b2e0ab6e0,0x1b4b4b1b101b0550,0xb1b3b3bc63df0440,0x1b009b01b6c01,0xe01b0eb2e01b001b,0xe0cbcb00b83dffb3,0xb5dde1df01b15514,0x213b3b104405d4b4,0x3df1b1b01b0001b2,0x1b0eb1e020021be6,0xcbcb00c83dffb3e0,0xcce1df442c2df4e0,0x7bab724df7b1b880,0x877b7b7880cc21df,0xb880b880c0e2b2c,0xb0ce21df1b0c5c5b,0xc5b005b2c0c96fe,0x2c331dfeb0831df0,0xb0c0c000cd73df0c,0xeb2c000cfbcbcbf,0xf1dc80f0c2c0e0c0,0xdffb1b66fb141f41,0x3766fb28ffbab924,0xfbaaacb683d3d873,0xbcbfb2bf1bfb2266,0x5bf0fb280f80f2f,0xcbfb0c00fb0ecbfb,0xfb0ecb0c0cab00fb,0x77eb1b00ab00cbfb,0x77eb0b0b1b4ceb1b,0x777eb0b4c0b1b7,0xb1beb5c1b0b770b7,0xb321dfeb1bb93dfe,0x1b0eb1b009b1bebe,0xc009babebe73df0,0x9bebfbcbcbfb0c00,0xb4b31b1b0eeb00eb,0xb31be33dfeb1b34,0xeb3dd7b7bdd70eeb,0x1b9b1b1b6b6b3eb,0x973df6b1b1b6beb,0xc1e1be9ff73df01b,0x1bfbcbcbfb0c000,0xb733734b4b30e1b0,0x7377b7b7602df1b1,0xb20eeb1beb1b2237,0x3df01b0a73df21b1,0x393df0c0e1b37f08,0xfbcbcbfb0c2c01b0,0x73371551001b001b,0x1b550550563df01b,0x6b17710440802df0,0xeb06b0001b001b0,0x493dffb3e01b3e,0xb000593df000cbcb,0x66fb733714410009,0x9fecab234dfec1b,0x226aa682b2b866fb,0xb2002fb5f0df1bfb,0x1bfbcbfb06f0df0f,0x2c00fb00cbcbfbeb,0x73371001000cbcb0,0xaacbaacb66cb8008,0x2266fbaaacb666fb,0xffbdbc93dffb1bcb,0xfb2002cbfbfbbc0d,0xb1bfbcbfb02f0df0,0xc0fbebebcbfbfbe,0xcb000ecb000c0c0]) (by decide +kernel)
def n34_d8_6 := decStates xRoots6 wBank 10 48 [0x71fc090089f0087f,0x7c3f8fa3f8f83fc5,0x23c7f1a87f1247f1,0x7180fe9b8fe9b0fe,0x7c781fca41fd281f,0x3f8963f8863f8d63,0x47f8cc7f8c87f8c4,0x78002795e108fe20,0x2a1fc6d1fc0913cb,0x578c43f8fe3f9,0x3000af068002bc15,0x3a0015e080005782,0x15c002bc3b000af0,0x57800378120017e,0xaf1e8002bc0900,0x2c0de17800538de0,0x410054bf04c152fc,0x20fe0a8fe0e82a5f,0x23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_6 : LevelN true n34_T 8 n34_d8_6 := n34_g8 (decHints n34_P 4154 [0x7eb11b50501ab000,0xb080c7eb0b1b0b1b,0xacbacb6cb80c2b02,0xbd2dfcc1c9b6cb,0xc000ceb1b1beb1b,0xeb1c9b0009b01ecb,0xcb0283dfcb2e01b0,0xb1ecb0c000c2e0cb,0xcb2e0cb0cb9b00e,0xb6b1b21e02000cb0,0x25b5b25b1e05b1b6,0xe2b32df9ba32df9b,0x1c3e2025b26b26b1,0x383df2020202029b,0x5b9b2229b220af22,0x229b9b25b5b25b00,0xb0229b025b029b9b,0x52116669b2229b29,0xc720e0b27eb1152,0x6a6a666822b02b28,0x1221cc2a0a2cbcb6,0xcb3e62020c20b2eb,0x1e60101010120002,0x1e60b000c01016cb,0xb2e61e01e60b00eb,0x5b505014c2df000c,0x2b088770b90b9771,0xb9b69a8a869882b0,0xed2dfcc5b2b02b0c,0x8800887799775b00,0xe09075b1e09b9889,0x982e0980d93df92,0x80890077887890,0x2df00080099b0009,0x90b97711b505015c,0x69872b02b087770b,0xc9b1e0cb9b69a7a7,0x7799771b00fd2dfc,0x79b1e09b97797007,0xe0970e93df92e090,0x7079b90093e70072,0x1152522e170092e0,0x282c720b1b0b271b,0xb61a2a261822b02b,0x112211cc25052cb9,0xcf1df21b2043df1b,0x29b1122112022c,0xf93df10101010120,0x2c9b0109b11f9f11,0x9b009b17c7c12c00,0x8e59b1011e017c01,0x4471b0b1b0b1b71b,0x1b6d63df442b42b4,0xb0cb9b61ba870dfa,0x5cc122df9b109b09,0x1bf63df1e41e1b3e,0xb0009b09b1b870df,0xe41e59bce5122df9,0xb1b870df1b1a3df1,0x9b009b5e49b009,0xeb16b505016c2df0,0xb02b086b7eb1e0b7,0x60baebaeb60b86b2,0x1e2dfcc9b1e0cb9b,0x6beb1e0beb6b1e0,0xe09b0bebeb0b6b1e,0x3df0b2e00b0eb9b1,0xb00eb2e01afeb02a,0xb4c0b009beb2e0,0x222e1eb000b2e0eb,0xb1c26b2353df6b11,0x29b1122112025,0xb0b276b115252112,0x822b02b285b720b6,0x5052cb9b61a2a261,0xa3df101010101cc2,0xb6c016c0112af113,0xb009b15b5b15b005,0x25b1011e015b019,0x2e20277292771e20,0x712525212200029b,0xb02b287720b90b27,0x2cb9b62a2a262822,0xf202020202cc2000,0x7007020229224a3d,0x21e0270290072772,0x87292771e2002720,0x2200029b1e282028,0x20b90b2771252521,0x2a262822b02b2887,0xcc22b02b2cb9b62a,0x225a3df202020202,0x728828008020229,0x2bb00bb00280290,0xb20b25c122166682,0x11200029b3e62025,0x720e0b275c115252,0x6a666822b02b285b,0x1cc2a0a2cb9b66a,0x1016cc1e6010101,0x60b005c1e60b005c,0x1ba0ecb1e61e01e,0xbeb1171df1b1acb,0x60c580df1b0ceb0b,0xc1b1b1c1bcb6cb1e,0xb7eb115ab51b111,0x2bab2b1b80c7eb1e,0x10b12e6a6a66680c,0xcb1e60c1580df1eb,0x60beb0b0cab11b16,0x1e60beb0beb6cb1e,0xccb2c3e6ab0c1b0c,0xb002e2df2b0002b2,0x988982c009879971,0x501ab1c2c02c02c,0x88770b90b97711b5,0x69a8a869882b02b0,0xf99002c000907888,0x8780082e09807a3d,0x800800808900778,0xb25d11222e18009,0xb1122112bd25b20e,0x52111c21b2793df1,0x5b7250b5275d1152,0xa2a261822bbd2b28,0xc201b029a3df1b61,0xdf10d10d10d10d11,0xd10d117e0df11ba3,0xd15d5d10bbdbd5d0,0xd5b15dbd10b5d0b5,0xf28825d15d1bd5bb,0xb0b2971c222b03d,0x20b282bd28820b4c,0xc21b2893df1b0b22,0xb2b2797125252121,0xbd2b288722b2b4c0,0xdf1b62a2a262822b,0x72bd21c201b02ca3,0x22922ea3df282bd2,0xb728828778bd2bd,0x282bd8bd828820b7,0xb1b01b4c1bcb1b8,0x971b271df1b3e2df,0x1b977979977caf99,0x51b1ab1c1b1b1c1b,0x7770b9097711b5ab,0x9a7a769872b92b98,0xa3df979977991e76,0x7e7ab1b1bab9977f,0xb279799792e79779,0x4d1c222c03df20b0,0xb25b20b4c0b0b21c,0x93df1b0b2220b225,0xd125252121c21b29,0x724c0b4c0b0271c4,0xa262822b5b2b285b,0xb27201b0291b62a2,0xdf25b2940df24d20,0xb21b228e0df221b3,0xd20b0b20b4d0b4dd,0xb5b24d4d20b4d0b4,0x776e54d24d2db5b1,0x21b32231e47233,0x4130b30b3735e520,0x3a3a363442b42b44,0x51c300034b3df1b6,0xe430371e31e400fe,0xe47292776e573035,0x2b555200021b1e23,0x4720b90b277552b5,0x2a2a262442b42b44,0x51c200028b3df1b6,0x4900728821e400fe,0xd3e57c566682025e,0x21b3e61e420b21,0x1d55aa55a557c520,0x2b42b444720e0b27,0xb3df7c66a6a66644,0x651e65e57c20002d,0x60b001d1e61e41e5,0xf51bcb1b1e61e41e,0x4e2df151e05834d,0xa63df1e1b1371df0,0x1c01b17c7c11b00,0x1b115050111c1b00,0x8ab71b0b1b0b1b7,0xa7ca7c6181b2b02b,0x3df101010101e161,0x1101119e0df11eb,0xb17c7c11b00fb3df,0x1011e017c011b001,0x4e5d03df51c1e57c,0x11df6b1c2453df6b,0x1c2173df25e41c2d,0x2a93df1b1c227f2,0xb276b6e51c51c200,0x42b42b444720b6b0,0xc3df1b62a2a2624,0xb21e400fe5120002,0x2025e46b001b25b5,0xe81df17d3df1115b,0xf1e423371e5153e1,0x561a1a161202373d,0xdf11101115e41e51,0x52e12e43e1515cd1,0x73e4512e543e511e,0x204e204e21e4303,0x1dd1df022003e202,0x2ed1df2212102212,0x2700525151213e20,0x2424720004c23237,0x1c11120722121214,0x114c3df1e1c81df1,0x1e120210f233b0f1,0x10b151e1202473df,0x161812b12b111511,0xb119151511161a1a,0xb1df7e13c3df7e10,0x1303b0f1e13037bb,0xa81df11c4e11e01e,0x1e11e4233712e411,0x2b454414202573df,0x1442b42b444542b4,0xdf111011161a1a16,0x6c3df16e411e4ad1,0xe430371e15e413e4,0x71df1e1519154e15,0xe127b210f2331d14,0x151e1215f2673df1,0x812b12b11151110b,0x11161aa11a16611,0xdf2e10b1188f111,0xf7b1118c3df8e1c6,0x31d1e14c37b37c3d,0x7b10f7b10f1e131d,0x1111c1e1519152e1,0x73df1e127b272337,0x1110b151e1282f2a,0x1a161812b12b1115,0x17d1df111011161a,0xdf7e19c3df7e10b1,0xe137371e13737cb1,0x5110108e17b77b71,0x1e4233143df1e51,0xe1515a161a161202,0x1101115154e12e41,0x301e4551ce55e401,0xdf166b7f1e61e430,0x571df22e03df17e2,0x3b20b2243df66611,0x66225f2c73df2ec2,0xe62cf2e6b7f6651f,0xf52a152afc3dfa17,0xb13b13b13b15571d,0xb296d3df3b13b13,0xdf9243b4293b920e,0xf2075f02bd3dfad3,0xd3df3becec3b651d,0xec3bec3b0b36f0bd,0xe48e2df40b3b3b0b,0x21df7b6e3df7b981,0x494708f7b7b9798f,0x84322df00d73df1e,0x79863b9e3df3b684,0xb92e47c9f7b3b9,0x2fe4544454443b0,0x3e4f8f7b1e09840b,0xdf0b491e47b0070b,0xf6e2df0b881dfdd3,0x975e1dfd6f009e2d,0x9797421df98e3df9,0x73df70077faf0b0b,0x3df961e7422df00e,0xf0770b0b79760bbe,0xd1df000b970fd3d,0x79e00b0750195017,0x70070e0b9740409,0x32231e00b0b0000b,0xb3771df22be2df3,0xb920b20b30b643df,0x235f2083df27b290,0xb3630b362e390b3,0xb30b30b0b30b7b3,0x313539c3df0b12e3,0x4b34b34b34b350b5,0xb30b37b37b0b0b3,0xb7b435e3df90b7b3,0xb037e3df0b0b3440,0xf11e67b97b90b300,0xb1871df3b3bce2d,0x463df0e0b33743df,0xc3b702df0b0b30b3,0xfce3df183df3bece,0x60b3e6966622df56,0x53a13113117e60b6,0x3b13b13b13b153a1,0xb30b30b3ec33b666,0xe3df0b0b343b4393,0xc3bec3b0b300b03a,0x4140df3b3b140dfe,0xe09079971e4de2df,0x3b74841e01e49492,0xe092e49060006079,0xe0907e4544454e41,0x5e4041e092e40b2,0xe204e2f03df3e244,0x1df02200224d26b4,0x626acf022001e26a,0x1e24d1df22626022,0xf25251512122220f,0x20b2323927220f20,0x2024242492000200,0x620a2a626a2a6260,0xb0b91e5ee2df51e,0xaaf5f00283df1e49,0x40b0091e49e5be6a,0x13df00f2df2e21e,0x289f2343df02022,0xf202000383df0202,0xf2ce3df2020f20f5,0x20023cf02002791d,0x1df26202606298f0,0x20202025d1df03d,0x520d3df012002002,0xe3df096e0505212,0x6e0f41df00b00202,0x40400242fe3df,0x3df10001f2df11e6,0xdf6e0df1df0b0b44,0x32df2e00a3df0822,0x101010660de60668,0xa150a1011011010,0x44e00b2e096e05,0xf2df330b0b366640,0xdf6e00b330b30002,0xb3932df003032a3,0x6303030b03002e30,0x36d1df00b3630360,0x313531303030302e,0xb3030000b030305,0x41e60004003434e0,0xb0b543df1e45f2df,0x483df1e4ef1df0,0x41e643e6466922df,0x1e40b00fd3df00fe,0x43df1e56f2df51e6,0x3df1e4ff1df0b0b8,0x6a666a6b22df0058,0xb004f3df1e49e59e,0x2df5b002c2df1e40,0x5fed2031df2ed47f,0x7b1000181404c8f9,0xe2b4407b070001,0x5e45454440800b84,0x41e01eded1434440,0xb1b00ab042d2d344,0xabdbed2db2ed0d,0x750510b15051710,0x51000700b4e00b00,0x42e09b1e051ed150,0x3003331eded104,0x314e323332233223,0x3737b30331310331,0xb333535151314b2e,0x44348f3dfc8f2e31,0x339f3dfab313313,0xd1e5151101011130,0x1520201e11e4233e,0xb42b444011101115,0x3fe561a1a161442,0x5e430301e11e4551,0x233ed103e10104e1,0x1166620201e62020,0x12b12b111011101,0xa1a15166aa16a1e6,0x13e611102e101151,0x1e6303011101166,0x2e61e01e6303]) (by decide +kernel)
def n34_d8_7 := decStates xRoots6 wBank 10 48 [0x74c47f8d87f8d47f,0x7f1b8fe1b0fa1b0f,0x1bd2d1fc831be381,0x43f89837c723f9a0,0x687f1186f4ec7f2b,0xf97f1d0fe3d8fe0,0x1f2fc1007cbf0c4,0x78121897e160ee2d,0x681fc8a1ec2d0c4b,0x60379223f8dc3b8,0x74f07f098770a47f,0x7e360fe1f8fe8f8f,0x4d07f2546f0b41d2,0x6460ee9e8ee2a0ee,0x3cce1bd321be3b1f,0x2f81a2fa6a3fc783,0x234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_7 : LevelN true n34_T 8 n34_d8_7 := n34_g8 (decHints n34_P 3492 [0x3371e41411010111,0x1141420201e11e42,0x442b42b444011101,0x2b42b45461a1a161,0x2e412e491de41454,0x104e15e430301e1,0x1e120202337103e1,0xb111015153e12020,0x5161a1a161012b12,0x1198e102e1511101,0x30301e1303011101,0xe1510154e11e01e1,0x12020233943df101,0x11011103e120201e,0x61a1a161012b12b1,0x1110de151110151,0x1e01e130301e1303,0x110102e1510152e1,0x1e12020233a43df,0x2b111011103e1202,0x1aa11a16611012b1,0x11151e19b011516,0xf111011101110111,0xe103e147f2e10d3d,0x30301e13030ccf01,0x43df1002e11e01e1,0x2c002c1ca11df1cb,0x1019b009b17c7c1,0xc0df11bc3df10101,0xc002cccf019b011c,0xc019b009b17c7c12,0x101119b1011e017,0xe12020233ed103e1,0x151110151e120201,0x1a16611012b12b11,0x115111015161aa1,0x1303011108e102e1,0x51e11e01e130301e,0xbed7c2e07c01e57c,0x551e01e61e4ed0b0,0xe5651e65e5a555a5,0x42b444000b000703,0x1e42e6a6a666442b,0x53e61e41e61e01e6,0xdf1e470b0b71e61e,0x6a66a6c22df00683,0xe40b0071e4be69e5,0x71c2e0f23df01e51,0x2df2e098891e4799,0x2fe52b5552b555d2,0x42b444000b000700,0x455560a0a060442b,0xe07e41e07078871e,0x1e470b0b71e61e51,0x66a6e22df00783df,0xb0071e49e69e56a,0x31e0433df31e51e4,0x1e037731e473371c,0x44030b303130afe5,0x63a3a363442b42b4,0x43003701e31e4555,0x43df1e61e503035e,0x3df1e4002df0b0bc,0x56a66a6032df0088,0xb00ef3df1e49e69e,0xcc20202121e51e40,0x21e42b11df2d43df,0xafe52002a83df01e,0x42b444000b200720,0x455562a2a262442b,0x27e41e02cdcd21e,0x724b2772e1221102,0x121b21b122127b27,0x14b1714b15211521,0xb14b119117d3df17,0xb287520b4b0b2574,0xb61a2a261822b7b2,0xe71c201b02304df1,0x717714b74b717711,0x5803df571717b77b,0x1c0b0be43df1e61e,0x66a61c00c83df1e4,0x504df1e49e69e56a,0x11c2211c11e40b00,0x2ec23b20b25d6661,0xa121b21b6651f2e6,0x13b11c52a152a51f,0x1651f1e63b13b13b,0xb720e0b275d3b13b,0x6a2e6822b3b2b283,0xb02604df1b66a51f,0x1e63becec3b1c201,0xb1e60b5d0b5d651f,0x903df51e6ec3bec3,0xe41e1b12e0cb01e5,0xe01bb8fb8f073df1,0xb000700afe51c2,0xa060442b42b4440,0x8f804df1e455560a,0x41e0904df01bb8fb,0xb2e102211c11e07e,0x2001221202026b26,0x105211529b011020,0x11011010101010,0xb200020b00270001,0xaa02a26601022b02,0x5b11e05200025061,0x1011e010011e015b,0x5121121221e12110,0x31df125156611151,0x66123d282337665a,0x1280f2804df6aa2a,0x3bdb101113b4413b,0x1d0001b5d1e15d3b,0x151001b5d21b25d0,0x31df5d0505770005,0x3e04c5d007705059,0xdf0007700504df5d,0xb10441e09b000904,0xe12115d1e05d13b3,0x3711515121211221,0xdf12515661202023,0x206aa2a6616653f0,0x404151f115d4b120,0x4df9f2df11010111,0x89986e1df971dfa0,0xf0b880b74c0b0b97,0x998132df2c2cd83d,0x88ed3df0b70b0b78,0xb1df2c2c6f3df0b9,0x778879892e87878e,0x1c2e280b80b0b70b,0x219e280f1e23bf22,0x220f24c1df22121,0x22626db202225b2,0xf5b4d151df22626,0x80f0b23237272222,0xdf23d22728950df,0xdca2a6a62620f2a5,0xf2211b1921df1b12,0x2e15151280f21a3d,0x13b4413b180f180f,0x65655161680f1011,0x14b3b3b251df80f1,0x80f13d83d8373711,0xf2df11a80fa6a616,0x779700779971c00d,0xdf92e09079b009b9,0x3e70072e09700e3,0xf2df70092e070790,0x1b74c0b0b971b00e,0xdf0df1b1c1b953df,0x2c0b880b80081c1b,0xb07232df2c02c0,0xf0b1e05011b501ab,0x7f3df009801e3d,0x82b0002b0b7702c,0x80b0b00b07788780,0xa8a860b882b02b08,0xb0800800801e860b,0xb0b7144180b000b0,0xfe83df1881899870,0x4141332dfd8f014d,0x4149142e3df14141,0xb70b71881447841,0x1001818198981881,0xbf53df1b6d0b0b6d,0x10f1c1b4af1b1c1,0x4df01b16d6d110f0,0x110101432df1b041,0x3e3df10101501150,0x6d0110111be0df11,0xb10b006d500050b7,0xf0b0b00b06d10b0,0x6d61810f2b02b081,0x1e016d01e161a6da,0x1dfb04df16d11011,0x26f91e690b0b91a7,0x5fa14df093df926f,0xaf1e6910b1632df4,0xf1b14df19126f166,0x90bc04df91e6fb1d,0x6f95e60b90b94c0b,0x71df1bff2df26f92,0x1b75c5c0b0b5c1bb,0xc0f1b10fcc1b91b0,0x3df1b0b5c5c0b10f,0xb0b5c1b55f1b1b29,0xf5ab11b51b1ab5c0,0x3df0b10fc0fc0f10,0xbab0bce0df5c5c4e,0xc0c1dfab1be14df1,0xb5c0b0b05c0b0b75,0xb5c0b0b5c2e0b5c0,0x2bc0f2b1b810f0b0,0x60ba5ca5c60b810f,0xf1b10f0b5c5c1e0b,0xbc80dfc0f10fc80d,0xdf1c303df5c0b5c0,0x9874c0b0b971cc71,0xf1c393df0b880b89,0xb899870b0b71c65,0xf8f3df0b9885e3df,0x87781c1dfe8f524d,0x9892e80b70b77887,0xc7b27971e280b80b,0x821c7b2898882721,0x12727b221b21b1e2,0x298206f7b2521252,0x77b27b229226e3df,0xc0b7b2b20b22b92b,0x87b77b7288287781,0x62822b1c7b2b2989,0xb02624df1b62a2a2,0x27b87b828821c201,0x66720b2771221828,0xf1b1c21b3e629276,0x52115211710b12b2,0x7db11b1691e67191,0x1e61e70b0ba20b2a,0x822b92b2870b70b7,0x2824df1b66a6a666,0xe697971e61c201b0,0xb1bd71df1b403df1,0x1beb4c0b0b253dfe,0x1b10f7eb01b91bcb,0xbebeb0b10fe60df,0xbeb1c1b1b1c1b1b,0x5ab11b51b1abeb0b,0x10fe60dfe60df10f,0xde0dfebeb7e3df0b,0x2f1b1b9f3dfab0b,0xb0b0eb0b0b7ebab,0xb0beb2e0beb0beb,0xab2b1b810f0b0beb,0xbaebaeb60b810f2b,0xb10f0bebeb1e0b60,0xb0beb0b0bab10f1,0x7971c222213df2eb,0x2272921e72721c92,0xc21b2b93df1b2727,0x2925212521272921,0xb21b229228e3df27,0x71c0b9020b29977d,0xb29897979727721e,0xa2a262822b2b1c92,0x720b201b024c1b62,0xe4b1b7272979727,0x515124b21b224b0d,0x37372e4b31b34b4b,0x3b444b4524df3b4b,0xdf0e4b001b13b3b1,0x70b4b3554b553c24,0x94b7370b4b37b74b,0xe41e690b0b91e533,0x1e5732df00493df1,0x91e41e65e56a66a6,0xbed1e51e45e60b00,0x1c2e0563df0ed0b0,0x93df00beded0b1e4,0x412e0700afe51e05,0x2b4440b2e01e0b1e,0x55560a0a060442b4,0x1df00503df1e07e4,0x9b9889800879977e,0xde3df92e09079b00,0x7788780082e0980,0x144180092e080890,0x9b188180087997,0xee3df1414141419b,0x1881800841414914,0x8101440018019007,0x879971c00603df,0xe09079b009b98898,0x82e0980fe3df92,0x9000808900778878,0x20b2712218009900,0x21b21b6e682ec288,0x11521181ec171ec1,0x778ec1ec1691e652,0x71e60b0b720b2778,0x2beca22b2a80b70b,0xa6a62b6ec8ec81e6,0x201b02134df1b2b6,0xbf43df10011e61c,0x9b1e62c002c1c0b,0xdf1e6010101019b0,0xe60b002c010160f0,0x1e61e01e60b009b1,0x2df0b0b053df1e5,0x5e59b009b1e61e41,0xb1e61e41e56a66a6,0x11e61e41e60b009,0xb1e6900990b0b910,0x1e6010101019b009,0x60b00901016fe0df,0x1e61e01e60b0091e,0x5b20e0b24d112211,0xf1b2e620f2e625b2,0x4d10b11c21b2c93d,0x620f1e65b1330df1,0xc5211525f3df1c11,0xb4d0b4ddb11b151,0xb720b274d620f1e6,0x5b1e60b4d0b4d0b0,0x5b1b5b2b5b822b28,0x1e620fa666a2e6db,0xf1001a201b02a20f,0xdfc11dfd24df153d,0xb17c7c12c002c202,0xdf1010101019b009,0x109b11ee0df110f3,0xb17c7c12c002c9b0,0x9b11e017c019b009,0xecf00703df9b9b10,0x9b988980087997,0x801f3df92e09079b,0x778878900982e09,0x99b00090080890,8]) (by decide +kernel)
def n34_d8_8 := decStates xRoots6 wBank 10 1 [0x847e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l8_8 : LevelN true n34_T 8 n34_d8_8 := n34_g8 (decHints n34_P 36 [0x1c634df1e5d03df5,0xc734df1e41c131df,0x51c00834df1c27f1,0xf27f934df1e400fe,0xdf00a34df341df27,0x27f00b34df5e4d41]) (by decide +kernel)
def n34_d8 : List (List Nat) := (((n34_d8_0 ++ n34_d8_1) ++ (n34_d8_2 ++ n34_d8_3)) ++ ((n34_d8_4 ++ n34_d8_5) ++ (n34_d8_6 ++ (n34_d8_7 ++ n34_d8_8))))
theorem n34_l8 : LevelN true n34_T 8 n34_d8 := (LevelN_append (LevelN_append (LevelN_append n34_l8_0 n34_l8_1) (LevelN_append n34_l8_2 n34_l8_3)) (LevelN_append (LevelN_append n34_l8_4 n34_l8_5) (LevelN_append n34_l8_6 (LevelN_append n34_l8_7 n34_l8_8))))
def n34_x8 := toC16 n34_d8
set_option maxHeartbeats 0 in
theorem n34_len8 : 385 = n34_d8.length := by decide +kernel
def n34_d9_0 := decStates xRoots6 wBank 10 43 [0x70d47f1107f0187f,0x7e060df1e8fe2a8f,0x1fc341fc321fc0b1,0x23f80e3f8383f870,0x387f1087f16c7f1c,0x228fe0a0fe088fe0,0x4011fc041fc391fc,0x782e3f83c3f80a3f,0x7f1387f13c7f0087,0xfe0a8fe000de000,0x1fc311fc131fc1f,0x83f85c3f83a3f82,0x247f1687f15c7f2,0x378fe168fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l9_0 : LevelN true n34_T 9 n34_d9_0 := levelStep_fast (nl := 385) (nx := n34_x8) (decHints n34_P 3970 [0x50509b0da1df9b9b,0xb4c04c9b90fd1df0,0xdc60902b02b09099,0x1f04f9b9b069ba0a,0xf13ff2fe2fd1f00f,0xdc14f2c002cf3f71,0x1f9b9b09b9b03fdc,0xa1f2e091f024f9be,0x2c2e031fdc012f,0x9bd3fdcdc22f2c,0xdc009b2e0dc02c9b,0x1df9b9b17cf9b9b1,0xc14c9b91dcf9b12b,0x2b42b2b9b49199b4,0x1a1a161402df99b0,0x2f23fd4f15515556,0x17c7c12c442c34f4,0xf1545451519b009b,0x9b1e59b1532f1544,0x9b17c7c12c442c,0x9b101404047c419b,0x1b1df9906b1df990,0x997ed1df0505090,0x2df9902b02b2b909,0x4f4c9067a0a76030,0x7970077997c4f00f,0xf92e09079b009b97,0x93e70072e0970b4,0x70092e07079b999,0xb1df9907b1df99,0x9790dd1df054549,0x68a0a8602b92b979,0x7997e4f4405f0e2b,0x479b009b98891e2b,0x40498433f91e2b49,0x778871e2b92b40,0x6680092e2b92e2b9,0x66fa1df6668b1df6,0x64c666cd1df66656,0xa6a962b62b666966,0x900990b0b910011e,0x10101019b009b1ea,0xa0b00901011ea6a0,0xa6a1e01ea0b0091e,0xe3f5563f9eaacf8e,0xf53f9449952f15f9,0x54554f5943f31f82,0xf99449532f572f54,0xc0b999494985f925,0xb8c1df4c50b54c4,0x92b0b2b4c90b4c4c,0xc0ba0baa4c0b60b9,0xb9b4c4c0b9f1df64,0xd2f75faf1df4c4c0,0xe8f94c0b9962f65f,0xf0b990b9a2fa2f99,0xb0b902f71f66fc2,0x99a4f0b9a2fa2f99,0x2f42f29f94f0b52f,0x1e0b4c0b90b36f9b,0xb990b4c0b90b46f9,0x190b90ba2f9a2f90,0xdf4c4c1bb1df4c4c,0x2b4c491555991391,0x617f1df94c92b42b,0x4c19b4c4c161a1a1,0xb0b915518f1df4c,0xf69f39f199194499,0x45491e591dc0df91,0x95151554f1549f15,0x910b0b14c0b4459f,0x191494949410b90b,0x8e5f998cb1df9989,0x2b91e2b76f954549,0x9989b99868a8a868,0xb97e6f4493f6f1df,0xb880b1e2b74c0b0,0xc0b497b9f2c2ca3f,0xf498407f0b1e2b44,0x8972e2b92b42c4f6,0x2b92e2b0b70b7978,0x9666966680b80b1e,0x2b666aaa96665666,0x96669666a6a962b6,0x9770b0b71c6fd9f1,0xf0e0dfed0df1ea79,0x7191710b1dd0dfd3,0x797a9f1e9f11ea6a,0xea0b70b72ea6a977,0xdf4c4c0b1ea97971,0xb191df4c4c0beb1,0xb6c1df4c50b54c4c,0x2b2b4c4c90b4c4c0,0x60b2f1df94c92b0b,0xf2af99960ba0ba0b,0x7e0df9f9f37fbe0d,0x90b92c2c994c0b0b,0x91af9b9b8e0df0b9,0xdf0b92c2c990b0b,0x9b9b47f0b85f999e,0xc0b992e0b90b90af,0xc99b90b990b9b994,0xe5871df5590b90b2,0x52b52b55595554c3,0x5ecf655a5aa55654,0xf2e59e1df5559b55,0xdf65f6af09f50f0d,0xf70f5f0df1e41f0,0xdf006f0df2f0df7,0x3e58f0df3af7e53f,0xaf0df1e41e59f0df,0x7f004afc6f70f70f,0x5570f00df0df5e43,0xe5781df555fb1df5,0x5565452b52b55592,0xb5556e1df655a5aa,0x79971e57e1df5559,0xdf00301df97791e4,0x2e71e4be593e5201,0x1df55570095e4900,0x550e2b581df5550c,0xa55652b52b955595,0x9b5554e1df655a5a,0xb79971e55e1df555,0x97f009af988992e2,0x92b7e52e2b52b1e5,0x1e2b900778871e2b,0x6680091e2b92b2b9,0xaa381df6661c1df6,0x62b66696664c666a,0x69b666acfa6a462b,0x1e5b01df53e1df66,0xe7f1ea1e490b0b9,0x41e52ea6a5e5d7f0,0x1e41ea0b0091ea1e,0xd02df3c1df1e51ea,0x3e5181df081df1e5,0x452b52b55595554c,0x7d1df655a5aa5565,0xfbaf1e5aaf5dcf55,0xf87f1e4f7fb2ffa,0xf095f096f77ff0ff,0xf1e49b02fe5dafea,0x8fa9ff0ff0fca,0x55f0f0089f5e40af,0x21df91871dfb3f15,0xb4919321df4c14c9,0xa1a1619421df2b42,0x9b19bc21df18f161,0xf555b3f1bcf521df,0xf1c62f1c0bf50f0d,0xdf17c7c11c44121d,0xe2fd1fe21df1c221,0x1528f1545451511c,0xe6f441bf51515e3f,0x4fd21df2bf17c7c1,0xe4f43bf47c41f9fc,0x759974c997c17c14,0x72b797997881df95,0xb99767a7a767972b,0xdf1c431dfccf9979,0x9979e8f1e971c1f0,0xcf3f1c531df97797,0x7631df9799779971,0x7f34f831df5bf997,0x9799792e79796e7f,0x81df95454980e2b7,0x682b92b979897986,0xcf9989b99868a8a8,0xb92b79971c44b6f9,0x1c2c2c38f98892e2,0x98448f992e2b4947,0x78871e2b42c4a5f4,0x6aaa89895e2b9797,0x4c666481df666566,0x6a962b62b6669666,0xc19b1df6669b666a,0x1c990b0b912f0df1,0x1c99f2ea6a9480df,0x480df1910b11c03f,0x7f1141df11ea6a91,0x90b91ea6a0b90b97,0x80df9480df91ea0b,0x1df18f1c0e9b1ea4,0x1cebf441df51c525,0x98bf4c1c4c651df9,0x841df2b2c2b2c91c,0x6a41dfaccacc61c9,0x341dfda1dfb5fc5f,0x2f1c7bf1c3f0df1c,0xdf1c2c2c741df1c0,0xbb5fc5f1ccccc941,0x1dfd41df9be1f0e9,0x41df201dfdc0df75,0x1dff41df97f2c2ce,0x51dfd7f43fcccc05,0xdfdafeaf9b67f9b1,0xc451dfb9f2c2c351,0xf9b9bf8fdd0dfccc,0xb2c2ccccc851df1a,0xcc6bfc3f2c9bc3f9,0xb21dfb3f1555cc9b,0x61df4c14c571df91,0xb42b2bd71df49192,0x19bf9461df361df2,0x971df86f161a1a16,0x68f9b18af9bc71df,0xdf5861df961dfabf,0xd6fbbfb3f1555e71,0xf44d61df431df75f,0xa71dfcbf17c7c1b6,0x341dff1f04ff71df,0xfd5f78f154545151,0x1b01df563f15171d,0x371dfaaf515271df,0x471df17c7c193f44,0x47c412aff4fb71df,0x7c17c1405f4771df,0x331df95759974c99,0x767972b72b797997,0x1df9979b99767a7a,0xbf09fd81dfbbf16,0x9799797999091df9,0xf2fe81dfa81df977,0x7fbf9799779977bf,0xd4ff81dfc81df997,0x97992e7977797baf,0xb79799792e77e0df,0x8231df95454980e2,0xa8682b92b9798979,0x8c02df9b999868a8,0x1dff51df061df999,0xe2b7997121df44d6,0xf2c2c691df988993,0x1df91e2b4947741d,0x92b42c42cf498479,0x2e2b979778871e2b,0x5666aaa89891e2b9,0x6664c666131df666,0x66a6a962b62b6669,0x91df1e51df6669b6,0xdf990b0b915f0dfb,0x1df63ea9280df280,0xb1941df14f4cfa9,0x11ea6a91280df191,0xa0b90b987f1d91df,0x80df91ea0b90b91e,0xe9b1ea6a280df92,0xdf53a1df86fa61df,0x7f031dff21df5fe0,0xdf4c55f4c8a1df9b,0x2c2b2c9591df9931,0xcb6991df9f31df2b,0xb5fc5f6241dfacba,0x6f0df4a1dfcbf5af,0xf9a1dfa81df221df,0x2c2c691df531dfc2,0xb99fcbcba91df38f,0xb5fc5f0e9bea1df9,0x1df39faa1dfe91df,0xcf9af2c2cf91df30,0xdfe7f53fcbcb1cf5,0xc2c3cf96f9b9b2a1,0xdfcbcb6a1dfa3f2,0xdf8e0df9b9b6cfed,0xc9b9b2c2ccbcbba1,0xf991cb9bcbca1df2,0x155191101df9ae1d,0x91df177174477997,0x91d41df24f5c1dfe,0x1972b42b4915554c,0xf9919b99161a1a16,0x154545591955d11d,0x497515159154c1df,0x7474197971771974,0x55492e4947171474,0x1df18811e2b79974,0x4940e2be41df00f9,0xa4a4642b52b44944,0x2b54544494449464,0xe2b545454454453e,0x1015e2b900718811,0x6001df6ce1df6668,0xb0b913af55d5f16,0x8f5cf62ea6a94499,0xc666aaaf41dfa1f9,0x62b62b2b1e696664,0x6669b666a6ac7f96,0x5ea54545151c11df,0x62ea6a0b44951516,0x494962ea6a0b90b9,0xf0dffcf6aa6aaa6a,0xf0df55171df78f6f,0xfa4fec1dffbf28f8,0xcf48f44791df631d,0xaa051df12f3d1df1,0xf46401df6fc1df6a,0xdf6801dfa7f66d1d,0xf54c1dfb11df64d1,0xf544f58cf5454549,0xdfdc1df07f44cc1d,0xd1df9e0dfb4f5d1,0xee1df086f1433f4,0x5271df118f1ef0df,0xd1dfc81df19f0df5,0x1a5f442cf5bf94fa,0x51df002a1df17c7c,0x904c14c0919b9b11,0xa1a161902b42b491,0xcf15454515155561,0x559b19b55572f158,0xdf17c7c1f6f4488f,0x4047c4147f009d1,0xf3e5e71df57c1014,0xcd2f1cd81df5b21d,0xc51f51fb91df1e41,0x904fe51c004a1df1,0x52b52b545554c555,0x65aa55a5be1df61e,0x1e4559b555de1df5,0xdfd9f51f51ffe1df,0x1df5e4be0df000f1,0xbf44371df51f001f,0x8cc0df9cf1df9981,0x1e2b92b736f99979,0x351df2c2c3cf9889,0x9497544d0df95498,0x4cc1df992e2b459f,0xb91e2b42c488f498,0x989b99868a8a8682,0x7889793e2bee0df9,0x89892b95e2b97979,0xf6661af0dffe1df1,0xb0b766bc0df6df1d,0xf6a1df62ea799770,0x5666451df22f3f1d,0xa7191710b166a6f6,0xaacaf14f1df11ea6,0x66a6a962b62b666a,0x77797de0df6669b6,0x971ea0b70b763ea9,0xf1df471df1ea6a97,0x9ff1df9972bf4af0,0x7746f999797ac0df,0x8f9b9b6cf9779799,0x779975779f95997f,0x1df9977dc1df9799,0xb79799708f9b9b9d,0x9967a7a767972b72,0x2e799979b995e74c,0xc6af1cd6f7979979,0xc3e94c0b9091df91,0x9a1df0b990b906f1,0xf4c90b0b91c13f1c,0xf954c4c0b50b9c1d,0xf99ec1df0b906f06,0x3f002dfad1df0b15,0xb90b94c4c0bfaf2,0xf1df94c90b90b92e,0x90b2b2b4c4c2b0bb,0xdf4c60ba0ba0b60b,0xb4c0b9b4c4c0bef1,0x90b06f906f90b990,0xcf590b0b91e590b,0xb990b1e4a31df2e5,0x955751df00aa1df0,0x91e0b1e454c04fe5,0x61e52b52b5450b00,0xdf565aa55a5102df,0xb5e4559b555202,0xf66670b0b7144190,0xea1e2b6656f6602d,0x1851df2c2cba1df1,0xe2b66d8f65666414,0x96966641411ea6a1,0xb0b70b71ea1e2b66,0x5f6669b6661e2ba2,0x1df1ea3e2ba1e2b4,0x2c09879973bf4477,0x98891e2b92b982c0,0xc0549049472c002c,0x840d1df992e2b542,0x2b98909098404049,0x2b92b9007788792e,0xb2b98e2b60a8a068,0xdf0df1f1df180092,0x66692c2c990b0b91,0xdf1ea6a6664f67af,0x1910b16bf9b9bca1,0x6a6635f65666912c,0xb90b989f19b11ea,0xb91ea6a66964c666,0xea2b6962b6660b90,0xfaa65ea6a2c99b91,0x1df1c00f71dfa71d,0x2c1c66f1ce81dfe2,0xb1c20f20f4cf2c00,0x5af1e9b09bea1df9,0x8f2e069f05c1df9b,0x82f20f03d1df9,0xf9b0e1df095f009b,0xa11df9b509b050db,0xf20f3f1df2c002c,0xb99b9b009b0e0df2,0xb4c9b904c05f1df9,0xb00020f02cce0df9,0xb0502df9b902c009,0xf009b2b9b2b0902,0xf60a0702df9b69b2,0xdf1e59b9b0a9ba20,0x831df29f002dff81,0xdf770dfd91df1e4,0xf9b09b09b141df77,0xc51df2e53b1df567,0x4f1df1e44e59bde5,0x9be9f770df770df,0x5455e44c2e5959b0,0x5659b009b2b5552b,0x9b5a5a565a5802df,0xb9d21df00b71df5,0x9b0b990b900990b,0x4c04c04b1df4c9b0,0xb2e00b09d51df4c,0x1df3e025f905d1df,0x2e0b009504c0502e,0x4c4c0b4c0b909b99,0x2b0902b093e0900b,0x902df4c60b9000b,0x990a4ca0b60a]) n34_cfg n34_l8 n34_len8 rfl (by decide +kernel)
def n34_d9 : List (List Nat) := n34_d9_0
theorem n34_l9 : LevelN true n34_T 9 n34_d9 := n34_l9_0
def n34_x9 := toC16 n34_d9
set_option maxHeartbeats 0 in
theorem n34_len9 : 43 = n34_d9.length := by decide +kernel
def n34_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l10_0 : LevelN true n34_T 10 n34_d10_0 := levelStep_fast (nl := 43) (nx := n34_x9) (decHints n34_P 62 [0xf44f22ff2f52fd4f,0xf2b2b23f13ff3f43,0x82ff4f42faac4f32,0xf03f63fb4f34f31f,0xf05f24f2b2be4f14,0x25f64fa1fe2faa33,0xe1f2b2b54f12f71f,0x1f35fe3f04faa85f,0xb72f2ba2b53ff1f9,0xad1fa15f2bd3f2]) n34_cfg n34_l9 n34_len9 rfl (by decide +kernel)
def n34_d10 : List (List Nat) := n34_d10_0
theorem n34_l10 : LevelN true n34_T 10 n34_d10 := n34_l10_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 11 := lowSearch n34_B n34_l10 (by decide +kernel)

def raw : Nat := 17637345188686995490
def wit : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [16, 15]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n34_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 13) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n34_B n34_L h hlt

end PEqualNP.Outside.V_meta_128705__k13

theorem PEqualNP.Outside.V_meta_128705__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17637345188686995490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17637345188686995490 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128705__k13.upper, PEqualNP.Outside.V_meta_128705__k13.lower⟩

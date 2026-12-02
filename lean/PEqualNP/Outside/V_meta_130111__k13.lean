import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130111__k13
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


def wBank : List (List Nat) := [[0xffffffffff00ff00,0xff00ff00,0xcccc0000cccc0000,0xffff0000,0xcccc0000cccc,0x5555555555005500,0xf0f0f0f0fff0fff0,0xf0f0f0f0fffff0f0,0xcccccccccc00cc00,0xfffff0f0fffff0f0,0xffff0000ff00,0xffffffffffff0000,0xf0f0f0f0fffffff0,0xffffff00ffffff00,0xffffff00,0xff000000ff00],[0xf0f0f0f00000000,0xffffffffaaaaaaaa,0xf000f000f000f00,0xf0f00000f0f0000,0xffff0000ff000000,0xffffffff0000ff00,0xff000000ff0000,0xff000000ff000000,0xfff0fff0fff0fff0,0xfffff0f0,0xf0f0f0f0f000f00,0xfafafafafafafafa,0xfffffffff0f0f0f0,0x3333333333003300,0xffffffff0000cccc,0x5555000055550000],[0xffff0000ffffff00,0xaaaaaaaaaa00aa00,0x8888cccc8888cccc,0xaaaaaaaaeeeeeeee,0xcc00cccccc00cccc,0xcccccccc,0xffffffff00ff0000,0x5500550055005500,0xcc00cc00cc00cc00,0xffffffffffffff00,0xffff000000ff0000,0xffff3333ff003300,0xf0f0f0f000f000f0,0xff00f000ff00f0,0xaaaa0000aaff0000,0xff00ff000000ff00],[0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f00,0xfffffffffff0fff0,0xff0fff0fff00ff00,0xffffffff00ff00f0,0xffffaaaaffffaaaa,0xf0f0f0fff00ff00,0x3333ffff3300ff00,0xffffffffff000000,0x3333000033ff0000,0xf0fff0f0f0fff0f0,0xaaaaeeeeaaaaeeee,0xf0f0f0f000ff00f0,0xf000f000ff00ff00,0xcccccc00cccc,0xffffffffcc00cc00],[0xff00ff00ffffff00,0xffffffffcccc0000,0xf000f000ff00f0,0xffffffff0f000f00,0xfffffff0fffffff0,0x3300330033003300,0xffaaffaaffaaffaa,0xf0f0f0f0f0fff0f0,0xf0f0f0f0000000f0,0xfffffffffffff0f0,0xaa00aa00ff00ff00,0xff00ffffff00ff00,0x5555555500000000,0x5555505055555050,0xfafafaf0fffffff0,0xffff0000fff0],[0xff00,0xf0f0fcfcf0f0fcfc,0x33ff000033ff0000,0xff55ff55ff00ff00,0xffff00000000,0xff00ff00000000,0xcc00cc00cc00cc,0x5555555555505550,0xfffff0f000ff00f0,0xafafafafaaaaaaaa,0xfcfcf0f0fcfcf0f0,0xffffffff55005500,0xf000f000ff00f000,0xaaff0000aaff0000,0xffff0000ffff00,0xffff0f00ffff0f00],[0xff0fff00ff0fff00,0xff0000,0xc0c0c0c0c0c0c0c,0xff00ff0000000000,0xeeeeeeeeeeeeeeee,0xffff5500,0xffffffff00000f00,0xff000000,0xaaaaffffaa00ff00,0xccccc0c0ccccc0c0,0xfff0fff0fffffff0,0xf0f0f0f0f0f0000,0x5555550055555500,0xfc00fc00fc00fc00,0x505050555005500,0x2222222222222222],[0xf0f0f0f0f0f0f00,0xfafafafa,0xf000f0000000f00,0xf000f00ffff0f00,0xffffffff00ffff00,0xfafaf0f0fafff0f0,0xaa00ff00aa00ff00,0xff000000ff00ff00,0xff00ff00ff0000,0xffff00,0xcccccc00,0xf0f0f0f0fffff5f0,0x5050505055555050,0x55555500,0xf0f0f0f0f0f0fff0,0xfffff0f0fffffff0],[0xeeeeeeeeeeaaeeaa,0xccccccccccc0ccc0,0xffff0000fff00000,0xf000f000f0f0f00,0xf0fff0fff0fff0f0,0xccccff00ffcc,0xcccccc00cccccc00,0xff00ffccff00ffcc,0xccffccccccffcccc,0xf0ff0000f0ff0000,0xff55ff00ff55ff00,0xffff5500ffff5500,0xffffcc00ffffcc00,0xf0f0fff0f0f0fff0,0xff00f000ff00f000,0xffffffff0f0f0000],[0xffccffccff00ff00,0xfcf0fcf0fcf0fcf0,0x33003300ff00ff00,0xffff000000000000,0xbbaabbaabbaabbaa,0xf0f0000ff00,0xddddccccdd55cc00,0xaaaaaaaaeeeeeeaa,0xffffffffcccccccc,0xaaaaeeeeaa00ee00,0xf0f0f00,0xf0fff0f0,0xfffff0f0f0fff0f0,0xff0fff00,0xf0f0f000ffffff00,0xfffffffff0fff0f0],[0xf0f0000ff0fff00,0xf0f0f0f00000f00,0x3300ff003300ff00,0xf0f0f0f0fff0f0f0,0xff0000ffffff00,0xf0f0000000f0000,0xffffff0000ff0000,0xcccccccccccc,0xffff00ffff000000,0xffffff00ff00ff00,0xff00ff00ff00,0xfff00000fff0,0xf0f0fffff0f0fff0,0xffffff0000ff00,0xfff0f0f0fff0f0f0,0xf0f0f0f0a0a0a0a],[0xffff5555ffff5500,0xf000ff00f000ff00,0xf0fcf0fcf0fcf0fc,0xff00ff00ff000000,0xffffffff00cc00cc,0xf0f0f0f0fcfcfcfc,0xcccccccc00000000,0xaafeaafeaafeaafe,0xfc00fc00fc00fc,0x3330333033303330,0xfffcfffcfffcfffc,0xcfcccfcccfcccfcc,0xabaaabaaabaaabaa,0x300030003000300,0xffccffccffccffcc,0xaaaa0000aaaa],[0x2222eeee2222eeee,0x2a2a2a2a2222222a,0xaaaaaaaa22222222,0xaaaaaaaa222222aa,0xdd00dd00dd00dd00,0xf0ccfc00ffccfc,0x33333300,0x3030303033333330,0x8888888888888888,0xc0c0c0c0ccccccc0,0xc0c0c0ccc00cc00,0xf0f0000ff000000,0x4444444444444444,0xf0f0f0f0fff0f3f0,0xccccc0c0,0xfcfcf0f0],[0xff003300,0xf0f0f0f00000fff0,0xc0c0ccccccc0cccc,0xaafaaafaaaffaafa,0xffff0f00,0xfffffff0,0xffffffff0000,0xff00ffff00ff00,0xffffffff0000fff0,0xf0fcfcf0000cccc,0x3333303033ff30f0,0x33ff30f033ff30f0,0x5555555500005500,0xffffffff3300ff00,0xcccc4444cccc4400,0xdddddddddd00dd00],[0x5555dddd5500ddcc,0xffff0f0fffff0f00,0xffffffffaa00ff00,0xcccccccccccccc00,0xf0f00000ffff0000,0xfff0fff00000fff0,0xf0000000f0000,0xff00aa00ff00aa,0xf0f00000f0f0f00,0x55550000ff55ff00,0xcccc0000ffccff00,0xffccff00ffccff00,0xf0f0f0f0f5f0f5f0,0xffaaffaa,0xfff0fff0,0xf0000000f00],[0xffaa0000ffaa,0xf0000000f000000,0x5505550555005500,0x5555555555555500,0xfaf0faf0fff0fff0,0xaaffa0f0aaffa0f0,0xcc00cccccc00cc00,0xff00ffff00000000,0xcc0ccc0ccc00cc00,0xffff00ffffff0000,0xffff0f0fffff0000,0xffffff0000000000,0xffffff00ffff0000,0xfcfcfcfcfcf0fcf0,0xffffccccffffcc00,0xf0f0f0f00000f0f0],[0xf0f0fffff000ff00,0xff003300ff003300,0xff00aa00ff00aa00,0xfffff0f0ff00f000,0xfffff0f0fff0f0f0,0xfffffffff0f0fff0,0xff330000ff330000,0xffaa0000ffaa0000,0xfff00000fff00000,0xffff00ccffff00cc,0xaaaaaaaaaaffaaaa,0xf000f00,0x55005500,0xaaaaaaaaffaaffaa,0x5555555555550000,0xffffffffffaaffaa],[0xf000f000f000f000,0xbbbabbbabbbabbba,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0,0x3030303030303030,0xf000f0f0f000f0f0,0xcfcfcfcccfcfcfcc,0xaaaaa0a0aaaaa0a0,0x2a2aeeee2222eeee,0xaaaaeeee2222eeee,0xdddd1111dd001100,0xffffffff22222222,0xdd00dd00,0x5050f0f05555fff0,0x50f050f055ff55f0,0xccff0000ccff0000],[0xcfcf0000cccc0000,0xdddd0000dddd0000,0xeeee0000eeee0000,0xffff0000cccc0000,0xddddccccddddcccc,0xaaaaaaaaeeeeee00,0xfafafefefaf0fef0,0xeaeaeaeaeeeeeeea,0x33ff30f0,0xaaaaaa00,0xaaaaaaaa,0xfcf0fcf0,0x8888cccc8888cc88,0xffff00ffff00,0xff0000000000ff00,0xff0000ff000000],[0xf0fffff0f0fffff0,0x3303ff0f3300ff00,0x3333000033330000,0x3333222233ff22aa,0x3333330033333300,0x3333ffff3330fff0,0x5050505055555550,0x5555555511005500,0x8800cccccc00cccc,0x8888cccc8800cc00,0xa0a0a0a0aaaaaaa0,0xa0f0a0f0aaffa0f0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaa00aaaaaa00,0xaf00af00aa00af00],[0xc000cccccc00cccc,0xcccccccc8800cc00,0xcccccccc8888cc88,0xffff000000ffff00,0xf0f0f0f0fff5fff0,0xf0f0f0f0fffcfff0,0xaaaaaaaaee00ee00,0xaaaaaaaaeeeeaaee,0xff00ffaaff00ffee,0xfaf0faf0fef0fef0,0xfaf0fef0faf0fef0,0xcccc00cc,0xf0f0fcfc,0xf0fcf0fc,0x5555000055555500,0xcccc0000cccccc00],[0xffff000033ff0000,0xffff0000aaff0000,0xffff0000f0ff0000,0xffff0000ffff0f00,0xffff0000ffff5500,0xffff0000ffffcc00,0xffffaaaa00ff00aa,0xf0f0f0f0fcf0fcf0,0xffffccccccffcccc,0xaaaaaaaaeeaaeeaa,0xff00ffcc,0xff55ff00,0xffccff00,0xfff0fff0f0f0fff0,0xf0f00000f00,0xaaaa0000eeee],[0xff00ffffff00,0xff0f0000ff00,0xff550000ff00,0xffcc0000ff00,0xaaaaffffaaaaffaa,0xcccc0000cccc00cc,0xffff0000ffaa,0xaa00aa00ee00ee,0xaa00ee00aa00ee,0xffccff0000cccc,0xffffff00ff0000,0xf000f0c0f000f0c,0xf00cfcc0f00cfcc,0xf050f000f050f00,0xf0c0f000f0c0f00,0xf0f00000f000000],[0xf0f05000f0f0500,0xf0f0f0f00000c0c,0xf0f0f0f000f0000,0xf0f0f0f0c000c00,0xf0f0f0f0c0c0000,0xf0f0f0f0f000000,0xf0fff0f0000ff00,0xfff000000ff0000,0xfff0f0f00ff0000,0xffff3300ffffff00,0x3300333333003300,0x3303330333003300,0x33333300ffffff00,0x33ff33ff33ff0000,0x55005500ffff5500,0x5555ff550000ff00],[0x55ff000000ff0000,0x55ff555500ff0000,0x5f0f55005f0f5500,0x5f550f005f550f00,0xaa00aa00ee00ee00,0xffffaa00ffffff00,0xaa00ee00aa00ee00,0xaa0aaa0aaa00aa00,0xaaaaaa00ffffff00,0xaaffaaffaaff0000,0xcc00cc0ccc00cc0c,0xcc00ffffcc00cc00,0xcc44cc44cc00cc00,0xcccccccc0000cc00,0xcccccccccc00cccc,0xcccccccccc88cc88],[0xccccffcc0000ff00,0xccff00ffcccc0000,0xcf0fcf0fcc00cc00,0xcfcc0f00cfcc0f00,0xcfcf0f0fcccc0000,0xfffff000ffffff00,0xf0f00000f0ff0000,0xf0f0f0f0f0fcf0fc,0xf0fff0faf0fff0fa,0xf0fff0fff0ff0000,0xf3fff0f0f3fff0f0,0xfafff0f0fafff0f0,0xff00ffcc0000cccc,0xff00ffffff000000,0xff0f0f0fff000000,0xff555555ff000000],[0xffccff00cccc0000,0xffffff000000ff00,0xffffff00aaaaaa00,0xffffffaaaaaaaaaa,0xffffffffff00ffcc,0xffffffffaaaaffaa,0xffffffff0000ffaa,0xffffffff000f0000,0xffffffff00ff00aa,0xffffffff0f000000,0xffffffff0f0f0f00,0xffffffff33ff0000,0xffffffffaaff0000,0xfffffffff000ff00,0xfffffffff0f0fcfc,0xfffffffff0ff0000],[0xfffffffffcf0fcf0,0xfffffffffcfcf0f0,0xffffffffff003300,0xffffffffff00aa00,0xffffffffff00f000,0xffffffffff330000,0xffffffffffaa0000,0xfffffffffff00000,0xfffffffffff0f0f0,0xffffffff05000500,0xff0f0000ff000000,0xff550000ff000000,0xffff0000ff330000,0xffff0000ffaa0000,0xffff0000ffff00cc,0xffffaaaaff00aa00],[0xf0f0f0f0f5f5f0f0,0xfafafafafffffafa,0xfafaf0f0fffff0f0,0xaaaaaaaaaaeeaaee,0xcc00cc,0xf0f0000,0x55550000,0xcc00cc00,0xcccccccc00cc00cc,0xffffaaaa,0x550000005500,0xfafa0000fafa,0xffff00ff00000000,0xffff0000aaaa,0x55000000550000,0xfa00fa00fa00fa],[0xff0000ffff0000,0xff00ff00aa00aa,0xffffff00000000,0x500050005000500,0x505000005050000,0xf0a0f0a0f0a0f0a,0xf0f0a0a0f0f0a0a,0x33330000ffff0000,0x5500000055000000,0x5550555055505550,0xaaaa0000ffff0000,0xaaaaaaaaffffaaaa,0xaaaaffaaaaaaffaa,0xaaaaffffaaaaaaaa,0xaaffaaaaaaffaaaa,0xaaffaaffaaaaaaaa],[0xafaaafaaafaaafaa,0xafafaaaaafafaaaa,0xcccccccccccc0000,0xf5f0f5f0f5f0f5f0,0xf5f5f0f0f5f5f0f0,0xfa00fa00fa00fa00,0xfafa0000fafa0000,0xff000000ffff0000,0xff00ff0033003300,0xff00ff00aa00aa00,0xff00ff00ffccffcc,0xffaaaaaaffaaaaaa,0xffaaffaaaaaaaaaa,0xfffafffafffafffa,0xffff000033330000,0xffff0000aaaa0000],[0xffff0000ffffcccc,0xffff5555ffff0000,0xffffaaaaaaaaaaaa,0xffffccccffff0000,0xfffffafafffffafa,0xffffffaaffffffaa,0xffffffff55550000,0xfffffffffafafafa,0xffffffffffffaaaa]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1e1e1e1e1e1e1e1e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,0x10]
def n1_QM : List Nat := [1,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x2e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2c2c2c2c2c2c2c2c
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,0x20]
def n2_QM : List Nat := [1,2,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x1e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x20]
def n3_QM : List Nat := [1,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d2_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 := lowSearch n3_B n3_l2 (by decide +kernel)

def n4_T : Nat := 0x3e3e3e3e3e3e3e3e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x10,0x20]
def n4_QM : List Nat := [1,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 7 5 3 8 0x1249 0x7fff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x1e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x6e6e6e6e6e6e6e6e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20,0x40]
def n5_QM : List Nat := [1,0x10,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0xacacacacacacacac
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [4,8,0x20,0x80]
def n6_QM : List Nat := [1,2,0x10,0x40]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 3 := lowSearch n6_B n6_l2 (by decide +kernel)

def n7_T : Nat := 0xbcbcbcbcbcbcbcbc
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x10,0x20,0x80]
def n7_QM : List Nat := [1,2,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xbebebebebebebebe
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n8_QM : List Nat := [1,0x40]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 3 6 2 4 0x555 0xfff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 2 [0x1e0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x2e002e002e002e
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x20]
def n9_QM : List Nat := [1,0x10,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d3_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 := lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x3a803a803a803a8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n2_B n2_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,0x20,0x80,0x100,0x200]
def n10_QM : List Nat := [1,2,4,0x10,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x4e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0x3aa03aa03aa03aa
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n3_B n3_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,0x20,0x80,0x100,0x200]
def n11_QM : List Nat := [1,4,0x10,0x40,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 1 [0]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x8fa08fa08fa08fa
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x800]
def n12_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 0 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 := lowSearch n12_B n12_l3 (by decide +kernel)

def n14_T : Nat := 0x2ef02ef02ef02ef0
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],false),(0x3333333333333333,3,[0,2,3],false),(0x4444444444444444,3,[2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n14_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n14_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n14_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n14_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n14_B n3_B n3_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n14_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0,2,3,4,1,6,7,5]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 9 3 [0x4407c503a121f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 6 [0x213211]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
def n14_x4 := toC16 n14_d4
set_option maxHeartbeats 0 in
theorem n14_len4 : 3 = n14_d4.length := by decide +kernel
def n14_d5_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 := levelStep_fast (nl := 3) (nx := n14_x4) (decHints n14_P 20 [0x21251212149e0400,0x73362]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 := lowSearch n14_B n14_l5 (by decide +kernel)

def n15_T : Nat := 0x3efe3efe3efe3efe
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n15_B n4_B n4_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n15_QM : List Nat := [1,0x100,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x808a808a808a808a
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,0x80,0x8000]
def n16_QM : List Nat := [1,4,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d3_0 := decStates n16_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 := lowSearch n16_B n16_l3 (by decide +kernel)

def n17_T : Nat := 0x88ba88ba88ba88ba
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x10,0x20,0x80,0x800,0x8000]
def n17_QM : List Nat := [1,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x8afa8afa8afa8afa
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x8000]
def n18_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 := lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0x8bfc8bfc8bfc8bfc
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n19_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n19_B n0_B n0_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def n19_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0,2,3,1]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d5_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5_0 : LevelN true n19_T 5 n19_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 16 [0xe211121136e032e0,0x1e11]) n19_cfg (LevelN_nil true n19_T 4) rfl rfl (by decide +kernel)
def n19_d5 : List (List Nat) := n19_d5_0
theorem n19_l5 : LevelN true n19_T 5 n19_d5 := n19_l5_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 := lowSearch n19_B n19_l5 (by decide +kernel)

def n20_T : Nat := 0x8bfe8bfe8bfe8bfe
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0x1111111111111111,3,[2,3],false),(0x505050505050505,3,[1,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n20_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n20_B n3_B n3_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,2,3,4,5,6,7,8,9,11,15],[0,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def n20_QM : List Nat := [1,0x400,0x1000,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 31 11 5 32 0x4210842108421 0x7fffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[1,0,2,3,4,10,5,7,9,6,8,11,12,13,14,17],[19,15,16,18]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d2_0 := decStates n20_I wBank 9 1 [0xc16e4530]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 0 []) n20_cfg (LevelN_nil true n20_T 1) rfl rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxHeartbeats 0 in
theorem n20_len2 : 1 = n20_d2.length := by decide +kernel
def n20_d3_0 := decStates n20_I wBank 9 11 [0x6d22988c08ab831,0x2e4a46094229c0c,0x52ba3691860da463,0x2f07860b72a182ec,0x4447860bc2a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 := levelStep_fast (nl := 1) (nx := n20_x2) (decHints n20_P 4 [0x4004]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxHeartbeats 0 in
theorem n20_len3 : 11 = n20_d3.length := by decide +kernel
def n20_d4_0 := decStates n20_I wBank 9 16 [0x5e95af47c60b82b,0xa5b121f18048ac6,0x4a114b8604529181,0x51f898faec7d723e,0x2c30302b181b4acd,0x1283cba181]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 11) (nx := n20_x3) (decHints n20_P 51 [0x15502b01b41200b,0x4600112200090322,0x18621a1157103b90,0x871a7]) n20_cfg n20_l3 n20_len3 rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxHeartbeats 0 in
theorem n20_len4 : 16 = n20_d4.length := by decide +kernel
def n20_d5_0 := decStates n20_I wBank 9 9 [0x38f9147e2836121f,0x1f5f0f9187c603e2,0xc06c30]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5_0 : LevelN true n20_T 5 n20_d5_0 := levelStep_fast (nl := 16) (nx := n20_x4) (decHints n20_P 164 [0x2272e23162b10220,0x11e2121000200223,0xb00b01e11e011101,0x1011263b2131e05,0x1001031131115810,0x1223e030021e01e2,0xb2118121221e16e0,0xe03032e06336b724,0x132e15e03e201011,0x3124b202011a2323,0x101e1223232221b1,0x948b7b52e12115e0]) n20_cfg n20_l4 n20_len4 rfl (by decide +kernel)
def n20_d5 : List (List Nat) := n20_d5_0
theorem n20_l5 : LevelN true n20_T 5 n20_d5 := n20_l5_0
def n20_x5 := toC16 n20_d5
set_option maxHeartbeats 0 in
theorem n20_len5 : 9 = n20_d5.length := by decide +kernel
def n20_d6_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l6_0 : LevelN true n20_T 6 n20_d6_0 := levelStep_fast (nl := 9) (nx := n20_x5) (decHints n20_P 26 [0x1ba1708020201001,0x420b29151621]) n20_cfg n20_l5 n20_len5 rfl (by decide +kernel)
def n20_d6 : List (List Nat) := n20_d6_0
theorem n20_l6 : LevelN true n20_T 6 n20_d6 := n20_l6_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 7 := lowSearch n20_B n20_l6 (by decide +kernel)

def n21_T : Nat := 0xa8eca8eca8eca8ec
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 0 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xaaacaaacaaacaaac
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n22_B n6_B n6_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[2]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [4,8,0x20,0x80,0x200,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,0x10,0x40,0x100,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d3_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 1 [0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0xaafcaafcaafcaafc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n23_B n6_B n6_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 1 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0xaef0aef0aef0aef0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n24_B n7_B n7_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x5e0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n26_T : Nat := 0xaefeaefeaefeaefe
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,0x100,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 := lowSearch n26_B n26_l3 (by decide +kernel)

def n28_T : Nat := 0xbefebefebefebefe
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n28_B n8_B n8_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13,15],[0,8,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def n28_QM : List Nat := [1,0x100,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d4_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0x7e0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 := lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0xeaeceaeceaeceaec
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n6_B n6_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,2,0x10,0x100,0x400,0x1000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d4_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 2 [0]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 := lowSearch n29_B n29_l4 (by decide +kernel)

def n31_T : Nat := 0xeefaeefaeefaeefa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n31_QM : List Nat := [1,4,0x100,0x1000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d3_0 := decStates n31_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 := lowSearch n31_B n31_l3 (by decide +kernel)

def n34_T : Nat := 0xf88aa000f88aa
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,16,20),(3,1,9),(4,0,16)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x3333333333333333,4,[0,4,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[4,3,2,1],true),(0x33003300330033,3,[0,4,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n34_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 1) n34_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n34_B n12_B n12_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[1,3,5,7,11,15,16,17,18,19],[0,2,4,6,8,9,10,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,8,0x20,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x80000]
def n34_QM : List Nat := [1,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 5 5 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[5,0,1,3,2,4,6]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d3_0 := decStates n34_I wBank 9 1 [0x4d7e4a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 9 2 [0x98ed7e3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 1) (nx := n34_x3) (decHints n34_P 2 [0]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 2 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 2) (nx := n34_x4) (decHints n34_P 12 [0x653312210421]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 := lowSearch n34_B n34_l5 (by decide +kernel)

def n35_T : Nat := 0xafaffcc0afaffcc
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,16,20),(3,0,8),(4,1,17)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n35_B n14_B n14_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,4,5,16,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n35_QM : List Nat := [1,2,0x10,0x20,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[0]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d6_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 2 [0x20fe0]) n35_cfg (LevelN_nil true n35_T 5) rfl rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 := lowSearch n35_B n35_l6 (by decide +kernel)

def n36_T : Nat := 0x88bbf8ea88bbf8ea
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n36_B n20_B n20_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,3,5,6,7,11,12,13,14,15,16,17,19,20,21,23,27,31],[0,2,4,8,9,10,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,0x20,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n36_QM : List Nat := [1,4,0x10,0x100,0x200,0x400,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d7_0 := decStates n36_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_0 : LevelN true n36_T 7 n36_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 2 [0x1afe0]) n36_cfg (LevelN_nil true n36_T 6) rfl rfl (by decide +kernel)
def n36_d7 : List (List Nat) := n36_d7_0
theorem n36_l7 : LevelN true n36_T 7 n36_d7 := n36_l7_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 8 := lowSearch n36_B n36_l7 (by decide +kernel)

def n37_T : Nat := 0x8abbfac88abbfac8
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0x3333333333333333,6,[0,2,4,3],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,2,4,1],false),(0xaaaaaaaaaaaaaaaa,5,[1,3,4,2],false),(0x5555555555555555,5,[2,1,3,4],false),(0x3300330033003300,3,[0,2,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xf000f000f000f0,4,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n37_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 1) n37_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n37_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n7_B n7_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,6,7,9,11,12,13,14,15,16,17,19,20,21,23,25,27,31],[0,1,2,4,5,8,10,18,22,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x80000000]
def n37_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x40000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 8 8 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0,2,1,6,4,3,7,5,8,9]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d5_0 := decStates n37_I wBank 9 1 [0x22a3b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 2 [0x73]) n37_cfg (LevelN_nil true n37_T 4) rfl rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
def n37_d6_0 := decStates n37_I wBank 9 2 [0x68fc2c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 1) (nx := n37_x5) (decHints n37_P 52 [0x8632223303704554,0x5454113166131113,0x3111232666703013,0x1131]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 2 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 2) (nx := n37_x6) (decHints n37_P 20 [0xe0545414511e21e0,0x81915e2b]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 := lowSearch n37_B n37_l7 (by decide +kernel)

def n38_T : Nat := 0xa8ecffeca8ecffec
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n38_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 4) n38_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 16) n38_B n21_B n21_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,27,29,31],[0,1,4,16,17,20,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def n38_QM : List Nat := [1,2,0x10,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 3 3 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0,1,3,2]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d4_0 := decStates n38_I wBank 9 1 [0x2e2f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 0 []) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
def n38_d5_0 := decStates n38_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 := levelStep_fast (nl := 1) (nx := n38_x4) (decHints n38_P 6 [0x320110]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 := lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0xa8fdffeea8fdffee
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,0,8),(4,0,16)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[1,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n39_B n20_B n20_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,27,29,31],[0,4,17,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x20000000,0x80000000]
def n39_QM : List Nat := [1,0x10,0x20000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 1 1 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[0]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n39_d7_0 := decStates n39_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 2 [0x1efe0]) n39_cfg (LevelN_nil true n39_T 6) rfl rfl (by decide +kernel)
def n39_d7 : List (List Nat) := n39_d7_0
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := n39_l7_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 := lowSearch n39_B n39_l7 (by decide +kernel)

def n41_T : Nat := 0xeaeaefeceaeaefec
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := [(0x3333333333333333,4,[0,3,2,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xffff0000ffff,4,[1,0,3,2],false),(0x303030303030303,3,[0,3,4],false),(0x333300003333,3,[0,3,2],false),(0x5500550055005500,3,[4,2,1],true),(0xf000f000f000f,3,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n41_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n41_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n41_B n6_B n6_L (by decide +kernel)
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[2,3,5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,4,12,16,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t := mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n41_QM : List Nat := [1,2,0x10,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 9 9 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_P : List (List Nat) := [[2,3,5,4,0,7,1,9,6,10,11,12,15,13,8,14],[16,17]]
def n41_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n41_d3_0 := decStates n41_I wBank 9 4 [0x1181a4d230246243,0x8b0d4884d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n41_P 0 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxHeartbeats 0 in
theorem n41_len3 : 4 = n41_d3.length := by decide +kernel
def n41_d4_0 := decStates n41_I wBank 9 7 [0x249a4e268f86237,0x11c1a09238262e4e,0x90d92c8809]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 := levelStep_fast (nl := 4) (nx := n41_x3) (decHints n41_P 8 [0x7a79a970b]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxHeartbeats 0 in
theorem n41_len4 : 7 = n41_d4.length := by decide +kernel
def n41_d5_0 := decStates n41_I wBank 9 9 [0xfc363f320fc262f,0x2f86e09178247e35,0x68dc3037]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 := levelStep_fast (nl := 7) (nx := n41_x4) (decHints n41_P 67 [0x1b55002202330333,0xa0b01b153b2b3965,0x24453b4b30002220,0x500102205881e214,0x117532b88353b]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxHeartbeats 0 in
theorem n41_len5 : 9 = n41_d5.length := by decide +kernel
def n41_d6_0 := decStates n41_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 := levelStep_fast (nl := 9) (nx := n41_x5) (decHints n41_P 48 [0x60b6161606a64694,0x34841141b1404243,0x17304b2b01105b10,0x1116b1]) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_d6 : List (List Nat) := n41_d6_0
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := n41_l6_0
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 := lowSearch n41_B n41_l6 (by decide +kernel)

def n43_T : Nat := 0xfeeefef0feeefef0
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n43_B n29_B n29_L (by decide +kernel)
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[0]],[4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,28,29,30,31],[0,1,2,3,8,16,20,24])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t := mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_QM : List Nat := [1,2,4,8,0x100,0x10000,0x100000,0x1000000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 1 1 255 24 8 256 0x10101010101010101010101010101010101010101010101 0xffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_P : List (List Nat) := [[0]]
def n43_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n43_d5_0 := decStates n43_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5_0 : LevelN true n43_T 5 n43_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n43_P 2 [0x4e0]) n43_cfg (LevelN_nil true n43_T 4) rfl rfl (by decide +kernel)
def n43_d5 : List (List Nat) := n43_d5_0
theorem n43_l5 : LevelN true n43_T 5 n43_d5 := n43_l5_0
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 := lowSearch n43_B n43_l5 (by decide +kernel)

def n44_T : Nat := 0xfafafefe22ffeef0
def n44_R : List Nat := [0,1,2,3,4,5]
def n44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,0,16),(5,1,33)]
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := [(0x5555555555555555,8,[2,5,1,3,4],false),(0xcccccccccccccccc,8,[5,2,0,3,4],false),(0x4444444444444444,7,[2,5,3,4],false),(0xf0f0f0f0f0f0f0f,8,[0,5,1,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0x3333333333333333,7,[0,2,5,4,3],false),(0x5050505,4,[1,4,3],false),(0xaaaaaaaa,5,[2,4,3,1],false),(0x44444444,4,[2,3,4],false),(0xffff0000ffff0000,6,[3,1,2,0,5],true),(0xffff0000ffff,6,[1,0,2,5,3],false),(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff000000ff000000,4,[5,0,2,1],false),(0x44004400440044,4,[2,4,5],false),(0xf000f000f000f000,4,[5,0,1,4],false),(0xf000f000f000f00,4,[0,5,1,4],false),(0xff00ff00ff00ff00,6,[5,0,2,1,4],false),(0x33333333,4,[0,4,2,3],false),(0xf000f00,3,[0,1,4],false),(0x5000500050005,4,[1,4,5],false),(0x4040404,3,[3,4],false),(0xcccc0000cccc0000,4,[3,0,2,5],true),(0x1111000011110000,3,[3,5,2],true),(0x88888888,4,[2,3,4],false),(0x555500005555,5,[1,2,5,3],false),(0x333300003333,5,[0,2,5,3],false),(0xf000f000,3,[0,1,4],false),(0x8080808,3,[3,4],false),(0xa0a0a0a,4,[3,4,1],false),(0xf0f0f0f0,4,[3,4,1,0],true),(0x33003300330033,4,[2,0,4,5],false),(0xffffffff,7,[0,2,1,4,3],false),(0xc0c00000c0c0000,3,[3,5,0],true),(0x3000300030003,3,[0,4,5],false),(0x3030303,3,[0,4,3],false),(0xc000c000c000c,4,[0,4,5],false),(0xc0c0c0c0c0c0c0c,6,[0,5,3,4],false),(0x4000400040004,3,[4,5],false)]
set_option maxHeartbeats 0 in
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n44_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n39_B n39_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n44_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n44_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n43_B n43_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 24) n44_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 12) n44_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 8) n44_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 8) n44_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 8) n44_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 18) n44_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 16) n44_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 3) n44_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 12) n44_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 3) n44_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n44_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n44_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 18) n44_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n44_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 2) n44_B n0_B n0_L (by decide +kernel)
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(5,[(1,2,4),(0,0,5)]),(20,[]),(4,[(0,2,3)]),(1,[(1,0,4)]),(21,[]),(22,[]),(23,[]),(1,[(1,0,3)]),(17,[(0,3,4)]),(1,[(1,0,3),(3,4,5)]),(5,[(1,2,4)]),(4,[(0,1,3)]),(0,[(1,1,3)]),(24,[]),(25,[]),(26,[]),(1,[(3,0,4)]),(9,[(2,0,4)]),(9,[(2,0,4),(3,2,4)]),(27,[]),(9,[(3,2,4)]),(5,[(3,2,4)]),(28,[]),(29,[]),(30,[]),(31,[]),(4,[(3,2,3)]),(32,[(3,3,4)]),(1,[(1,3,4),(3,0,5)]),(2,[(3,1,3),(1,1,2)]),(1,[(3,0,4),(1,0,3),(3,4,6)]),(2,[(1,1,2)]),(1,[(3,0,4),(1,0,3),(0,4,6)]),(1,[(3,0,4),(1,1,5)]),(3,[(1,3,4)]),(33,[]),(5,[(1,1,3)]),(34,[]),(35,[]),(1,[(3,0,4),(1,3,5)]),(1,[(1,0,3),(2,4,5)]),(0,[(1,1,4)]),(2,[(1,1,3)]),(1,[(1,0,4),(3,3,5)]),(2,[(1,1,2),(1,3,4)]),(5,[(1,0,2)]),(5,[(1,2,3)]),(2,[(1,2,3)]),(0,[(3,1,3)]),(1,[(3,0,3)]),(2,[(3,1,2)]),(36,[]),(3,[(3,3,4)]),(3,[(3,3,4),(2,2,5)]),(37,[]),(0,[(1,1,3),(3,4,5)]),(2,[(1,1,2),(3,3,4)]),(5,[(1,2,4),(3,0,5)]),(1,[(3,3,4),(1,0,5),(1,0,3)]),(0,[(1,3,4),(3,1,5),(1,1,3)]),(1,[(1,3,4),(3,0,5),(1,0,3)]),(2,[(1,2,3),(3,1,4),(1,1,2)]),(5,[(1,3,4),(3,2,5),(1,2,4)]),(5,[(1,2,4),(1,3,5)]),(1,[(1,0,3),(0,4,5)]),(5,[(1,0,2),(1,2,4)]),(1,[(3,3,4),(1,0,3)]),(1,[(1,3,4),(1,0,3)]),(0,[(1,1,3),(1,3,4)]),(2,[(1,2,3),(1,1,2)]),(5,[(1,3,4),(1,2,4)]),(1,[(1,0,3),(0,4,5),(1,3,4)]),(0,[(1,0,4)]),(2,[(3,2,3)]),(38,[]),(2,[(3,2,3),(1,1,4)]),(5,[(1,0,1)]),(2,[(1,2,3),(3,1,4)]),(5,[(1,3,4),(3,2,5)]),(5,[(1,3,4)]),(2,[(1,0,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22,23,25,29,33,34,35,36,37,38,39,41,42,43,44,45,46,47,49,51,52,53,54,55,57,59,60,61,62,63],[0,1,2,3,8,12,24,26,27,28,30,31,32,40,48,50,56,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t := mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x20000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n44_QM : List Nat := [1,2,4,8,0x100,0x1000,0x1000000,0x4000000,0x8000000,0x10000000,0x40000000,0x80000000,0x100000000,0x10000000000,0x1000000000000,0x4000000000000,0x100000000000000,0x400000000000000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 101 101 262143 46 18 262144 0x40001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_P : List (List Nat) := [[4,14,17,13,6,7,15,21,8,11,24,51,3,16,19,32],[1,27,0,2,12,43,20,10,71,33,30,9,26,35,45,28],[39,68,42,18,34,47,5,46,41,58,31,74,37,44,40,57],[67,75,29,25,64,94,22,23,55,77,48,69,72,54,104,201],[105,126,187,220,84,92,101,110,108,130,166,139,147,97,112,133],[213,53,306,38,109,113,128,137,146,143,152,164,168,200,536,66],[102,103,114,129,117,121,124,198,127,132,162,141,202,144,161,153],[185,651,268,237,316,61,93,107,148,115,118,182,131,125,210,184],[189,142,159,170,197,203,221,303,324,326,111,165,167,116,122,192],[190,135,140,80,186,199,188,257,307,381,382,238,241,250,322,325],[983,217,195,150,160,119,172,120,178,123,212,183,216,214,138,98],[158,151,169,219,225,204,179,163,379,236,462,227,383,281,622,320],[337,341,345,377,87,364,460,469,56,100,106,222,149,223,194,211],[174,215,134,136,193,145,171,177,156,157,154,196,181,209,226,180],[224,242,260,261,360,254,255,299,258,263,532,584,243,249,365,269],[279,276,287,288,290,624,309,312,311,321,510,60,368,370,412,576],[579,559,466,470,422,36,173,155,218,176,208]]
def n44_d3_0 := decStates xRoots6 wBank 9 3 [0x2806460a827300a8,0xc8c9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n44_P 0 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxHeartbeats 0 in
theorem n44_len3 : 3 = n44_d3.length := by decide +kernel
def n44_d4_0 := decStates xRoots6 wBank 9 14 [0x6f021d06e27804d2,0x10e8063040874138,0x83186043a018c20,0x20c629460c62010e,0xd0180230c18c02a,0x2515830a30a8f093,0x20531b1598a298d1,0x27190047]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 := levelStep_fast (nl := 3) (nx := n44_x3) (decHints n44_P 6 [0xb0f62f62f52fb0f4]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxHeartbeats 0 in
theorem n44_len4 : 14 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n44_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 14) (nx := n44_x4) hs n44_cfg n44_l4 n44_len4 rfl
def n44_d5_0 := decStates xRoots6 wBank 9 48 [0x33241e4b31e140b3,0x241804631d20c3c9,0x402094e906010f47,0x506000200b1c4501,0xc028a084140300,0x719b92a013581021,0xe0400a063c02004,0xa0c0c02004e3000,0x5050051217014140,0x6060282802890b00,0x13c02698b8140131,0x69018ae4f00a2436,0xa37009ac3237004,0xa243f04014028a0,0x62b80512058180a0,0x5031e008027182c0,0x802818000e0200,0x69830040138c9207,0x2a07009a60b1e004,0x500d2400258026a8,0x2000f006698200a0,0x4ca69800f60532a2,0xe040ca06003d,0x1931c00020d06503,0x70106503000dc,0x720600240101c818,0x11038d500030080,0x10300120040e40c0,0x1201c69800180207,0xc071a62b0714e38,0x25c1c6b0e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 := n44_g5 (decHints n44_P 32 [0x5c4660b30f50fc0f,0xc74abb0f3b06465c,0xf6b0f0e2b1e43b77,0xf4fecc0f6c0]) (by decide +kernel)
def n44_d5_1 := decStates xRoots6 wBank 9 48 [0x364a9a60011838d6,0x10cb061080871818,0x4830de043a468100,0x45021d20c63810e,0x10e906320087483,0x7183050043a418c9,0x163c021560c1e810,0x3008718d00e043,0xc021d24e021560,0xb07c688d87c4aa6,0x39052483c0796600,0x102e028292404014,0x3b14ab0600884718,0x4ca3440c36371a40,0x14e061b32cd3030d,0x538d0041032c5631,0x3ce52c0d893159c0,0x12e89c6f2e8522b3,0x4ab0a0183a788318,0x3a400071b9c6071b,0x7b1a1f09b0600998,0x78200a7a4787b8e8,0x53c02a08029e82,0x1721403014f20302,0x432e818c22e81822,0xd0b24d831]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_1 : LevelN true n44_T 5 n44_d5_1 := n44_g5 (decHints n44_P 58 [0x2ff8fd0f81fc3f70,0xe3b998c8852ff4f6,0x113baa3b3b13c990,0xb4491f64cc0f2e3b,0x2e3b70e2ba2b2b4a,0xa1f31f773b3bdbdb,0x50f30f9b62f52f]) (by decide +kernel)
def n44_d5_2 := decStates xRoots6 wBank 9 30 [0x3c011560c1e808e3,0x1c04659980e0232c,0x4011c60c01156340,0x47493804558001,0x101560c8f9560c32,0x19212ac18c42cc19,0x18bc785983244558,0x62b03166000f334d,0xbc0e698003c0634,0x2b039c62b0395634,0x501849c8c1855800,0x14c0ace506490b91,0x18972e801252d85,0x4993279030465d,0x4e321740c93974]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_2 : LevelN true n44_T 5 n44_d5_2 := n44_g5 (decHints n44_P 9 [0x9b9bc0ff8fd0f72f,0x72f81f91f]) (by decide +kernel)
def n44_d5 : List (List Nat) := (n44_d5_0 ++ (n44_d5_1 ++ n44_d5_2))
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := (LevelN_append n44_l5_0 (LevelN_append n44_l5_1 n44_l5_2))
def n44_x5 := toC16 n44_d5
set_option maxHeartbeats 0 in
theorem n44_len5 : 126 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n44_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 126) (nx := n44_x5) hs n44_cfg n44_l5 n44_len5 rfl
def n44_d6_0 := decStates xRoots6 wBank 9 48 [0xe3c96e0700940f3,0x515e044d15e791dc,0x7281fc18c62ec049,0x30fa5d8001c7d35,0x57064a8bb064a4bb,0x1c7a35c0019671,0x7094d7061e8bb0,0x4089b2bc18252ec0,0x28e26b8093657,0x287135c0008389aa,0x792e00044acd5000,0x6b8000a673d800c,0x80300a0e000f34,0x3940c04018052300,0xa01805071f00c02,0x2c000e80c028a800,0x1805160001406014,0x100c0283800420,0x51503008060148c0,0xc0279800100300,0x141c7803009e6d1,0x2a03009ae000a00c,0x1805133f00c02798,0x20300c02898000c0,0x51305818060144c6,0xc02898000e0300,0x7383006013cc9207,0x40e009ce0407004,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_0 : LevelN true n44_T 6 n44_d6_0 := n44_g6 (decHints n44_P 167 [0x2f62f1db0fe0f03b,0x6f3dec40f3d93335,0xabab42b61b6230f6,0x2b6f40dfd3fec064,0xfa76f09f250dfec,0x50df0f40df19f6b5,0x81e693f8f39f29f2,0x1e6a66fc66b6fc66,0x9b3a49f44e6a666a,0xba1f3b531fa83b31,0xc293b98c2e90e3ba,0xb6ab212b6a2d0f6c,0x4cd0f91f14642122,0x12b6fc2b1f060f0a,0x41f3bb0f3b3b91f,0x73b7e0f06bd282f0,0x1f6081f760017606,0xca1f381f70e0f604,0xb1f4]) (by decide +kernel)
def n44_d6_1 := decStates xRoots6 wBank 9 48 [0x400a06364a804d7,0x464002004e704840,0x2004eb0581808014,0x26a81c080138c0e0,0x4583e009e2101f00,0x1f004d50e0f8026a,0x27882c7c0139400,0x5c0e0f009e6061f0,0x505004f50d028026,0x26b014140135c3,0x3d80a0a009ec0505,0x805004f51082802,0x4d7000b0140144c,0x181814013cc220a0,0x6013cc0006050051,0x640627805130313,0x65004d51b1b8026b,0x26a8d9960135c6c,0x24041000a0624080,0x9a63a08004d30,0x4d32c04002699682,0x1fc200134d381000,0x1a009ac4408004d3,0x4d704068026a814,0x1824340134c281a0,0x436009a6091b004d,0x1ae00040e4028a8c,0xa074027a8007201,0x37009ae370096e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_1 : LevelN true n44_T 6 n44_d6_1 := n44_g6 (decHints n44_P 417 [0x75cc0f05c3b86f70,0xa7caadbdba9badb7,0xab3ba9b3ea00a9,0x9b31fa9b96f3da9b,0xa9a7ca31ff4fa1fa,0x5f93ba81faaa9baa,0xb11e93b998c3b3b0,0xb10e3b13cf0f3b13,0xb993b5c3b0eec7e3,0xb13cbb1f0f3b3e13,0x9998c98c93e3b183,0xc3b13b1e13b9993b,0x360e0f15f01e3b13,0x3e3f25f4592f4418,0x446372f32236413b,0xe3f3b1018d0f1431,0xcca6fcccc725f100,0xb2bb6f2b7eb74445,0xbc6f1e2b55443b72,0x2b88fc2b5cc0f0e2,0xb9b2b2bbcf2b3b88,0x72b5c4e2b5c2b83,0x63b662b5c05c959f,0x93eadbdb77adb966,0xb009b9667662baaa,0xd6f3b7001e63b66d,0xbdbdb1e3b66773b7,0xe6767767070703b3,0xdb2e677767009b91,0x7dbdb666762b67db,0x2b6332242b2b6456,0x2b62262b2b662b33,0x6337333700303033,0x7779b7441e03db22,0xdb5c5c7d6f5c7779,0x41e0dbdb2b2b5c5c,0xf70e2b0003b73b74,0x2f3f2e2b002b2bc6,0xca2f8218201e304f,3]) (by decide +kernel)
def n44_d6_2 := decStates xRoots6 wBank 9 48 [0x145800080f80515,0x40500a2c0017014,0xa240802804f4000,0x402804f6000b00a0,0x4027902c0a013582,0xc0500a240602,0x5700a24062b804f2,0x6a2011004f519018,0x88026a83444013,0x40135c0c22009e20,0x1ae0810804f4000b,0x33480278800d001,0x48013545824009e2,0x9ce0612004f10e0,0x7148080273900040,0x29182c000200a0,0x1c04013ac160601,0x800a2a0701004e3,0x2c040051100200,0xa2a0008820028a8,0x604004f1000fc100,0x4f10001810014440,0x1902014440c8100,0x59800282c00a2632,0x4d715804b71e004,0x38a4220135c001e0,0x420009ce0020804d,0x50720880027387,0x7991c025982c2220,0x280600a261403004,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_2 : LevelN true n44_T 6 n44_d6_2 := n44_g6 (decHints n44_P 322 [0x2f272f122b63c14f,0x6fb0df63b1e0b4ca,0x66135f1eb0b2337c,0x2b443b166114ab33,0x3445fe3f6e2b442b,0x1e5223b3abe6f343,0x4114ab4463ab33eb,0xbabe6f6611663b14,0x7664425f3e616162,0x7ab6762babb2f667,0xc150b511a6f3e676,0xabab1a1abab51eb3,0x8892f40620eab4d1,0x66811e80b2110b0b,0xc663b3b83c5491f8,0x2b2b3b13b3b663c3,0x63b6223b63e3b13b,0xeb981e63b113b116,0xf24fb1f60fc2f40f,0x111ad2fa9a9aaa60,0x2e2b14e2b13b166a,0x113b11835f16b80b,0x61666162b661166a,0xb62b663b3c66aa66,0x1666db66db6fc63,0xf1e3b2b2bb0f1e3b,0xbb3b82f1e3bf4f24,0xba51f33825403f6f,0x223b3b11eb241239,0x1033669b9]) (by decide +kernel)
def n44_d6_3 := decStates xRoots6 wBank 9 48 [0x600a268203004f3,0x661e03004f319208,0x81802899040c013,0x3058000c0144c161,0x4027982c640600a2,0x34c1607009b62f03,0xb03804d30001c02,0x3002599240e0134c,0x3009ec1c28804d30,0x4d60688c027b0804,0x1846013c8002300,0x3b009e4001d804d6,0x93a578113a57818,0x335c00070c80d130,0x6430200ccf000380,0x28067681808033a,0x770003a0a01a4a1d,0xa0a01a4c050500c,0x1a4c210500cee000,0x500ced00084140,0x5070002014034941,0x280675800220a01,0x768000e0a01a4607,0x281d01a4a140e80c,0x3c00070e80d31000,0x4000dc06738dc065,0xa034d01005019f,0x4982805019dc0004,0x5019f4000a01406,0x3814069901c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_3 : LevelN true n44_T 6 n44_d6_3 := n44_g6 (decHints n44_P 164 [0xf01e6f641651fbd7,0x2b1e6e0f034f76b2,0x1f3e631f60f66006,0xb1e9695c82f81f68,0xd2fab65c65c63e09,0xfb1f663b3b1e081f,0x33b6aec3b81f66a1,0xa83c510b4110055a,0x550b51e1a4da144a,0xabab1a111ab2e353,0xeab4dab113c13c1,0xdab02b604c40f33d,0xf6d0f6e2f1e6ab3,0x26b65b2699e2f66d,0x4f22b68c44f07f2b,0x64b26e2f55f22b65,0x4424b]) (by decide +kernel)
def n44_d6_4 := decStates xRoots6 wBank 9 48 [0x2101a68081080cfc,0x56430100ccf00020,0x820068a81804033,0x32eda2032ec001,0xac06578d0064f8f,0x6019b6001580ce7,0xcdb3301c066d82c,0x590c0e0336c68070,0x6076980cfa0600cb,0xa6535804d42b,0x473d994bb0019497,0x1c08193ac00040c9,0xca160005064c70,0x2000d064d3048082,0x14326b0003a1935,0x1935c00210c9ac00,0x2e0001064cf000a0,0x4808328380004193,0x275800041931c000,0x400690c9ae070106,0x4064d500020326b,0x281931c7e1927c00,0x49a60003864d3000,0x3080101c67800361,0x80e33c9004071d,0x718e0002038e70e,0x4f060101c7580008,0x410071]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_4 : LevelN true n44_T 6 n44_d6_4 := n44_g6 (decHints n44_P 244 [0x40f091f2b691f2b6,0xb641f34f2b1b060b,0x36b17f8c55b369f1,0x27f67008c430df5,0x54b3ab79f40f2b76,0x4b4ab65f2e3eb355,0x3365f1b2e3eb5355,0xea1e3a333a89faec,0xec3cc689fa9b3e31,0x6ab62d3e3cc633,0x3aa333a62e3c1f33,0xc446ab33ab63e3a6,0x333a344433464e37,0xec337c3ea01f2e34,0xc3a01fc1faaec37f,0x33fc633fc6a3ec3e,0x3bd6960ec3e3a3ec,0xf66ab666004e3ec3,0xa4464ab43e689f01,0x3d3666466aa64004,0x50df85fd1ff2f75f,0x5f03f85f250df332,0x85f250df334c3337,0xc03fa1f30f50f1e3,4]) (by decide +kernel)
def n44_d6_5 := decStates xRoots6 wBank 9 48 [0x220717a000f838d7,0x81c67920040e3ac,0x639c0002071ae1c0,0x60001038c7000081,0x1201c79830040e3a,0xe35c0048071a617,0x389f2d8389f0e05c,0x1071ae260712e3f0,0x1c798e01c4b8002,0x2f8000c071a61706,0x2a5788c1c5f25c1c,0x21d60721010eb013,0x3039c808758405a0,0x506042bc0e12021d,0xc408739cc0857,0x38043ac0070021ce,0x3810e74f010af039,0x40439c18042bc004,0x10af42010af000e,0x260219e9f0215e34,0x10e3000980863870,0x182c0c043ac00470,0x7021d60003010f,0x10eb3501c087586,0x558000e0438c0007,0x160f8b906010]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_5 : LevelN true n44_T 6 n44_d6_5 := n44_g6 (decHints n44_P 200 [0xc64f55a99f64f85f,0x1f23f13f3e1f40f1,0xc334c4c250df85fe,0x4a9f52f23fb1f1e4,0x1f3e2b1e0663bec4,0x7b827b445e2b75fe,0x11f4b9b93b3b247f,0x2e62b11f62f93a9f,0xf5ab09f1e603f23f,0xf4c40f19f4429fd3,0xf1fa33f9baa7cab9,0xc9ffa0dfa3a3d9ba,0xe391e3f1f5b3da9b,0x1e392e39b9b33991,0xab39b339b9b3399,0x9ba9bf6f6051f4ab,0xfa9ba9b7ca69f9ba,0xa17f9ba9ba9a7c31,0x89faa9baaa9b7caa,0xf3d3d40f0e3d31fa,0xcf57ff9fe9f43fd9,0xf2f67f74ff8f02fc,0x3b13b10e3b13ca1f,0x3b3b11f0f3b11e]) (by decide +kernel)
def n44_d6_6 := decStates xRoots6 wBank 9 48 [0x330021497030f8b9,0x540e42079e606429,0x283cf6040141e7,0x1e7a8200a0f3d01,0x35c0e5c079e60011,0x383cf30e0981e,0x641492800460f3d8,0x3800720a39c00081,0x405051dc0029028e,0x1ea001701414930b,0x14014147b0200a0a,0xa0a3d01005051ec,0x51ea0096028f5040,0x4738b81457800440,0x1ce5d0515e001702,0x79818145d800ba0a,0x6607051560003028,0x1c14718000e0a3,0x44f2ec0023051ec0,0x4b4770006c9e7981,0x6b3e108bb973589f,0x4c5e422dc0e02211,0x706108b31781c847,0x40410169d6d79793,0x599645a5d8885a5e,0x118b4be030b4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_6 : LevelN true n44_T 6 n44_d6_6 := n44_g6 (decHints n44_P 136 [0xe3b13b3b1e13b13c,0xb60013b3b2e30010,0xe0b81f92e3b113b3,0xf4c9063355f22365,0xb72f77f672f64c12,0x355f22364e0b80b0,0xf6e2f36312f377f3,0x666969b9b092f692,0xcc6e699b9b81f9cc,0xaa7c95f449339cc6,0xb6e627f9a22f9ba9,0xecf767f84f66dcf3,0x3b6600660af0abb1,0x4bb8bdbdb6]) (by decide +kernel)
def n44_d6_7 := decStates xRoots6 wBank 9 48 [0x373a178af98178b7,0x11d61c2f16e742f1,0x40a074247a81c047,0xa123d81005091e,0x916e0701048eb0a,0x6578003c1235c56,0x39ccbb011ccaf012,0x6132bc0037099ce0,0x4ce70007826678a,0x598003c1331c002b,0x44e7110c4bd03280,0x3ac46312f800021,0x61e0c040db220082,0x32c681026cb01026,0x756c284bb0f02420,0x200a1a3d0281d0d1,0x50d1ec1702868f60,0x1230480834758500,0x78344f80012020d,0xf068d715868b7,0x8e073860046b3ac,0x61b1262a1b12e000,0x4186f2ec30d92ec0,0x7b0308a5d8318e5d,0x339896e0002a88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_7 : LevelN true n44_T 6 n44_d6_7 := n44_g6 (decHints n44_P 211 [0xb33221e0b33aa5f3,0xb339b01b03a93462,0xa9b7ca3379b33779,0x677dbdb3b6770077,0xdb3e67db40f3b3b6,0xaf777676663b3bdb,0x81f6f1fecf2b1e60,0x371b00779baaa3b6,0x2b662b33221e0b33,0xdb9334342b6332b6,0x7737303733dbc1f9,0x8c99443b90071e3b,0x4777967969b905f9,0xa2bbcfdb4b6f72b7,0xb86f2b59f1e02bdb,0x6677474746474742,0xc0df66767adbadb7,0xec0df3d43ffcf3df,0xd0bccfdc0df3df9f,0x8c82e]) (by decide +kernel)
def n44_d6_8 := decStates xRoots6 wBank 9 48 [0x8028e4fc064c8bb,0x64be000200a394d0,0x14d000051c9ec051,0x801c9ea00040847,0x368f500022667a80,0x342ec00da2dc0008,0x74f1000543a7a832,0x70000e1d3c400060,0x600028dcf6028dcb,0x6e73800123739,0x52917c009a96e0b,0x1b65b8000a523d8,0x3351f0bb06330bb0,0x1760c139760c9b17,0x5c378186c2ec181f,0x14fc6ecdcbe08855,0x205c054d0102e0,0x405498282e029dc0,0xea2e029f4000a0b,0x2978003a8b80a99,0xa7e001bc053d1bc,0x1be0802a68df040,0x2a683f04014fc0,0x40017814f6000fc1,0x2a053d82a052f,0x602974000f014d6,0xc053c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_8 : LevelN true n44_T 6 n44_d6_8 := n44_g6 (decHints n44_P 131 [0x20b212f0b20b240f,0x13d40f3d02330b0b,0xe6aaa61604f4e61e,0xd0b0ba2f0b40b6a4,0x8c6b4c37fecaa2fe,0x7f53f02820b26b6b,0x60b22b65117b99f8,0x24b64b2677f0b22b,0xb0b0b3ebeb3eb344,0xb35f0bc3f2e0b3e,0x55f4b154f0b35f0e,0x1466146337c1e381,0x2e6fb0df67c44166,0x61645f4]) (by decide +kernel)
def n44_d6_9 := decStates xRoots6 wBank 9 48 [0x3814f203814ba,0xea053c8ea052e8,0x5b3807e0315cba0,0x320bb254e0b50038,0x222f400689c9ea0c,0x8f500034447a854,0x22ec0c222e452001,0x2785d81e765d8327,0x41d8f512128b506,0x193e2ec193d2ec00,0x3084f200054427b0,0x7a8000e213c8000,0x176079f97600041a,0x492ec7b402d48859,0x30505d819a45c831,0x53b890b51e890b50,0x1725b1217a151217,0x5781cb8023ac0c24,0x5e0023808e74f008,0x7800740239c18022,0xaf1a008af42008a,0x39c38260119e9f01,0x2f808e70008004,0x1c20239c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_9 : LevelN true n44_T 6 n44_d6_9 := n44_g6 (decHints n44_P 164 [0x67c7c44ab67c7c46,0x67c7c96ab7c6ab3e,0xb3e67c7c69ab7cab,0xb334b4beb376466a,0xbd9f991bb1118c3e,0x64f51c0b1ebbbeb6,0xa11ab64f50b0bbb5,0x2211b5f66abab1ab,0x4441ab670f6eb18c,0x6aa6444644464666,0x46bbbeb0b6466646,0xf1af97f99166618c,0x57f0e3b6663c3ce9,0x161621221931e266,0x4c4cecf40f1666]) (by decide +kernel)
def n44_d6_10 := decStates xRoots6 wBank 9 48 [0x47011c60013008c7,0x8f3058180475800,0x58600e023ac00060,0x7011d66a03808e,0x8e32481c047580,0x23ac18022ec0007,0x18bb06008ab06830,0x5a117ae2a097a0c4,0x4107a8000c083cc2,0x41ea150417a0017,0x1078818105c8002a,0x640007041e200030,0x300045c67a819025,0x418642ec0047321e,0x60f4b31781cb879,0x2a161a60c72176,0x30f13e741fc783d8,0x4b62627c4c1527c8,0x3b878664b844684f,0x502a5b800b04bd0c,0x24b800cc4b9d0773,0x12e0008854d71305,0x2b29c1a2b29c7015,0x7812638a4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_10 : LevelN true n44_T 6 n44_d6_10 := n44_g6 (decHints n44_P 242 [0xc9990e4c9334c999,0xf97ca4c90e4c9334,0xcaaad2fa60fa9b07,0xfa01faa9b44f9a97,0x4f3d3d53fa7f3d60,0xb3d40fb1f13f84f9,0xb154f17c51bb15bb,0xc6616661616155f6,0xb66612e61fb0df67,0x993b1e6fc2e6a9b9,0x74f94f03d2afa7f3,0x11713b144173b666,0x1e76713b11f0f3b1,0xfc2f1e2b3b3b0011,0x3b2b15f2b62e2b96,0xb65c7b2427b12331,0x37699397733a2e37,0x633671e33b3b3db3,0xb313e39930033733,0x3e3b50dfa50df734,0xfa0df3a50dfb50df,0xe3b7f350dfd1f2e3,0x3c9f333350df80f3,0x9ba3a1e3aa3d1f1e,0x330033]) (by decide +kernel)
def n44_d6_11 := decStates xRoots6 wBank 9 43 [0x3b0028cb3001f8b3,0x317614031761e669,0x2062ec3c062ed040,0x1800c59a1c0c5990,0x5803166000a018f3,0x781cf3a28f7441ec,0x2072edca072ec002,0xd00e4d9980e4d85,0x15039e6000a01ce3,0x6c2e0c2ecf63d800,0xc2ec220c2ec183,0xea598001859a6,0x2c5a8012c5e9387b,0x2d1cbe00518b6002,0x4151197d481197c1,0x467b0001a233d,0x4911974061197429,0x5974004c96c991fa,0x6d32ea943b2e80c3,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l6_11 : LevelN true n44_T 6 n44_d6_11 := n44_g6 (decHints n44_P 222 [0x1f049f613e6311e3,0xdbdb3b60066165,0xbdbdb04f45f3b666,0x60e3b776600773b3,0xe0f1b93b666ab1e,0xf95f62d6663da5f6,0xc681f662b6633f22,0xf9669691e69b9665,0x663d40fab67c7ce0,0x13f663d66f02f3b6,0xc9669ab63b5e6f2f,0xfa4f4af3af693e67,0xf5b6beb9d3b666c7,0x114feb6b6beb9d14,0xb15115880ebb0b51,0x9f0bbb0bb4f419f0,0x5ab1cebbb1a1a411,0xab5afebbb3e51e35,0xc1ab355533553355,0xb1aba1ab113c1113,0xbab113c1113c10ea,0xab67c7cabab1a]) (by decide +kernel)
def n44_d6 : List (List Nat) := (((n44_d6_0 ++ (n44_d6_1 ++ n44_d6_2)) ++ (n44_d6_3 ++ (n44_d6_4 ++ n44_d6_5))) ++ ((n44_d6_6 ++ (n44_d6_7 ++ n44_d6_8)) ++ (n44_d6_9 ++ (n44_d6_10 ++ n44_d6_11))))
theorem n44_l6 : LevelN true n44_T 6 n44_d6 := (LevelN_append (LevelN_append (LevelN_append n44_l6_0 (LevelN_append n44_l6_1 n44_l6_2)) (LevelN_append n44_l6_3 (LevelN_append n44_l6_4 n44_l6_5))) (LevelN_append (LevelN_append n44_l6_6 (LevelN_append n44_l6_7 n44_l6_8)) (LevelN_append n44_l6_9 (LevelN_append n44_l6_10 n44_l6_11))))
def n44_x6 := toC16 n44_d6
set_option maxHeartbeats 0 in
theorem n44_len6 : 571 = n44_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n44_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 571) (nx := n44_x6) hs n44_cfg n44_l6 n44_len6 rfl
def n44_d7_0 := decStates xRoots6 wBank 9 48 [0x2a2816e0300940f7,0x5c00502dc70502dc,0x273838c25b804c25,0x1ce0a3096e000218,0x7d2fd343f8000461,0x56965f834fa5f838,0x7071e8bf0cb38bf0,0x402253dc4001129e,0x129e60000894d706,0x4a7b8384a5f81802,0x7c000a129ee00078,0x25f8c44a5f8b44a5,0x94f7218949f0a89,0x5d8a400253dc000d,0x7e9a3fd307f03094,0x6cf1fc007125d363,0x2dc2a672dc40672d,0x27b879a05f800ce,0x1c0803009de0e018,0x701804f70200c027,0x4027380806013bc1,0x37c5e03009ee0201,0xb01804df0000c02,0x10006013dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_0 : LevelN true n44_T 7 n44_d7_0 := n44_g7 (decHints n44_P 916 [0xf393101f3b075f3b,0x9191a62df91117b0,0xdf92e39939117791,0x4b311e3734b33172,0xdf630bb6b6b34b55,0x74e3ac3330033572,0x442255243b2311e3,0xaf3b20dc8c228822,0x2333b3b929200226,0x94e203b233669b92,0x922333b3b261df92,0x1df330e6b4e3669b,0x3d7f9b333c71df47,0x339b9b33991e392e,0x9234e28a1df3239b,0x6b990e6b1e933922,0xe9642dfb32df996b,0x334c9994c9542df1,0x7b557b4c90e4c999,0x22063f66bb5b5b6,0x3b630f50f2b60330,0xab91f3b51c3b5c7b,0xb11492df42b6d0f5,0xd02d4ab5bbb11bb5,0x1df5b31fec9bbba8,0xfbb3b8d3b5c21f76,0x1dfa1f47f8cec72,0x3b83c8288c3c3c13,0xb26b13c8228c17af,0x14858af58486b26,0x5588822818333c3e,0x8556b1e01016b6b8,0xe1008883c3c800eb,0x7001411601df1a41,0x1101a3ca3c73ba,0xdb00103c13b11101,0x5b21f9af5b25bbb0,0xb83e3f47f0025fbb,0x1df3bb831091df3b,0x1df2bb826bbb6d5a,0x2b64d0bb5b2b674b,0x692df4d7bc1df62b,0x6b15bbb5bbb5b311,0x5b6a3c111e0141a4,0x5b3c3c100115b15b,0x850df792df1e015b,0xdf0e3fa50df822bb,0xf50b6b26bbb9d892,0xdf1a4e3f6bbb350d,0x6617667001411992,0xc13b11101a3ca3c1,0x5bbb7b557b3e0103,0x1b12211b361bbb5b,0xb7b557baa1e61b33,0x21b1b221bbb5b5b2,0xb12b1e69332b1b6b,0xb1bbb5b5b2b7b557,0x2b1b221b1b2b2222,0x2ff3f2b2d6691b1b,0x1e41e03b2b9662b9,0x6e41e01e456e41e0,0xa866c6fa8a8a1e05,0xb557ba6f66a2f5e0,0xfb6ec1bbb5b5bbb7,0x6681b1b812211ba6,0x1116ae6fa6a66aaa,0x771e133a62df1d19,0x172df9191111e911,0x111e91e71e14bac1,0x10bb6b6bbb4b554b,0xc133910016672df6,0x31e719b11b2f111a,0x239b8a772df11993,0xb5c173f9298c124f,0xb30c1d03b0d1f1d3,0xf43fae01df88c3b3,0x9b11f60f88c59b67,0x8860fad2f88c3b3b,0x89baaf9fa9b88898,0xa1e800aa898555eb,0xfd01f733f3b90218,0x7f29f0a821df93b9,0xa79f93b9d3f41f98,0xfa9988808080841f,0x90aa89885589aa5a,0xf27cf0df90918a08,0xc4f3112210600201,0x9291d03df0df9930,0x1d13b5c]) (by decide +kernel)
def n44_d7_1 := decStates xRoots6 wBank 9 48 [0x3009ee2a01804e7,0x4d70680c027b880,0x382c060135c00030,0x403009f62001804e,0x4fb0300c027981,0x5b81c06013cc0e03,0x4e1602004e707004,0x10026b84c08013,0x13bc5804009e61,0x1ee2a02004e70581,0xe010026b8000801,0x80139c0004009ae,0x9ce0902004e7100,0x3058100273834080,0x47c012f40c04009e,0x1f004b5150f8027a,0x6e0a0097e850096e,0x380014013dc14012,0x6e60096e0005004d,0x58027a8402c0135,0x13cc0416009ce24,0x4d70b004b716058,0x28182c013cc38160,0x6a40096e880b004f,0x2dc5a012ddce012d,0x279a94025b9e002,0x6528]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_1 : LevelN true n44_T 7 n44_d7_1 := n44_g7 (decHints n44_P 1579 [0x99b993b90e3b9191,0xf98c995599010109,0x9931099093b93bb1,0x92101d3b1dac75c3,0x3273f211d3bac75c,0x33b00003f0885523,0x3c883c4554003b3,0xf221d13e0aaf023f,0xf41f14fe2f551101,0x1d37f1e0e0f65f60,0xd91d0e1f31d82f1d,0xb9554e0baf095591,0x3b993b3b91913e09,0x1d3bac3b5c3c3c3b,0x3b3b02e3b8c553b,0x3b3b170e3b0613b1,0x3b3b003b13b103f1,0x3c113c4abab4003f,0x7789f3bc5f3bd1f7,0xd2f79fabab0e1f00,0xc900e1f0064f3b3b,0xc9095ccafd5f63d5,0x923fdf0dfcf0df95,0xf95cc1fd1f9b0f5c,0x92e09baa94994023,0xa9f009b999baf0,0x54222993b3b22009,0xc5f3b3b03b888c45,0xfd3f220110003b3b,0x1e19b13b1d3b3b11,0xb9b88811919b1133,0x779bdb9b1110e9bd,0xcaaadbadba9b9bdb,0x76ea9b88aa00a9a7,0xdbadb88c8db3b73b,0x9448555eb408809b,0x88891e8a2e806608,0xa111a4e1aa86f9ba,0xaa013c4411ab17c4,0x13ca11a110aa0110,0x3ae5f88c33b4ea1e,0x4e19b1d388c0059b,0x9b9b111919b9b19b,0xb9bdb9b189b81811,0x5f6bbb313b30e9bd,0x28c03e7f0459b3af,0x388c3c1eb8be0df2,0xaec3b73b79b1d60f,0x5ab57c4a3dbdbadb,0xa6daf6ec0aec44a,0xaa88ec1ea0660880,0x131681df313aa88a,0x5eaf5346b8131e13,0x1322333036013143,0x133db3db1e381e31,0x113c13c339b5e13c,0x83c113cfe0df8188,0x7711f1d1edb3c118,0xca7c33dbdbadbaec,0xc3ea008800aec0ae,0xaa86f1ea9b1ea88e,0x113c13c339b3e13c,0xdb3c11883c118188,0x1f88c3b3b11f1d1e,0x898555eb9b1d33af,0x3e8008800088c0aa,0xf3c119b8aa8a8889,0xc4f5f111a4e1781d,0xb713c1411801df13,0x103c7f0df01173b3,0xf1edb3c1e13c13c1,0xb3e1bb13bbbd2ff1,0x1481df3b11581df3,0xb3b11dc3b1913b11,0x3b13b3b13b3b3e13,0x92e3b9157f3b1191,0x9b181199b93b9191,0x91193b93b3b99191,0x96f3b2e13b13b13e,0x57f3b913b1d9f3b1,0xdc3bdc18cdcdc1fb,0x198c8c998c113b8c,0x5c9919191913b15c,0x9ccf93be9f3b993b,0xb2e13b19b1f974f9,0xdf3b113b11781df3,0x1818dc13b4554681,0x103b20188103b3b0,0x3cc0a1df01032e3b,0x10ac01222110013b,0x42293b3b9ccb9f09,0x20cccc08c888c455,0xcac84f0ac1111d02,0xf0103ac1d0eac0ec,0x5f903103b3cc1a1d,0x2282f3c7f12ff0f1,0x2ac3b377fb6f0103,0x32203603c3834554,0xf2632205f202f222,0x42542277272223f2,0x907272dc8c228822,0x607662b67669b902,0x6f8c668866455406,0x9667600664af660d,0x222333b3b23b769b,0x92123b23b2812129,0x8191e1991669b192,0x1911999db9881188,0x42b2b13b713b19db,0x77017f13b2e1411,0xe711711703b3b011,0x8224254223311211,0x290120270dc1228,0x6645542276676611,0x76066066fec66a8,0xe13b166dbdb76066,0x3b2e141146613b72,0x3b3b0110770dcf1,0x8212223311216611,0x1829212a23b2dc12,0x1455422911122661,0x3b2001100770188,0x5422331155257711,0x20270dc122882242,0x1df6727560250144,0x882242542233763b,0x2000220270dc8c22,0xb667dbdb77023b01,0x425422333b3b23b3,0x901002023b08c282,0x54661e797669b902,0x7779dc8c98889945,0x3b79966799b90290,0x3b4774661e78c1df,0x773b69f3c3b1113b,0x773b7dbdb03b3b07,0x3b3b66]) (by decide +kernel)
def n44_d7_2 := decStates xRoots6 wBank 9 48 [0x13009ae0209804e7,0x4f30304c0279800,0x12ddd0012dc12130,0x26b8c4025ba800,0x35c5410009ae0208,0xd08004d71004002,0x40026d818200134c,0x134c3010009a6090,0x4d70d00497048400,0x3d46c0125c001a00,0xe804d50007402,0x3e013dca4012dc,0x7009ae0d0f804f71,0x4f70307c02798003,0x3ddd2012dc414e00,0x2804d7069b002,0x580a012d80a012f8,0x2804d600014027,0x44012d444012f40,0x10804d600084027b,0x48012f4ba012dc00,0x60080279890025a8,0x40139c1602009de2,0x1ee2001004f71500,0x6808027b8240401,0x40135c0002009ee,0xe0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_2 : LevelN true n44_T 7 n44_d7_2 := n44_g7 (decHints n44_P 1712 [0x8080adbadb779db,0xea0a90a92ea9988a,0x6455400770661761,0xdb66622600033c68,0xf2d71661e03066db,0x7740677007718c1d,0x117771d13c113c4,0xc0006771d7dbdb3e,0x94e099035c1d7795,0x4554662e7072e09b,0x3b0011073b3b888c,0x3b3b6671ddbdb03b,0x3b792e78c1df7797,0x7773b03b888c4554,0xdb03b20017100700,0x770703b3b7775cdb,0x223b888c4554227,0x71ddbdb03b3b0011,0x9dbadb973b78db66,0x8988545488a88080,0xa891e800a61af690,0x777dd1df97aab7f9,0x4549990907977979,0x9b98ccf98c89895,0x73b1e79607007f96,0x3b03b3b73b9792e,0x83b88cdbdb54543b,0x77607044f3b6075c,0x454606066677662b,0xf660768668cdbdb5,0x4ed1df0706766053,0x77e01e70001e7477,0x77474746474741e0,0x7744f67adbadb766,0xe0f7f67667700076,0x776dbdb766774645,0x66653f1e67766,0x1e70001e7477407,0x74747464747400fe,0x753f67adbadb7667,0x9b7a74774055f067,0xf5c644f679775c77,0x49494a4a402fe004,0xba86f9bab7f9ab46,0x1e747746e0a669,0x62b6462b41e70007,0x74742b62b60202b,0xadbadb1e074741e,0x6455400064e054f0,0x24002b336022b62b,0x2270f2db95f27427,0x2b5f00220003db2a,0x877445544000f2f2,0x1e0ed1df0700db78,0xa0df5574dd1df2e7,0x2bdb82becfdb4f,0x19f2bc9f2e0fb0df,0x1e054541e054542b,0x6b00055f008db8db,0xdf612b0b880b6b88,0x4e83b331a2b161f1,0x2beb2822822e8fc2,0x9f3e0f38a22a62b6,0x2b81188118c7f223,0xe86b82133112b616,0x2121131382b662b1,0x32b3e213382b662b,0x1e18181e2db2e263,0x770dc19881245549,0xf117792e10990110,0x411511512af111fc,0x56034f155181e54b,0x134541527f225440,0xbab1441e177194f5,0x441e749f1ab3e1a,0xab7714ab4110abab,0x545191111e5154ab,0x2041140770188145,0x5104052455571505,0x5601585224b41115,0x52b515144f6f5350,0x271e242124535156,0x1410b0b10e4b502f,0x33144ab416312df6,0x482215544254b23b,0x5341e24212156142,0x7f74188144b44b55,0x54b223b13b1ab41a,0x45455541e545541e,0xab445548eb8eb4a8,0x5a4f54544ab44ab4,0x4eb0b0beb0e4b554,0x3b2fab4ab6faf63b,0xeb5eb154441e53b3,0x452b65eb282222f2,0xf2213f514f35ab42,0xdf62b1e1513b5f0,0xb523b33140f2b6dc,0x2f5352b565eb5154,0x133a5f2b662b212c,0xe295f2e26332b3e2,0xb558bbb1ebbb05f2,0x5aba11222dfab118,0xebeb1150b1911c15,0x2af15ab1aab11e51,0xb1eb11e534f51591,0xf1aba149fab11e5e,0xaeb2e50b34f591fc,0xabade59eb88aebeb,0xb4b444b6e5ab559a,0x4b22df414bb0b0bb,0x84884524e493311e,0xe2f36e48282251f2,0x41881411415f2294,0x4844b44133114616,0x6421214341441448,0x22464343e2833146,0x45451e14141e2724,0x5505507701881552,0xbbb13bbb1e157110,0x40df2b16832df612,0x2211221229331219,0x12e2121216612211,0x3b1dcf3b13b13b2e,0xc1dc1222913b117f,0xb919191913b15c18,0xc8c998c113b8cdc3,0x3b66f3b993b5c998,0x4a111a2e11e9d6f9,0x110aa013c1a11141,0x3b3ea13c11a10aa0,0x80fb4f94ca742df9,0x81819119192e1919,0x1e9db9db89189981,0x3bbb3c1999eca3c1,0xeb89242dfa0bfbb1,0x88c76f22903c06f0,0x3b73b7980f41fb4f,0xc1ea5454a0edbadb,0xeca80660880660ae,0xaa88aa8]) (by decide +kernel)
def n44_d7_3 := decStates xRoots6 wBank 9 48 [0x2009ce0001004d7,0x4e7048080273880,0x182c040139c1a020,0x14f009ee0601004f,0x1a4027bba8025b88,0x13dc1a86009ee09,0x7a0004004d700020,0x13d410012d410012,0x60004004d5000200,0xb002798a858013c,0x134c1a2c009e620,0x4b728804b7000b0,0x20096e3a0096e890,0x43c012fc28012fcb,0x5844026f904025f,0x6e870096e400096e,0x12dc660125cc0012,0x25bbac025ba280,0x9ae1c15004d715,0x37058a8027380054,0x96f510096f50009,0x13dc28012dea40,0x16e000a004d70005,0x12dea8012dea601,0x80025bd54]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_3 : LevelN true n44_T 7 n44_d7_3 := n44_g7 (decHints n44_P 1524 [0xa5f11154546b85e1,0x80af223c88066033,0xe14c4c1edb13c833,0xf1113c11242df192,0xf80f1edb883c0f0d,0xec2ea0edbadb77d3,0xb7f1ea9a881ea00a,0x1113c114c19111aa,0xf93bd3f80f1edb88,0x1e855980f8b4fa09,0x198aa8a1e800aa89,0xc1114140bf111a2e,0x8f0df01173b3b713,0xf09f1edb13c1103c,0x92e1913b13c81179,0x3b3b0188154543b1,0xa1e3b03b2081180,0xbb23c8119b8caec8,0x52dfbb6b6bbb0e6b,0x13c13b80110eb8a4,0x4546b83e10801822,0xf333c06601e21e15,0x21333c2b662b2899,0xbb0b110bdb212822,0xb16852df612b0e6b,0x2286b23b33128fc2,0x1216612211182211,0xb86b3b181182e282,0xb1fca15e0df3b186,0xa8eb8eb86b223b13,0xfcfca1e8eb8eb8a8,0x81dcfc89b8c9b8ca,0x8fc8afca8fcafca1,0xbbb0bebeb0b8fcfc,0x3b6952df63b2b0e6,0xb108f13b339bfc2b,0x3b22f2eb2251f283,0x62b62b828114e0df,0x229b365f33b3b22a,0xdf62b3b13b2e112f,0xc23b3313af2b66e0,0x2b662b3c197f16bf,0xc2b662b3e294f331,0xe26332b21245f333,0x13b13b1711e270f2,0x1141417262df3b11,0x7070111d9f3b2e17,0x713b3b03b3b0112e,0x414173b13b13b111,0x11777070773e1711,0x13b17103b3b03b3b,0xe1711414172b2b3b,0x3b3b011777070773,0x2e10103e14411440,0x43e01414000262df,0x13e040f142b14141,0xdf9e0112b2b3af2e,0xadbadc77f2b2b9e0,0xaaa5454663b13b1,0xadafa6a1d8caaa0a,0x1011aa0aa008806,0x11818154542b2b1,0x70770990111e7207,0x88c83b5454772270,0x14af96679722dbdb,0x13b1adb03b3b0100,0xa0aaa5454aa663b,0x80081afa66a9a9a,0x301bd872dfaa0aa,0xaa72df3222010193,0x2121e7f212339b0c,0x6f212bb98dab72df,0x3b3b483f59421210,0xf8228c5424229929,0x120663b02067f87,0xc72df61bbbb03b20,0xdc21542422332116,0x2821663b0202822,0x72776d72df6703b2,0xdbdb8228c5424229,0xb200122002667020,0x3e07007887455403,0x242241e054547337,0x833db3e21e054542,0x22912511551e27e0,0x2456702082215424,0x912111bbbb052041,0x63b0208221542422,0x91911103b2021286,0xdc91818154549111,0x9029011777070118,0x54543e73b73b7779,0xdb8e9f3beca3b83b,0xe1066077976060db,0x491313133262df74,0x57f3b111813b1545,0x201177606013b118,0x55919193b92e3b02,0xb93b9b974f98c1e9,0xe1818111e9090993,0x8dc9118154541191,0x990117770709111,0x5545451e14141199,0x555770701181815,0x5491e10101155055,0x112e707011818154,0x10301bd1bf990990,0xc895454229333b03,0x229bd95c902d088,0xde72df3993031113,0x39f9b13f9930301b,0xf0df2237f3ac0130,0x4293b303019e0df4,0x6030228333c22545,0x1e131e2322b5f263,0x8181115454331010,0xb03b3b1177707077,0x4555314141e103b3,0xe577070818111545,0x543318181e105502,0x1177707081811154,0x9192e109b9b09b9b,0x7070818111545433,0x3b203b3b1177]) (by decide +kernel)
def n44_d7_4 := decStates xRoots6 wBank 9 48 [0x20009ae1110004f7,0x4b700080026b870,0x60096e8b0096e5f0,0x25b8006a0135ea,0x4e004b72c004b746,0x7e012dc0009009ae,0x3834025ba98025b9,0xd009ae1106804f,0x78025b910025b87,0x3713004b70a804b7,0x96e410096e3f009,0x20125c52012dc700,0x16c024b90c024b85,0x11009ae0008804d7,0x60024b8fc024b82c,0x300004d700004971,0x4400139c640125c1,0x76004b33f004b305,0x76a3009675700966,0x5018027982c0c013,0x4013cc4006009e62,0x1e60903004f31a81,0x681802799fc0c01,0x2206009e60600966,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_4 : LevelN true n44_T 7 n44_d7_4 := n44_g7 (decHints n44_P 1673 [0x3b2e74524083f16f,0xcdbdb545477733b7,0x60773b7606083b8e,0x5454313133311106,0x7360303383313133,0x43310101102201e3,0x7702077818111545,0x314141103b3b0117,0x708181115424555,0x5191155055055577,0x8dc9181815454515,0x250554141577070,0x35554344b4155111,0x3447360503385515,0x1545433181811522,0x9b01177707082811,0x73b777f72df7709b,0x5477b62df3b73b77,0x3b8c83b83bdbdb54,0x773b7070705c78dc,0xb3b071070104f3b7,0x76670701e7023b03,0x788c83bdbdb54547,0x3b010107f9667979,0x3131370603b3b03b,0x54540600b62df373,0x3000338333c3db33,0x223330054f300030,0xdb545477333b2e73,0x673b71d783b88cdb,0x3b203b3b7744f3b6,0x811154541e219110,0x290010177707081,0x2111542422219111,0xf03b202166702082,0x5476226776452483,0x66060866ecdbdb54,0x4772227770660676,0x67278228cdbdb542,0xdf03b202753f3b6,0xfb8e7f9bfe0dfa7f,0xa08088854543b121,0xc8808089ba0a08aa,0xe14bac01ac192e18,0x703e78182e154543,0xac020ac01f1dac70,0x454992e2993b3b11,0x3b093b88c899b95,0xe16b6b8220101999,0x43e86b84b6b086b1,0x11e8fc888c878545,0x7087788020fcfc8,0xf188c99b989b9b87,0x1806f90f0dfa8f0d,0x8889854541e8912,0x80898a0a08aaa08,0x14b3013313311198,0xe78182e154541e13,0xb110209393970703,0x243b83f2922993b3,0xdc28c1d80f525424,0x1d3b3b0206682822,0x1011004fe123b2ac,0x1d01f1dac9e70afe,0x1e10001001e14114,0xb414141e014143e0,0xe012b2b2e11e0142,0x11455542d2b2b2d7,0x440552e141114188,0x4545441454454540,0x1e58181418455455,0xb454b3e547547474,0xb4b4524b49101884,0xf455454441e04b04,0x84f83f45543e0808,0x16f02bf455442444,0x444004400983f459,0x51e40045443e0885,0x80880be181818118,0x8181818181818818,0xc18dc11818711811,0x8c9b9b8c7e71818d,0xe101303111313ce1,0x3311333e13311336,0x1e37737377737371,0x3100010018814554,0x4541e054544b0013,0xe283311e02242245,0x33b33026f1e27e03,0xf355355232323100,0x333c333b4f5454a4,0x3232133001e35e08,0x3370007001e74774,0x3400070074740007,0xa33db1e022422474,0x3993b3b2e23e03e2,0x3b8c3b16f5591913,0x100103b02e3b3c3c,0xf3e101107e11d3b0,0x1dcc7e70afe1572d,0x4403e14554cc75f,0x54545454545151e1,0x41e745545e11e454,0x1107e1455454575,0x9ba7e70afe1fb3e1,0x2df3e101107e1a9b,0x3b01e97e70afe167,0x3b13b126f3b1613b,0x43b1113b13b172e1,0x7011196f3b3e141,0x13b3b03b3b0112e7,0x14143b13b13b1117,0x3b3b11777070774e,0x414ab2e14403b3b0,0xbab443e71e1ab1ab,0x7177177000abab0a,0xb74747706f72df2d,0x171977713c13cdbd,0xdf3b2e78e0609717,0xcdbdb74747766f72,0x6673b73b77713b13,0x3b3b03b3b7744f3b,0xe1414663b13b1710,0x403b3b0116670704,0x40101e10001e1411,0xe11e014141414141,0x414e07001e71e05,0x4000400474114010,0xab402bf477407411,0x404ab]) (by decide +kernel)
def n44_d7_5 := decStates xRoots6 wBank 9 48 [0x6009e60003004f3,0x4d30581802798c8,0x18000c0134c38060,0x607009763203004d,0x2436013cc0e012c,0x2a009ea1c0d804d3,0xc025f564025b560,0x61d804be11804b61,0x2747fad0fe3b0096,0x383f801da4bd6c7f,0x3864067d801dc4bd,0x404019de0e0197e0,0xcef0c010067784,0x7b800080339c0004,0x5e0a0195e000780c,0x28067b80014033,0x4032fc000a019ce0,0xcbf03908067d90,0x72019f6720197e2d,0xcdf01048067781c,0x582c240337c86120,0x12019f6070900cf,0x1cc065fa0c065f86,0xe80cfd1880cbf,0x3a033d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_5 : LevelN true n44_T 7 n44_d7_5 := n44_g7 (decHints n44_P 1312 [0x3b13b10001e14114,0xa7f3b1411140110,0x602e15e0df3b1011,0x3b1bf003f26f3e07,0x70771e06000b9f3b,0xec0df3b74717407,0xb17e0df3b3c0dbdb,0xbf0df3e070013b13,0xbcf3b3b5f0df064f,0x13b1026f3b3b0070,0xab4ab402bfabab3b,0x3b3b13c13cf1f09f,0x1f003b73b70bf0df,0x1e74774e1f1e0e,0x474742e070001e70,0x76671e0747457456,0x67671e0adbadb,0x1e10005e15e07,0xdc0df1664e1662e1,0x711666e0df3e1661,0x664f0df000766676,0x71e01e70005e7b6f,0xfc0df7665e76762e,0xb668e0df2edb7667,0x66f0df0006767dbd,0x9baa9b4abab459f6,0x2df5c3b663f63b5c,0x4ab40693d5c90036,0x5c43f29fa9ba9bab,0x933f5c9062d5c2d,0xab40df0df00aaf06,0xc5f2d5c9baa9b4ab,0x9b0f5c9ae0df5c2d,0x4ab4ab4a4a40aaf0,0x5af9a9ba9b1e0949,0x1df7e0af9f9ba,0x61e74774000baf2e,0x44aa00ab444004a0,0x87451e45e091e494,0x7001e744454478,0x3e01e40004445440,0x7e01e41e08a8a1e4,0xba18189111919111,0x8998dc191193b9a3,0x5158e18811e59911,0x1e71e581818181ee,0x8bbb0b8b8b5e5755,0xa411992dfa14bb8b,0xe81e50b19b11c144,0x149b17af15a14a41,0xdfa41e81e5458af5,0x59b1301df1a41601,0x1e5455444550b8af,0x445541e848844554,0x1e54554544a44a4a,0x11bb8b8b18bfbbb1,0x3155aba11d92dfab,0x818dc113e50b39b3,0x5ab1aab1551dceb1,0x15e5eaf5359b11d1,0x1801dfab11eb88dc,0x50beaf59b11d1aba,0x8eb8dceb8a8a00fe,0x5ab55abaaba3e5eb,0xbb5b5bbb7b557b6e,0x310222003b1b661b,0x23c2663b228c2213,0xb5bbb7b557b23b22,0x1b3b663f63b1bbb5,0x2203300222003b1b,0x9663b2901dfa01df,0xbb7b557b3323b1e2,0x82df63b1bbb5b5b,0x3402220051b1bab6,0x53251e2956522243,0x21e545541e54554,0x45452e454544b442,0x3e28331466422422,0x7b557b2e24246434,0x2df63b1bbb5b5bbb,0x222003b1b1b3b618,0x1e296628c2283380,0x7001e7477423b,0x70074744b2e07337,0x1e02242247434000,0x2e26e03e2a33db,0x293b5c3b01df003d,0x61df73f03b00d5f3,0x318f84bfab3bf9bf,0x1e3181df88c2dab3,0xf88ceb8d21df8c05,0x86b98860f88c130d,0xb1e3aa281dfa9b6b,0xc0088c0aa898555e,0xdf88eb2e8e21df8,0xf3b60f8a888c8813,0xdf3b3b933217f81d,0x2929cc62a1df6811,0x9accccc8c8c5533,0xf311df91e26acac0,0x2ff01df511df111d,0x333029cc3a1df3b8,0xa1df628f3b3b1d99,0x8c8c55292933cc64,0xfac5bf990303cccc,0xdfac230df211df6b,0x2facccac011df611,0x5ca1df22b61b1028,0x9060c21df9099b84,0xf9431dfda1df62b0,0x1020131df909b61,0xb0c21df09b8722b6,0x31df72c1df00c762,0xdfdb1df091c1df00,0xdf6931b001e68721,0x262b071f91b692c1,0x60dd2b661b2b0007,0x61b2b00302b2c1df,0x12212b62d0dd02b6,0x11dfe0feb8fc1221,0x880b6b886bf01dfa,0x62f1df6c11df2b0b,0xf1df2213388a2ba,0x38a8aaeb2e8fc2e8,0xe0f8011dfb11df83]) (by decide +kernel)
def n44_d7_6 := decStates xRoots6 wBank 9 48 [0x280cfe0280cbe,0x806568000a033d8,0x1019ec001080cfe1,0x4ef0c00806778004,0x40339c000201,0x8019ea000400cfd,0x70067d970065f800,0x50197e510195e072,0x51c032fcb4032bd1,0x1780cf7048bc0677,0x3a032fdca032fc00,0x5006779a8065fd,0x6430193e150197e0,0x800657800220337,0x14019ce002000cf7,0xcf700034067b800,0x38a400033dc00150,0x600019ae000880cd,0x1c067d818065d82,0x33ecd407019f618,0x56490380cfb0001c,0x1c06798240e033,0x6033ac301b019f60,0x3507f1d80cae0486,0x326d81032579947f,0x9080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_6 : LevelN true n44_T 7 n44_d7_6 := n44_g7 (decHints n44_P 935 [0x21df4eb0b0beb1e5,0x221ab4ab6512df63,0xbabebeb554553441,0xf22b2f2b6453455a,0x7bf4012df221f02d,0x5111df121df14feb,0x421df4eb0b0beb1e,0x5344ab4ab6612df6,0xb441e5112df22b2f,0xab5ababeb8bf50ee,0x14f5211df9bf4534,0xba9cbaba1e5eb988,0xaeb3e5cb5cb9cb9a,0xaabade51eebaebeb,0x512211221467e5ab,0xb311df9e2f8521df,0x494bb0b0bbb4b444,0x2df221433e4c22df,0x8621df488854e4a2,0xf0e2f46bf94432e4,0x4cb42df6b94c942d,0x88cd11df9eb894c9,0x996b6b800e6b041f,0x85594c89aad42dfa,0x1df90890aa89eb2e,0x2b641f8a888c88e1,0x52df221552df229b,0xf9b65f87bf521df6,0x9bbb0bebeb0b511d,0xc6a52df69b2bbb9b,0x2df229b3388fc2bf,0x1dffc921dfebeb75,0xc88fc9b8c8c8bf62,0xfc611df9b83381ef,0x990916761b20165f,0x8a2d90f52df67060,0x8c1eaec1ea55a0c8,0x7061b76aa00aaa2d,0xa55aaacb00a2d02d,0x3020176aa00aa92e,0x39127282df775c01,0x7021b76027382df9,0x21df9224b22672b6,0x2dfac37fa11df9b1,0x44ac0001f2391748,0x36001100071f3c3c,0x4bf721dfabab110c,0xc4514b12d332d3e0,0x33bac19193b5c3c3,0x3b3b91e3b8c553,0x2df699073f2912b6,0x922933024b209678,0x9b99b8c99bf99955,0x90330bd992db11df,0x3f921ac2b637f9ac,0xac09123cc882df07,0x9b54ac292b601f39,0x84b454b73f1dac98,0xbf14b4b454b00098,0x1df458854004400a,0x545bf944541e0892,0x5533554b00330009,0xb43300331e081e39,0xf6d5f73c113c4aba,0x166177a21df663,0x1df821dfabab0c4f,0xc4f0003b3b00e0,0x2df2b9382df6691b,0xdf669282df669038,0x3f61f9b321df9482,0xccb0a9f00811df92,0xb0cb0005c5c1b002,0xa949945e09b9b1ea,0x882df669092e09ba,0x9b9b9421df90999,0xb01df000c11df9b,0x4764623f028f9009,0xa01c0077444ab4aa,0x1e09400ab4ab4004,0xabaebeb889ceb1e5,0x52c9b2c9babaab2c,0x82ceb8a8a01fe50c,0xe5abaaba3e5eb8eb,0xbbb5b5bbb7b557b7,0x201b1b3b663f63b1,0xe3b0cbbf33033002,0xb5b5bbb7b557b331,0xbab6982df6cbf1bb,0xb5553055042241b1,0x85355dbf535abebe,0x2caa31df5ba5bec8,0x2eaecaeca7c1e3aa,0x2d3a931dfa34eaec,0x663d93f7e0660]) (by decide +kernel)
def n44_d7_7 := decStates xRoots6 wBank 9 48 [0x6f01064bf14064bf,0x7c04192bc12020c9,0x24f85c325f9a4325,0x12e0004864d70006,0x192ec0e192ec0019,0x581c5b8101c5786c,0x713838bf080389f0,0x17e6c0717e1f0717,0xe3bc040e2fc500e,0x38bf01038af06808,0x70717e4807176860,0x17e0e1fc2e0e2dc2,0xe2dc380e27c220e,0x301c5d8001c4b800,0x45b801de5bb547f0,0x10ef11d7cbe0057,0x578002c0439c3816,0x10ef3c010af16810,0x780024043dc16120,0x13021ce0009810e,0x4008778c4085780,0x43ac3010021f60d,0xd010bf04840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_7 : LevelN true n44_T 7 n44_d7_7 := n44_g7 (decHints n44_P 1144 [0xf9bbb5bbbc3f2dbb,0x90a0bbebfec0a41d,0xaa1c341dfec08da8,0xbaa1cd4f93f8dacb,0xc4c4caacbae4f5b5,0xa36f2eaecaec2ea1,0x9bbba05b0bbaa46f,0x191c741dfec08daa,0xd33135c063033030,0x3ab43406132d3332,0x4e033336fa33ebf3,0x6333e061e3002e3,0x741df3d4f33ab434,0x3003030300033a33,0x2daa31f4abab43e,0x2d3315c4e0c41df0,0xd41df00a4a438f,0xdfab4348f4ab4340,0x3346f341df1e0f31,0x941df841dfa931df,0xd31df6e0e31dfa33,0xb4b31df333b41df3,0x665c009baa9b4aba,0xdfe4fabab061e02d,0xc41df060060a31,0x644ab47bab7b403d,0xab4004a061b1b6,0x1c00d41df0600aa,0x351df5bfd5b47f88,0x1df30f381df571df,0xd0e0c3339b311ff4,0xdfd47ffd21f0c0cf,0xf3e41df051df47ff,0x23b22311f251df58,0x1df9292e2333b3b0,0x1b62b33669b92226,0x66606003b1b1b3b6,0xe41df451df336222,0xf7b5093b4693b666,0x11423b061df44fb,0xc651dffd444ff1df,0x1507b151c68f93b1,0x3bbb23b1c57002df,0xf87332dfbb5b00cf,0xf011bb247f3b161d,0xf90c3b8d188ae42d,0x4c991dbf42df1c78,0x2dfc51df5b5b114c,0xf751df50f052dfc3,0xc21ffd4c4c994cd3,0xdf851df47f47f0c0,0xfb51dfa51df4c451,0x2dfbb105b1bb4cd3,0xb420c3b8dfd1ec15,0xb63f0e3baaec4aba,0x2b077002b3b2b003,0xf41df751df1e3b2b,0xf3b2b3bd51df3e3b,0x82df3bdd2b3be51d,0x1df223332103317a,0x62f352f39d51df56,0x93229f51df992233,0xb7b557b3339461df,0x663f63b1bbb5b5bb,0x300222003b1b1b3b,0x3b1e29660cfd2203,0x27b00c82df7b5332,0xb1b3b61b361df7b5,0x3b61b1b221b06003,0x51df66051df851df,0x6bbb4b554b33226f,0x3b6e82df63b0bb6b,0xb222003b22033000,0xf223bf40df361df3,0xbe3f85f3b58fa51d,0x373f33b62b62b223,0xf3bf40df23b2229,0x62b3b85f3ba1f3bd,0x73fe51df2b6661df,0xf40df4b222023b33,0xb662b150df85f85f,0x2b3e268f33f40df2,0xdf33b51df78f2b66,0xe26332b3e285f251,0x3b72f3b91f3bc0f7,0xc5f3b3b1b0e3bf8f,0x63b3d3bd5f3b63b6,0x63b3b351dfc51df6,0x661df3b63b561df6,0xbbb7b557b3b3d63b,0x3b663f63b1bbb5b5,0x2203300222003b1b,0xb663b0c961df3b2d,0x34b554b3323b2223,0x8fcc303363bb6b6b,0x4b554b313e300333,0xfcc303363bb6b6b3,0x9b3cccc4e3003338,0xa4fbbb1c0e8b8bb5,0x58b5511c592df14a,0x1df855aa5559b8b5,0xb2e392e3db388fa7,0xd7f9b33671df30e6,0xe31339b9b33993e3,0x333db30e5b2e34c5,0x33dbaddb4d3871df,0xb3b61dfdbdb34ddb,0x1df30e5b33392e3d,0x9b9b339939b33377,0xab632b39b30ab9b3,0x9b3eb1df20fb1df4,0xe34c1df9b5c1df77,0x7caadba9ba9b7ca1,0xbaa7c1dfa9b00a9a,0x33aa336b6b6c1df9,0xdaadbaa9baa7caaa,0x35b5b7db4d7db0e4,0x34d1edb4d30fdd1e,0x1df3133c18db1cf3,0xfd1dfe41dfdb3d37,0xddb10dc1df764ab0,0xb1b77a9a7caaa9b3,0x2c2c8ea0d1dfa9b1,0x1df3daaa9ba9b1ea,0x3a3daa86fadbaab6,0x308d1df724ab632b,0xdb39b3]) (by decide +kernel)
def n44_d7_8 := decStates xRoots6 wBank 9 48 [0x6b0215e000d010f7,0xa043d80a042f8,0x703810af1e810b70,0x15e400215e3a0215,0x43bc86042fcc004,0x10af13010af0e034,0x1021ce330216e8f0,0xe70003408738001,0xa4000439c160002,0x3d03810ab03010bb,0x28fe0d5397a0f539,0x60f3dc3816079ee8,0x1d6000983ce70004,0x681e7b824200f,0x3e0f3dc001d079ea,0x797c000283cf7000,0x65e8000a0f3d80a0,0x17a001083cf61103,0x7b800040f3dc480f,0x6a080797a000403c,0x781c1e5f800100f3,0x4b71983cb71303cb,0x796e900796e5307,0x2a0f3dd520f2dd50,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_8 : LevelN true n44_T 7 n44_d7_8 := n44_g7 (decHints n44_P 1261 [0xf20ad1df4ab632b3,0x9a7caadb39b39d1d,0x9b1ea1e35b5ba9ba,0x12dfeb351ea33aaa,0x322343640b35533a,0xb0beb0b43eb40b0b,0xc3eb1e0b30b3eb30,0xdfeb35eb3eb0b337,0xb43640b35533b12,0x35433212dfeb340b,0xb30b0beb3eb0b322,0x33eb37c30b3eb1e0,0x6189448555eb43eb,0x8188088088066016,0x7c88aa86b1e12e89,0xc7ea88a9becaaeca,0x8fa9b1eaeca5b5be,0x4daaa3331ea3bfa1,0xdb4d7711db4ddb0e,0xe34d0edb5b5bdbad,0x1df92f88f339b9b1,0x9c9c1e34c333db67,0x32cb30df35b5b333,0x330c367f333e61df,0x5b333db4d75e34c3,0x333db3db34ddb35b,0xdf12b4ab901df3db,0xf6b13c2d32b30562,0xf3051dfdb89b34b,0xf99119b9b999b9b3,0xb9bf50df9b9bf50d,0xa71df5b9b5b9b5b9,0x39bd7f9b39b88f9b,0xa9ba9a7c3339b9b3,0xaa3aa5b5baaa9b2e,0x83443555349ba33a,0x2df8303332230360,0x388383e388003396,0x30a33383836b333a,0x72dfa36b06b6b003,0xa36b6b3331ea1e34,0x931dfa2e3aa3a33a,0x6b36b6b34c1e3a33,0x98fa50df272df3e3,0xa50df98f36b6b333,0x51df58f3331cf333,0x3a8335553311e32,0x3886b06b6b033033,0x838a336b6b333883,0x6b3372df3e34c3e3,0xdf9d1e39d9d6b36b,0x71df336b6b333350,0x433251df358f31d1,0x713c1411d92df13c,0x2e16c72df63c1766,0x1113c1103ca72df0,0xf11dbdba13c1e13c,0x2c7cae01dfe5f1f5,0xc9baacbcb9b2ca7c,0xaa9b9ba2c9b2c9b2,0x7ca7ca7caa9caa9c,0x1fa9ba2c9b1ea7ca,0x1faa61fa9ba2c9b6,0x1df081df2cfa2ca6,0xfaaa31df3daa8fa6,0xaf9f43f281df181d,0xc045543c3c8bb8bb,0x3cac03b3b9903cc,0xac3cac93b3b9cccc,0x8bb8bb3c3c1c1cac,0x93b93b3b03b05454,0xb3b00e3b3c3b3b99,0x5bfbbb3b7b557b03,0xb20011b661bbb5b1,0x2e1022015b5b1023,0x1df3b310e3b13b3b,0x1df8b1df3b3b3168,0xcc009b762b932be8,0xb76667671e633677,0x677cc1b1b761b679,0x6600366774e673e,0x630b310b6b316b73,0x323830f1df3222b3,0x850df21236322211,0x554b54b4b5c81df1,0xb354b4b5981df14b,0x2df42223436410b0,0x511e236321124301,0x4364ed0b0b354b4b,0xdf212343112df422,0x1236322b81df2a81,0x18b558bbb8b8bbb2,0x1f12df51c111a14d,0x81df91114d4d13c5,0xb0b34b514bcb1c1c,0x3a22df4224364bb0,0x1236322211311234,0x2b363bb33c313132,0x121293632df32223,0xc98fcb311e236313,0xfbb6b6b3bb6b6b34,0x6b6b30b310b1a81d,0x52df322232b363bb,0xb11e23631212836,0xb363bb6b6b30b3eb,0xf222383752df3222,0x236321b81df2981d,0x321660361b066021,0x2293462df09662df,0x3608c3834554121,0x23631e203ac02223,0x10b0b34b554b11e,0x31e203ac02223036,0x6b6b30b550b12236,0x203ac022230360bb,0x73394b1e21223632,0x3608c38345541323,0x22236303ac023220,0x1190312ac3]) (by decide +kernel)
def n44_d7_9 := decStates xRoots6 wBank 9 48 [0x883cf71303cb7,0x1c000f2dc700f2dc,0x60383cbb000241e7,0xfe0d5516e230797,0x53b116e33b096f60,0x6d21632dc00f02dc,0x5e801565b841565,0x17e0031028f71215,0x57800240a3dc240a,0x4e0009828f709828,0x3868145f800260a3,0x21d0517a000d028f,0x9c145f8003a0a3d,0x1f051ee0013828f7,0x14147b814145f800,0x5051ec050517c000,0x4147b084145f0000,0x3dc0164051ee0010,0x1028f7000a014,0x20147b802ca0a3dc,0x51ea080517a000,0xbf002b0147b8001,0x2fc001b051ee1b05,0x147b850145b84414,0xa8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_9 : LevelN true n44_T 7 n44_d7_9 := n44_g7 (decHints n44_P 950 [0xf91d99f62df91d22,0x1999e81df1e9d62d,0xf933345540abf221,0x3373334b3233172d,0xb6b6b34b554b3123,0x2e2303ac0220360b,0x2200330ec3212363,0x67361e376333cc00,0xbaa9b4abab4373e3,0xd482df0669906609,0xfd81df2ccbcb9c03,0xff81df966966881d,0xb8bbb1c551cccc33,0xdf41c111414d4bb8,0xdf9b1114d4d41692,0x15454229191e1091,0x3b3b11707081811,0xb5bbb7b557b03b3b,0x292003b1b661bbb5,0xb990ccb022002200,0x608c3834554333b3,0x631e203ac0222303,0x34b554bac3ac3e23,0xc0222303608c0b0b,0xc3ac1e23631e203a,0x60bb6b6b34b554ba,0x5524b4b205502203,0x6b30b550b25631e2,0x3ac022230360bb6b,0xccac33c1e2363220,0x77cc777cc661b1b7,0x34b554b777cc7667,0x3cc0220360bb6b6b,0x2cc7631e27720020,0x363bb38c31393272,0x33532df33222332b,0x600363a393339393,0x9b62b2b360032b30,0x22337769661b1b9b,0xb9b62b932bcc66cc,0x6226cc33697cc009,0xb3200661b036cc1e,0xf32b3066003f2f32,0x8b3eb8b5b37d5bf2,0x831322232e22b363,0x3c7f1e23637d37d2,0xeb0b6b37d6bf01df,0xf1df3222b3630b3,0xf3632227d7d32383,0x54452c7f2223011d,0x91df35445e91df34,0x91df7d54b9d1c6df,0x3244b554b57b4b5b,0x4b54b4b502f6d3cf,0x91df6dd91df34b55,0xd0b0b354b4b502f6,0xdf4222341e24364e,0xdf491df36d243012,0x5ff0f3e23632791,0xb0b354b4b5111df3,0x3112df4224364ed0,0x91df26d591df3234,0x11df36322991df28,0x6d7b05f2f0f22232,0x224364bb8b8b37b5,0x26d6d43142223444,0xf315f1e23636d36d,0xb0b34b56d4b311d,0x43a22df4224364bb,0x632226d6d36d6d23,0x4b53215f22236bf3,0xf6b3bb3837da91df,0xb39d7d391df3791d,0xbb6b6b34c336b4c6,0x1df3891dfbb6b6b3,0x6b6b30b3eb0b7d29,0xf322232e22b363bb,0x31c37d21c283652d,0xb511df312f1e236,0xb363bb6b6b30b3eb,0xf222383752df3222,0x191df3991df2691d,0xf2223611df36327d,0x45541b6623033212,0x10a6fac645540660,0x339224b2284f4554,0xdac2390339393229,0x91]) (by decide +kernel)
def n44_d7_10 := decStates xRoots6 wBank 9 48 [0x516e0008828f7,0x1473800120a39c,0x2796e00b316e0b0,0x17c23b397cd617c0,0x162dc0e422ec7768,0x82c779282c5ba90,0x62dc00020b1ce1c0,0x42c5f9dc2c5b8f42,0xa858b72d858bf0a,0x34bb520fe060b176,0x51697e1f1697e101,0x4042d3bc042d2fc9,0x348b4bf010b4af04,0x3e1b16976111697e,0x717c04782bc3c552,0x1786f2f0ff691fda,0x5a3f85d5a5b97877,0x12ded43f8015a5ba,0x4247a81ce45d801e,0x91ec050917c000e,0x247b088245e8000a,0x108]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_10 : LevelN true n44_T 7 n44_d7_10 := n44_g7 (decHints n44_P 1304 [0x4b84f5bf45540abf,0x20360bb6b6b34b55,0x3ac3632e2303ac02,0x2200330ec32ac222,0xc361e3cc6333cc00,0x2323b31dfcc2e36c,0x303303cc8c3553cc,0xac3ac62e34b02203,0x6b6b34b554b32233,0xb4b20550220360bb,0xb252255631e25524,0x360bb6b6b34b554,0x7a1df200203cc022,0xcc322cccc631e2cc,0xe09b88945542cc22,0x54541e09a1df3391,0x9b1e0545454541e0,0xb511e35e08339833,0xaa4fb0b1c0e8b0b0,0xb58b9b1c1c9b554,0xb335350e0b55518b,0xb55a3ab3fbbb30e8,0x51e355533e58b338,0x9c466f92dfab643e,0x3e62c9b6661fa66,0x6682df5c60cb9600,0xdfba1dfaa1df6006,0x6881df662b1e6a61,0x922332912220125c,0x988811455419669b,0x990110770622df1,0xcf142df811223311,0x96b6b910e6b9db94,0x999542df999d32df,0xe4c999334c2e94c,0x2df1668866455411,0x1106901606606643,0x3388334554223366,0x3901e30370532df1,0xf632df193222e310,0x1ac2462df0ac662d,0x762df732df0b2211,0xf991199212429d04,0x62dfc62df999f62d,0x1433223377111e9d,0x60832df166116646,0x11616063b0166606,0xbbb7b557b1612e61,0x220011b661bbb5b5,0x1266110220033002,0x3b660e1b4e6211e2,0xb1e62b1df66fc1df,0x3d666b61df0b1df2,0x9b8b7b554423b666,0x557b42721b1dfdb4,0xbbb2726722b41ca4,0x7eca774c372a1bb5,0xb4c5b5b4c7a7a74c,0xddb4cf32df4c4c9d,0xb4c7db4c733dbad4,0x5b72db4c0b1dfdbd,0xdf8b34c72abbabb,0xb5c42540862df014,0x6644667b7b667b62,0x662b7db65c60e1b6,0x37671e67adad75c6,0x3a38c333fb333abb,0x4c99e32df5b5b883,0x188145541e9331e9,0x54543b33fa1df5e0,0xe21e0545424241e0,0xb557b1e25e083311,0x231b361bbb5b5b37,0x33a3038005b5b032,0xbbb5b5b37b557b83,0xdf06e232e231b361,0x2211331122103462,0x326332b122113311,0x3cb33b2121223222,0x1e22b36313131313,0x662b1e13b36b1df3,0xe22b662b1e11e22b,0x1e262b62b1e21e11,0x5b1df39b313139c3,0x62df7b1df3332273,0x93317172e1962f3d,0xb19133919b179191,0x39978b1df7933719,0x13227331324b2239,0x61bbb5b5b37b557b,0x2202304b4b221b3,0xb554b13e23630310,0x2200360bb6b6b34,0xb2123632e2303ac0,0x361bbb5b5b37b557,0x220200200322301b,0xb64b554b3391e390,0xe606902b633bb6b6,0x1e69b6a646ab4613,0x66582df2d60063d0,0xb2d2e6a8f9b1df00,0x6220b62b0b6b62b6,0x2111262b62b62b33,0xb4b5212ab1df2622,0x33644222b0b0b644,0x124242142462b42b,0x2b0b0b644b4b5122,0x7c2e462b42b33622,0x2cb1df4422bb1df2,0x18b558bbb1ebbb21,0xab51ab5911c111ab,0x444babab1ab1a111,0x2b336422b0b0b64b,0x24442226e4]) (by decide +kernel)
def n44_d7_11 := decStates xRoots6 wBank 9 48 [0xb01048ef12048bd,0x20247b80004123dc,0x91ea080917a000,0x245f850245f8001,0x43848b720848bf0f,0xe122ec0014091ee,0x78ec245f08c245f0,0xff6b1fce63fa0c7,0x4a5ddb87fb68ff6c,0x684cf5005bcb7032,0x2133d80a132f8001,0x1de001084cf60001,0x826738000413,0x2e1339c0008099ea,0x704caf0a84cbf000,0x6410995e150995e1,0x281339c70132b,0x484cf30304cbb,0x7dc07f500fee81fc,0x4af360c4bf0f8c4b,0x1896e111897e0218,0x4103bc48102f400,0x68]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_11 : LevelN true n44_T 7 n44_d7_11 := n44_g7 (decHints n44_P 1112 [0x26222b62b62b62b6,0x612122b62b62b336,0x5cf2b62b691c11e2,0x7c2b6b6b606b6b69,0x22b6b6b60b62b0b1,0x122b62b62b336262,0xb60b62b0b11e2612,0x62b62b336222b6b6,0x21bb1df27c22262b,0x62df02b303062126,0x612fb1df2b62b685,0x2b3326222b62b62b,0xb303063b21b1b226,0x46ab4ab1dfcb1df2,0xd60026266269b6a6,0x3bfdb1df2e060963,0x8b8bbba551002626,0x41a49b11c144a1bb,0xb8bbbab5511a1414,0x1ab59b3311133bb8,0x3a31ab113c111ab5,0x5b67b557babab1ab,0x3301b221b222b5b,0x2e61df0c1df062b0,0x5b5bbb7b557b3b22,0x220e1b2b222b1b2b,0x1c1df03b3003301b,0xb557b3b2e2bf61df,0x1b221b222b5b5b67,0xb3b2e2062b02b336,0x21b2b5b5bbb7b557,0x2b5b5b61b221b1b2,0xe2b332b2b03b2b0,0x222b5b5b67b557b1,0x2062b043341b221b,0x5b5b67b557b72332,0x2b3361b221b222b,0x16646743b222062b,0xf66066232df3c661,0xb063b0760066d72d,0xb3b3b766672e6dbd,0xb633bb6b6b64b554,0x6b6999333e606902,0x62b6330b6a0b6b6a,0x3631e6aaa622686a,0xb0b656ab56a66aa,0x646ab4446226337c,0xeab66634347c7c4,0x44337c0b0b656ab5,0x67c7c44622646ab4,0x4b6ab66abab34346,0x64e43bb0b0b64b44,0x1e43466aa6444622,0x77ca94c94c6b6466,0xa00e6b0dba9bdd97,0xcaaa94caaa996b6b,0xb3c1df9aa0a90a97,0x69b60b6eb0bdbaa9,0x622686fc62b633bb,0xfc36366a9b9bfc1e,0xe602020336fc66fc,0x6767793030669b71,0xc0775cac02b0acdd,0xf1b1b6ea9ba9b600,0xba77aa7c1dfa5c1d,0xdb77cc2bcc5c75c9,0x7cc71b1b779b9bdb,0x3ea00a99a1e7cc1e,0x79339a77aa1b1b,0x1e791e7971b1b9b9,0x9666226690202033,0x746969793030669b,0x66611e6363c61646,0xdbdb3e0666d72df,0xb1e0691e06636360,0x331e033391e3004,0xbb5b5b67b557b303,0x62b01b331b022033,0xb3b3b766633dbdb0,0xb1bbb5b5bbb7b557,0x702920071b1b7633,0xbdb02201b3731b1b,0xb73b97776675c77d,0xbb5b5b67b557b3b3,0x6ab01b551b422433,0x62b476661e37c7c0,0xb2b52b69c1dfdb1b,0xc5b5b112b62b51b7,0xb4d4ddb50fdd90e4,0xac1df4c4c77db4dd,0xb6b64b554b4554db,0x20062b00330222b6,0x33221cfac1df2202,0xe6bb68c616962722,0x69336432df662221,0x6f9666966696662b,0xdbb8fa32df4c14cd,0x451df]) (by decide +kernel)
def n44_d7_12 := decStates xRoots6 wBank 9 48 [0x2081d61801040fb,0x18204f878204f824,0x31d040bb46840bb1,0x1d65a08176910817,0x5dab8205d8242e10,0x7d423fdc47f22040,0xaf2eee43f855425,0x1fee63f8255e5d86,0x6a1d0d17b751fee8,0x3014345f0003a1a3,0x4210d17c0002868f,0xa0347b800421a3d,0x20d1ee020d17e00,0x20347b820345f800,0xd1ea080d17a000,0xbf0005c347b8001,0x2ec00140d1ee140d,0x2f00024347982434,0xfe183597602359,0x7f6c8fe003816e7,0x5bde07f1eddcb7bb,0x6a48b7bca48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_12 : LevelN true n44_T 7 n44_d7_12 := n44_g7 (decHints n44_P 1254 [0xacbcb6eab8fdb761,0xb1dfb8f1ea77a91e,0xba93faab7fadbaa0,0x3383962df38a8bbb,0xd1df9baadc1df8c8,0x2221e69771b1baa0,0x61b96669b92b6966,0x636167090609691b,0x761b1b76331e6166,0x2266269776667666,0x1b669b92b6966226,0x6674af92e696661b,0xb1b769b2e611e6bb,0xb66a776667666761,0x1b66a692e6fb1e6b,0x7aa1afa666a6661b,0x2e67967679b775e6,0xb1b769616e676677,0xcf76661b1b776661,0x63db8f2b663f4e66,0x57b3b1e6753f3b4e,0x622666bb5b5b67b5,0xa666a61b3a1b0330,0xb5b5b67b557ba6a6,0x61b0330660001e6b,0x66766676661b6311,0x77675c1b711ac776,0x66bb5b5b67b557b6,0xb221b70060062260,0x4400969696669b91,0x1e0441b1b5644464,0x1b5644494441e076,0x557b5e01e6aa441b,0x60001e62b5b5b67b,0x676661b611b93366,0xb5b67b557b776667,0xa1ba006622666bb5,0xb557ba6a6a6661b6,0x60006633bb5b5b67,0x61e31b611b2b0066,0xb8b5b62b5b776667,0xb62b336264e28b62,0x32226aaa22b62b62,0x2b6bdba1e2db2b63,0xb336220b62b0b6b6,0x2aaa2b6262b62b62,0xa27cf22262b63322,0x2b0b0b644b4b5db2,0x462b42b3364443e2,0xb633242427c422b6,0xb595fab1e24d1df2,0x336222b0b0b644b4,0x7c442b644462b42b,0x4242b633223d1df2,0xb447b95f2ab2c8f2,0xb3365e422b8b8b67,0x4b7422e434426e42,0x336422b0b0b64b44,0x44421e432226e42b,0x67a067c6b6060672,0xdb8cf0691c82b62b,0xdf069442df2b62b6,0xb6b61b5b6b6db7d1,0x6b6b6dba00622b6,0xbdba067c2b6b6b6,0x64e22b6b6b60b62b,0x67c22b62b62b3362,0x2222b6332226a22b,0xb6b60b62b0b70f3b,0x2b62b62b336222b6,0xa2b63d1df27c2226,0x70f23b22262b6332,0x27303db4d1df0306,0x6b5f03032b31b306,0xf3037cfc8f2b3030,0x232233633006abb5,0x3003221e38cf1b1b,0x36336ab033e054f0,0x37d1df331e023223,0xd31df0300331e033,0x95b5b8854f302323,0xbd1dfa9a91ea94ca,0xb1363336336ab2ea,0x331e03bd1df1b1,0xb222b5b5b67b557b,0x62b1b1b331b1b221,0x3b22b633220cdd1b,0x222b6b6b64b554b,0xdf220220062b0033,0x22b63322171dfcd1,0xb5bbb7b557b23b1e,0x5b012211b661bbb5,0xaafd1df1b381b05b,0xbbb7b557b1e8aa9b,0xac11b661bbb5b5,0x3d61b311b0220170,0x4554777ac7977767,0x6066032df1668866,0x1612e61106901606,0xbbb5b5b67b557b99,0x100600622601b661,0x19696669b91b221b,0x8bb1154541391911,0x3b03b3b1170708bb,0xb11545422919103b,0x3b3b01170708bb8b,0]) (by decide +kernel)
def n44_d7_13 := decStates xRoots6 wBank 9 48 [0x3500288b725de8b5,0x5400081c9fa33bd9,0x7000e4bf00020727,0x74bcbe0fe001c96,0x1d3d400050e9e805,0x74f50a074bd0005c,0x2800121d3d400140,0x4bf1b8fe0b00074f,0x2917e001b96e001b,0x522dc00522fc38,0x73e1777d1fdb63f8,0x410272f448272f40,0x1309cbf000204e7a,0xe272ec0014139ee,0x75f87f0486c4e7d0,0x3e7e8cde45b3c87,0x2fc00080f9ea0004,0x77000343e7b8543e,0x7c0c1f2ec52000f9,0x5e824364d3e9d23,0x1309f0a9309f1213,0x2e0297c156e17e26,0x5c053f8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_13 : LevelN true n44_T 7 n44_d7_13 := n44_g7 (decHints n44_P 1438 [0x38382822b662b1e8,0x83381e22b662b3e8,0x62b62b6332b1e22e,0x554b38382826b3e2,0x16b0660bb6b6b34b,0x119101fb06b6b122,0xbbfbfbbb333e1df1,0x2b662b1e81199771,0x2b662b3e83838282,0x332b1e22e83383e2,0x28226b4e262b62b6,0x6b226b6b226b3838,0xc9b45f0cf6e1df1c,0xb662b330bebeb0b1,0x26b6b9b9b6bbbbb2,0xfae1dffbbe1df6b2,0xb0cffb3bb3bb7e1d,0x226b245f9b191df9,0xfb8e1df96b225b6b,0x24b554b1c999f0cf,0xbbbb06602296b6b3,0xf9996b226b6b996b,0x90cffb3bb3bb9e1d,0xb7b557b99f9291df,0x3b1b661bbb5b5bb,0xc5b225b033002920,0xb06fe0b3b3b993c3,0xeb0b0b20e0b2b662,0x2b1e20b10b0beb33,0xb0b2e262b62b633,0x202fe0b3eb382eb2,0xb0beb33eb2b662b,0x2b62b6332b1e0beb,0xb2eb2e23eb381e26,0x210b30b211316b36,0x13822db2636332b2,0xb5b35b9b22132233,0x1df2eb8b38b90f3f,0x1e232e2636332bab,0x1df331382239f223,0x29b90f3fb6b36ba1,0x636332b22eb0b30b,0x1df3233138227cf2,0xb36ba3239f31e2b1,0x3633a0b30ba63aa6,0x388333a2e36a3633,0x833a32233e31dfa3,0xb30b338386b36b38,0x383e3836332ba380,0x5b337b557b232338,0xb11b661bbb5b5b7d,0x7d224c5bbbbb000f,0xbbbbfb7d01105b5b,0x6ffb94c4c9dd8d33,0xbbb0016bd11df8d7,0xdfb3f1dfc40dfbb6,0x554b4c4c0af4c4c7,0x60bb6b6b7d6b334b,0xb06b6b7d224c6b06,0xc40dffb7dbbbb01f,0xdbbfbfbbb334f1df,0x6f1df3c1df5f1df7,0xaf76f4c94c9e11df,0x286b226b27066060,0x1c9111fb8f1df182,0x2296b6b324b554b,0x982280990bbbb066,0xffb3bb3bb9f1df99,0x557b11391df9650d,0x661b221c5b5b327b,0xb70e1b715b225b1b,0x3ec661e70c3f1c0b,0xaf1df779b79b73ec,0x61b25b5b27b557b7,0x90bb0015b225b1b6,0xab661e938c399909,0x9e22df66ab447caa,0xc7c64640abab0400,0xab4abaa1dfcf1df7,0xb662bbb13cbb221e,0xc91732df19331212,0x212123b122216613,0x662bbb6b6b0b0b21,0x810b89b3310b0b2b,0xb0beb0e0b20b0b6,0x6b6b0b0b210b1212,0xb89b33eb2b662bbb,0xe0beb0b0b6288eb0,0xdf211c27c20b0b21,0x4257b3b949d09762,0x7caaab6629934545,0xab9c944422df66ab,0xbab6464660abab09,0x41b1b7aabab7c7ca,0xb1e47c7c7ab67664,0xb6abab4473e677b7,0xbbb5b5bbb7b227ba,0x5507b227b1b661,0x45543e5ebeb55055,0x66445541e5444222,0x4244554833eb1e24,0x522241e21e464342,0xe51e45541e545544,0x33eb3e2466445541,0x1e46434242445548,0x2df4554452e241e2,0x2eb722df22ebfb19,0xb0b394f8beb0b1c2,0xbbebeb292df9bebb,0xbeb80b0b2b662bfb,0xb0bebd22df22eb8e,0xeeb0b0beb0e0b30,0x9d0ac1cf12df194f,0xf98f41c4b157b6d4,0x22df9d468f91022d,0xab68f90b9b54b6d1,0x17667222df1ab3e1,0xab4110abab044166,0xb557babab1ab4114,0x51b661bbb5b5bbb7,0x2207b337b025200,0x61b1baa1e5915515,0xe61e47c7cabab446,0xbb99ab6abab44ab2,0x222912b662bbb98c,0x98c119339622df19,0x77111ac9991913b9,0x77b7b3e133111ac1,0xe9222966991ac917,0x9b997b97b3b999b2,0x5102df7b311ac1e9,0xbeb5531e5eb35511,0x12df6702df4eb0b0,0xb554b224bab4ab67,0xb2b6955ebeb4b554,0x302df4b224b4b224,0x491df502dfc2feb]) (by decide +kernel)
def n44_d7_14 := decStates xRoots6 wBank 9 48 [0x80297a0017014f6,0x5c0a7b80010053d4,0x4029ee140297e000,0xa7b0a00a5f0002,0x29fc020297c0014,0x3e000080a7b00004,0x700008029ec08029,0x6000200a7a0200a5,0x17029ec170297,0x5f2c00a5f0500a5f,0x2c0a5f0147e04814,0xa014f629814b60,0x40a7b00160053d80,0x29ec000296c0004,0x572d8ae3f02c00,0x71fc00f32d9e63f0,0xff811fc95802def,0x3d3b088bdc18ff82,0x117a181117a8a111,0x222f41a222f4122,0x2c445682c445e80,0x3711e10be00088b5,0x185251]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_14 : LevelN true n44_T 7 n44_d7_14 := n44_g7 (decHints n44_P 1753 [0xb0beb9555355eb35,0xab632f6802df4eb0,0xb224b4b554b55ab4,0x2dfeb402dfebeb4,0xb0b0b2c2f5591df6,0x21e0b2b662b0b6b6,0xb10b0b9b33eb0b0b,0x2b0b60beb0beb0b0,0xb0b30b20b0b20e0b,0x7c20b0beb0beb0be,0xb0b0b2eb0b981df2,0xb33eb2b662b0b6b6,0xb0beb1e0beb0b0b9,0xbeb0b30b2b0b60be,0x1e0b20e0beb0beb0,0x54b52eb691df27c2,0x7b54b52154b54b4b,0xb54b52454b54b993,0x54b0b2954b54b934,0xb46640b20e0beb4b,0x410b48f1df3310b0,0xbeb30b0b20b0b60b,0xb4b54b0b10b12120,0x33ed46640b20e0be,0x60b284eb0b49f1df,0x27c21e0b20beb30b,0xbebeb5eb521791df,0x2146640b3ebeb0e0,0xb0b4ebeb40b0b12,0xeeb0b4c4c7c7c0b3,0x22ed3e1df22ed8b0,0xa5f4c4c0bed3f1df,0xeb0bebeb5eb54c4c,0xb0b46640b30b0beb,0x4f1df22ed4ebeb40,0xb7c7c0bed0b30b0b,0x4b0ba5feb4c4cebe,0xb0beb0b0beb4b0b,0xb0b41e0b46640b2,0xb10b0b8e1df33ed,0xe0b20b0b20b60b2b,0xbeb0beb0b30bed0,0xb0beb0ba81df27c2,0xb0beb0b0beb4b0b4,0xe1df33ed46640b20,0x60b2b0e0beb0b0b9,0xbeb0beb0b30bed0b,0x91df27c20e0b20e0,0xb0b0bb02dfeb2eb8,0x33eb0b0b1e22b662,0xb662b0b0eeb302df,0xe1df33ed0b0b1e22,0xf2e20bedd02dfeb6,0x262b62b6332bbb1d,0xeb222f2e2b81df1e,0xb0bc02dfeb37bf3,0xb402df33eb2b662b,0x3ed2b662b1e0b0ee,0xbede02dfeb7e1df3,0xe262b62b6332b1e0,0x2e238bf3eb3d1df2,0x4b54b5222f2991df,0x631264340b30b112,0xb512232241342223,0x4220b30bed214b54,0xf34224d1df263643,0xb54b5922132234b2,0xf20b30bed502df34,0x2432e2636434cb1d,0xf341342213f22322,0x3eb3eb3532e5121d,0x4340b30b30b902df,0x4b554b1e524b24b6,0xb7c37cab535436ab,0x3336ab3634340b30,0x4ab34ab344ab3232,0xb4b40e4b45541e0b,0x4de0b4b54b4b1e54,0x4b41e21e46434242,0xeb3e54545544524b,0x56434ab30b30beb3,0x4443452323a4f535,0xe50e4b45541e0b35,0xe0b22e0b4b54b4b1,0xb1e21e4643424249,0xb54b545544b520e4,0xb30bed29602df34,0x3422c8f263643422,0x3f31e29bf3234b2f,0x3eb3eb3535355521,0x4330b30b30ba02df,0xf5354b4b53355643,0xab354b224b4b631d,0x30b7c37c44ab5356,0x4336ab363434330b,0x1dfab3354333ab34,0x541e0b3ab32234f3,0xb1e4b54b4b1e545,0x422e464341e0b2ae,0xe54455252e245542,0xab30b30beb333eb1,0x4f35443343456434,0x2245541e5232335a,0x1e2466445541e544,0x43424244554a33eb,0x5544522241e21e46,0x245541e545541e54,0xa33eb46644b4424b,0x422e464343e24554,0x1e25e5252e245542,0x33eb1e22b662b5e5,0x1e56332b1e21e5eb,0x2224b202fe5255e2,0xe5eb33eb2b662b4b,0x51e21e56332b3e21,0xbbb7b557b252e21e,0x4bac11b661bbb5b5,0x17b317b02201104b,0x14554191ac91771e,0x10770c12df198881,0x9111911911109901,0xbbb5b5bbb7b557b9,0x100100922901b661,0x227b1e99b97b227b,0x1b631bbb5b5bbb7b,0xbab01b551b7b227b,0x57b7ab777c7c660a,0xb221b2b5b5bbb7b5,0x2b07b337b1b221b1,0x158bbb8bbb12b0ab,0x55a1ab18b558b1eb,0xb2e5913e58b11c8b,0x58b558bbb8bbb0ee,0x59955abaaba5558b,0xc7cab3e58b11c8b5,0xbababebbbebbbab7,0xaabab111a1a58b58,0xabab594d1c9ababa,0xbb7caab7c7c0eab5,0xb58baaabab8bbb8b,0x11c14d4d2e9a9a58,0x5ababaaabab1b1df,0x8bbb3c11c1c5abab,0xa1ca58b58b118bbb,0x22df9991919c1df,0x51df1c5cb1c112af,0xbbbebbbebbb0b556,0xb1e0b0eebbbebfbf,0xaba550b8b0b8b0b8,0xf022df9abaabaaba,0x92e534f51559c81d,0xbb9eb8895151c91c,0xa58b58b1e58bbb8b,0x591c1c99aaba9aab,0x91e5cb5955911c15,0x51eebaebebaeb2e5,0xabaabade59eb881e,0x1c1c93e59aaba1e5,0xbb0e0b50b0bcb559,0xfbbb1e51e0babbeb,0xaba5ee0bebebbbeb,0xf93e5abaaba1e59a,0x134f55b91df9122d,0x2dfa14bb8b8bbb0b,0x8b9b11c155a411a9,0x588555155a58b50b,0x1115454139192e15,0x3b03b3b117070818,0x3b]) (by decide +kernel)
def n44_d7_15 := decStates xRoots6 wBank 9 48 [0x3e7a128b306928b7,0x396c003b16e3bc31,0x2e2dc002e2fc678,0x3d010212f3103f80,0xb884f60002042,0x24427b00028213d8,0x1fc1600109ec000,0x400682dc00682fcd,0x5f800ba5b800ba5f,0x7f123fbd47f04bd4,0x25d860b25d834b25,0xa0b7258a0b70496,0xa2f40009141ee33,0x2dec5a92dec5b827,0x50d890bd1d090bd2,0x17af71217a631217,0x242f44c242f41224,0x2c485e870485e844,0x5be2c7f00090b50,0x630b519be0b519be,0x70115e3d0116e53,0x74022bc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_15 : LevelN true n44_T 7 n44_d7_15 := n44_g7 (decHints n44_P 1524 [0x8111545422919111,0x1403b3b011707081,0x143e01e10001e141,0x5e11e01414141414,0xfbbb1535e01e71e0,0x2dfab11bb8b8b18b,0x58b338b55aba11e9,0x513c11555355ab4e,0xbb6b6bbb4b554b3e,0x5505504b224b0660,0xe415991722df1e51,0x2de483383e29e429,0xb0623e4244b4441e,0xb9b594b227b4b224,0xb322254b3cf9f6fe,0x82df690bb6b6bbb4,0x24b4b554b550096f,0x9beb9595355954b2,0x557bf6f5d91df9eb,0xf63b1bbb5b5bbb7b,0x2003b1b1b3b6092d,0x21f7b227b0330029,0x2b06fe0b3b3b991e,0x3bb0b0b20e0b2b66,0x2b1e20bbb0b0b1c3,0xb0b2e262b62b633,0xe0b3521df38251f2,0xdf33bb2b662b202f,0x32b1e0bbb0b0bae1,0x1df381e262b62b63,0xb34b11251f2e2362,0x4220b30bbb211354,0x1322341342263643,0xbbb299354b34b992,0x3422636434220b30,0x4b44293222932341,0x30b30bbb3a3444b4,0x331e434443434443,0x4343223448f431e4,0xbbb333844b44b52e,0x4344433435e40b30,0x557b57b6d7b23233,0xb5bfbbb1c35556d5,0x551b661bbb5b5be,0x9905507b227b5500,0x50056bfb56d4b1e5,0xb54b6d4b27feb1c5,0x2df1e56d356d5554,0xbb6b6beb6bfbbbe1,0x5505504b224b0660,0x127f59955ebd22df,0x1119b42244b224b5,0x595524b24be91df9,0x50550660bb6b6bbb,0xdf9eb9beb9422405,0x66727b27b5615f91,0xb1b661bbb5b5bbb7,0xabab051b1b57b227,0x27b7ab77ab77c7c0,0x61bbb5b5bbb5527b,0x55050057b227b1b6,0x2e06cf542455eb90,0x76cf1e01b1b1414,0xf77aa1b1bab4943e,0x8854545e02b1df6c,0x880933928066022,0x6b88335b25b5b266,0x2806601e28854548,0x25b5b26608809337,0x3bb37826b288335b,0x6ebf8a36b3af1df3,0xc33bb3ec1c33ad1c,0x23233369b3633361,0x5435c33b5c3335c3,0x339280660221e854,0x282222b662b08809,0xeb8eb8822e8338c8,0xe8eb3381e22b662b,0x9b338c2822b662b1,0x2b6332b1e28fcfc8,0x63fc382fc5e262b6,0xb662b2b62b662b2b,0xe262b62b1e24ddb2,0xb22262b62b6332b1,0x662b6661ad060df3,0xad2e6ad66bb5c5c6,0x65c69633962265c6,0x62b1bb8cbb1e15c6,0x1e29331dc216662b,0xc1bb8cbb99919121,0xdc92e26662b62b98,0x1c69922933129222,0x361c33bb3ec1c331,0x35c3232333693633,0x991919935c395c33,0x62b669bb1bb99b9b,0xc92e29222922262b,0x19195c223139992d,0x62b9bb140dfbb999,0x611393921219962b,0x6963b66bb3b6613b,0xb3639262666f3b4e,0x3933bb3993319362,0x93232393336332b9,0x662bbb9fbbb391e3,0xb662b3e22e93392b,0x3e29bbfbbb933bb2,0x391e262b62b6332b,0x8857b57b2dc2e239,0x1b661b25b35b22fc,0xb0133bb5b800085b,0x49b2e83388a80bb6,0x92806601e21e8545,0x2222b662b0880933,0xb882222e8338c828,0x3383e22b662beb8e,0x8c2822b662b1e8eb,0x32b1e28fcfc89b33,0x382fc7e262b62b63,0x662b5e0b2ae0b3fc,0xb0b9b338c0e0b2b,0xb62b6332b1e20bfc,0x380bfc20e0b1e262,0x1661898854543fc,0x1e18988088088066,0xecaaec3ea88aa86b,0x942dfa9a5b5b4ea9,0x1ea4c4c1eadb1dfa,0x77aadb4ddbad4ddb,0x4c4c994c4c995b5b,0xdbd32dff3f4cf]) (by decide +kernel)
def n44_d7_16 := decStates xRoots6 wBank 9 48 [0x3f20008af3b808b7,0x117e600115e4b011,0x45f82c30023bc660,0x8bf21808bf0a80,0x790115e200115e32,0x3df4022bcbe022bd,0x57d808ef00024047,0x1a023bdf8022bc1,0x13008af22008af0e,0x1600011de8f0115e,0x38a4045792404578,0xf719808b725808b,0x12023dc001801,0x11ee0006808f7,0x8e714800047b8c8,0x38001a0239c00090,0x200011ce0b00008e,0x1c0455818045d8a,0x3f00024d27bba87f,0x740009041ee15c69,0x40020f500200107,0x36083d436082f40,0x41ea007e820f500,0x105e8d4105e8002e,0x48]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_16 : LevelN true n44_T 7 n44_d7_16 := n44_g7 (decHints n44_P 1029 [0x13310aa033885454,0x6b11aa8338088088,0xc5b5b11339c9c888,0xd4c87f4c990c1df4,0x5bbb7d22bb8d229f,0x4c77334ddb14c94c,0xdb4cdb4c5b5b4c11,0xb8ba01df4cdb4c99,0xc5bbb8d22bb7227e,0x94cbd1df894cdb94,0x15bbb7dbb9d0ac8d,0x2b2bbb3c084c1c6b,0xb8b91c721df6b12d,0x94cdb5bbb8d22bbe,0xb5b5b3c8d1e13311,0xd4c1242df9111dbd,0xb00882266338855f,0x633111e894caa5b5,0xcf11db4c5b5b1e16,0x866338855bbf1c15,0xa1e894caa5b5b008,0xc8cfaaec8dec777c,0xd4c10e4c36fdb4c4,0xb008811aa338855f,0x51dfdb1e811aa5b5,0x33dbad4ddb50f4c8,0xdb4cdb5b5b4cdb77,0x961df4cdb0e4cb8f,0x2df5b5b88999b2e9,0x9542df94c94cf914,0x5b5b88a9aa2e94c9,0x8c8d9eb89a94c3ea,0xa331ea94c94cb4f8,0xa4c4caa9aaa5b5ba,0x4c7d334c4c9d9d1c,0x4cdd4c5b4c5b5b4c,0x38854544cfd9980f,0x880888d22906603,0x886b94caa833888c,0x66033eb88854548,0x8c0880884e1df229,0x8db6b894caa83388,0x93a8db94c722bb88,0xb0b878f931341df8,0x4c6bbb7f1df22bbe,0x6bbb37deb0bdbdb9,0x1ea00337c2ea78f9,0x9aaec6b6b5f1dfec,0x6fad4faa7d1dfaaa,0xa50df98fdba4c4c4,0x6b6b4c4c11334c4c,0x1df0e4cac1df0e4c,0x511994c4cb51dfa5,0x1df900aa33eb8885,0x4f8aa6b6b88c886f,0x331e4c9d9d94c98b,0x4c6b6b1e4c7d4c4c,0xdf4c80fcd1df4c6b,0x141499b51df4ca51,0x111661766713c11,0xba113c1103cb72df,0xdf742df10bf11dbd,0xa9caa9caa9a9a821,0x9b1ea7ca7ca7ca7c,0xacb9cb9aacb92ccb,0xea9ba9ba9ba9ba99,0xba1dfa42df932df2,0xaae4fc42dfa9b1df,0x5af29fd42dfb42df,0x1b35b5bbb57b57ba,0xb335b02920011b66,0x3b3b13b911102205,0x1ac741dfa3336b0a,0xbb3ecbb1bb115b11,0xb36bbb3ecee1df33,0xe0beb0b841df8a6,0xf6b0b0b6b6b20b6b,0xbebbb0bbb0e0b97,0xb0beb0beb0beb0b,0xb0b0beb0bbe1dffb,0xb0b6beb339b2b662,0x97feb6b0b0b6b6be,0xba60b60b61e0beb,0x6a6661e0ba66bba6,0xa0b6a68633a6226a,0x60b0ba60b61e0beb,0x6a6a61e0ba66bba6,0x6c6fa66fc86633a6,0xeb0b60bfc66a6226,0x6afbfc62b666bb66,0x66339b666fc6fc66,0x26b6b35ffc666b6b,0xb22eb0b30b6fc6b2,0x2636332b216b36bb,0xe0b21322339b382,0x2b1c33bb0b0b30b3,0x30b0beb0b2323633,0xb0b30bfc63eb38eb,0x33361c33bb3eca3e,0x33fc32323336fc36,0x3fc38fc3]) (by decide +kernel)
def n44_d7_17 := decStates xRoots6 wBank 9 48 [0x8820fd08820bd,0x2c105e8007e083f4,0x5041ea000a020f50,0xf5003f8107a8006,0x22083d4000904,0x416a001f820f5,0x31c5a82c00083d4,0x500204b50063cb50,0x6447fc80fe007196,0x77941ff263fe487f,0x52df2a3d2dc0e5c2,0x1625b8187a598347,0x5da787f00658b700,0x30bb150b0bb203fc,0x7238fe00cb96e201,0xfe2f0397e002396,0x2896e0b2895e0c,0x16f001fc008d2dc,0x6005616eac1fc010,0x2dc00b22dc16b22f,0x745f844745f80112,0x58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_17 : LevelN true n44_T 7 n44_d7_17 := n44_g7 (decHints n44_P 1552 [0xbbb1e0b80b81e0ba,0x8210b880b62b62b0,0x808f8beb0e0b3eb3,0x2df0b10e0b2eb0b,0x6b126b6b4e0df6bd,0xb38c83eb0b30beb3,0xfc36332bfc39b33b,0xb30b3fc1e3832323,0xb9b36b36bbb22eb0,0x39b3822636332b29,0xe0b29b32229b323,0xce1df33bb30b30b3,0xeb30b0b6332b0b0b,0x9dfb3eb32233eb38,0xfb333bb33eb0b30b,0x1e36332b3fbfb9b3,0x39b6b226b6b9b36b,0xb3ec33eb0b30bfc6,0x3633363ade1df33b,0x33fc8333fc2e36fc,0xa3fc32233941dffc,0xdf0beb0b80b81e0b,0x62b0e0bbb0b0b550,0xb3eb38921df862b,0x4e0beb0e0b08f80b,0xb6bfb9bfbfce02df,0xbfc62b62b3e6bbb6,0xdffcbbbb39b38c9,0xb203fe0b0e6bdc4e,0xb6b6bfb33bb2b662,0x62b62b6332b1e6bb,0xb32fc2e23fc381e2,0xb3838ceb0b30b33e,0x3836332bfc39b33b,0xfbbb23233fc3fc3e,0x22e93392b662bbb9,0xbbb933bb2b662b3e,0x332b6b2226b29bbf,0xe239391e262b62b6,0xb662b203fe0b2dc2,0xb0b50b0beb33bb2,0x1e56332b6b0e0b6b,0xa7cbb252e21e51e2,0x1ea7c33a2b662bbb,0xbfb33bb2b662b3e2,0x2b6b2226b2abbfbb,0xfc3a1e262b62b633,0xbbbfbfbbb2fc2e23,0x2df3b9b339b2b662,0xb2b662b3e23b9dc5,0x6b23bbbfbbbfb33b,0x62b62b6332b6b222,0xb2dc2e239b33b1e2,0x1e15bbb5bbb57b57,0x1106b6b3c11b661b,0x91dbdb5b315b0220,0x35bbb57b57b881ac,0xb122bb1b661b335b,0x894caa0bb805b005,0xb25b2fc257b57b1e,0xb661b888c8886665,0x1b93395b800085b1,0x7b57b787881bbb6b,0x1b1b221b5b35bbb5,0x3b2b05b335b1b22,0xbbb57b57b8810e2b,0x12211b661b985b35,0x8aa1bbb81b5b005b,0x932dfa669bab4648,0x605c6060091e62cf,0x1154545c6d81df2e,0x60131e616668661,0x545403b603b3b616,0x6022666166866111,0x464141403b606160,0x16611e0141414641,0x3e061614e02e1661,0xb6654b54b5e06767,0x2200360666b66bb,0x4b54b61691e60160,0x2b9b96bbb6b0e2b5,0x2b9066032222b02b,0x2b92b2b633602200,0x2df5b65bbb57b57b,0x6663f661b371dfa3,0x21b033002620061b,0x2b43b6693b6661b2,0x2b2ccba2b2b9bab4,0xb2b92e2b1b2b1b2b,0x1703b2b0072b03b2,0x481df3b2e1711414,0x2b02e71b71b17111,0xf3b1113b12b0103b,0xb3b02b3b01e1262d,0x77173e1711414173,0x103b1117771b71b,0x3b3b1113b3b2b02b,0x2b2254b54b03b2b0,0x2b6331e26b66b2b6,0xb6b002b606332b22,0x57b57b2b662b2a06,0xccb5b65b2b2b662b,0xb62b62b6332b3e22,0xb61b61b1b2b1b221,0xb54b2b662b3b21b2,0xb66b2b2b662b2254,0x2b1e2471dfb32df6,0x2b1e262b62b633,0x23b22022002b606,0x1df16021b5c5c606,0xb57b57b3b663b7ca,0x32df5b65bbb3b663,0xb63b63b3e6571dfc,0x330026200663b63,0xec1ea553b61b221b,0xaaa1e033aa1e3aaa,0xbbb6bb6654b54b0c,0x33a61e366aa6b66,0xaaa62260a6006b6b,0xbbb166654b54b766,0x22066671e3666b66,0x7b57b61600607600,0x6631b61b5b65bbb5,0x1b221b660006633,0x54b54b0ecc669016,0x33060666b66bbb66,0xccc6601600220663,0x657b57bcc66cc69c,0x66cc1e35b65bbbcc,0xcc607601b221b600,0xcc66654b54bcc60e,0x66cc1e3666b66bbb,0xecc6006076002206,0xb2254b54b6332b60,0x332b1e26b66b2b62,0x4b2106b6b002b606,0xb96bbb6b0e2b54b5,0x2b901e620202b2b9,0x2b2d2b12b2b02200,0x61b02b062b945546]) (by decide +kernel)
def n44_d7_18 := decStates xRoots6 wBank 9 48 [0x323fe607f000e8b7,0x21fc16842fd083fe,0x7363f800281b3df3,0x57801225b82d225f,0x74b700168b705968,0x30b96e4b0b96e007,0x1a173dca6172dc6,0x5cb70a85cb70e,0x1012dc00090b9ce,0x78011c5b802045b8,0x4b7058bcbf200bcb,0x2017e005996e0017,0x787fce8ff9c1fc22,0x3fe7c7f08980bfc,0x104305f878305fe8,0x2f04850af058a8af,0x40fe111017e0b0a1,0xbf158fe112f97ea,0x3fa707f2c0fe1c46,0x2083fc0c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_18 : LevelN true n44_T 7 n44_d7_18 := n44_g7 (decHints n44_P 1247 [0x66b2b2254b54b2b6,0xb1e2671dfd32df6b,0x2b606002b2262b62,0xb57b57b272202200,0xb1b221b1e25b65b2,0x7b57b7202b606442,0xb21b9b95bbb5b2b5,0x2b1b221b2b2b3321,0x2b69992b02b90600,0x2df5b65b2b57b57b,0x21b62b1e2771dfe3,0x3b202b606002b1b2,0x7b57b7661b02b62b,0x6766ecec5b65b2b5,0x2d6061b1b1622667,0xa2f9545460676660,0xc5b65bbb57b57b76,0xb5422467671e67c7,0x79b76660ab6051b1,0xb6654b54b7663376,0x667671e66b26b26b,0x6006077660663376,0x9aaa9a3aaa55aa61,0x4b54ba6cbaaa8800,0x1e66b36bbb6bb665,0x60066b006b666a6a,0xa66aaa62260e6fa6,0x262666bb6654b54b,0x66a6a1e6aa66b26b,0x6b77666b6b663396,0x833954546a6b006b,0x930222363603022,0x3722545493122322,0x3022236360302283,0x2254b54b12223207,0x23636030220b30b1,0xf8b1df1232013022,0xdf93911e71e1f51d,0x3233314bac231172,0xb36bbb2254b54b33,0x3013022636030226,0x6003337337621322,0xb54b371e372e3673,0xfb3bb6b36bbb3354,0xe6b327373603033,0x4b311e3011330323,0x36b36bbb1e5354b5,0x5055024b4b260303,0xbbb3354b54b35335,0x2002636030336b36,0x3909311e30113303,0x2df154b54b910320,0x1552df6bbb6bbbf0,0x103ac00220776060,0xbbb3354b54b11999,0x2002736030336b36,0x57b4524311e30130,0x61b5bbb5bbb8157b,0x388321218aaa61b,0xb57b57b038005b5b,0x39361b31b5b35bb,0x1302002933303303,0x5b35bbb57b57b330,0x303303036361b31b,0x401b131b2002772e,0x35bbb57b57b33452,0x4b34b37361b31b5b,0xb137b20021333033,0x5b35bbb57b57b887,0x882121aa61b61b98,0xdc1df0bb805b005b,0x761b27273312361b,0x9b942f98c9955272,0xd61e90091912e93b,0xe3693631b31b3ecb,0x9555c373335c3221,0x3002332933363933,0xbb57b57b45240393,0x32261b31b635b35b,0x212220324b24b22,0xb90ffb4554013002,0x3fb3bb5357b57b37,0x90f5b35b35b3bb1e,0x1b4c1df3eb1df3fb,0x30333272df3361b3,0x5b35b2be0df30330,0x70130d21df35b32,0xbdbdb57b57b77063,0x75bfb3bbb5b3b5bb,0x73b61b61b71b5c77,0x3b20773b7f7f3b66,0xb137b62df3b32070,0x2203b3b1b711b71,0x5bbbdbdb57b57b76,0x62020666766675b6,0x2b603b3b1b61b17,0xb635b35bbb57b57b,0xc303303033361b31,0xd601305c31b21b25,0x335b35bbb57b57bb,0xb21b22d303036936,0x7302d31]) (by decide +kernel)
def n44_d7_19 := decStates xRoots6 wBank 9 48 [0x4c3fe847f1f824bf,0x7e8c1a5f837445fa,0xbf1f834bf2d834b,0x78bf330fe1122,0x54bf0a8ffa40f17e,0x50a97fa50a97e110,0xffa61fc00152fe0,0x503f8987fd38fed8,0x7d50ffa91fc683fe,0x2fdc43feac7f6e8f,0x412ff583f8a422,0x7828ffae1ff5a3f8,0x1ff603fa7c7fd78f,0x4c7fd90fe381ff62,0x7b61ff6a3fed07fd,0x4f9985fdc0ffb71f,0x789f0e078]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_19 : LevelN true n44_T 7 n44_d7_19 := n44_g7 (decHints n44_P 1298 [0xec2c0761b3fb6bec,0x7b3c3f38ca41df83,0xcccc5bbb5bbb57b5,0x910ac019961b61b,0x7b0310332020acac,0x1b5bbb5bbb1157b5,0x1022012226661b6,0x5450220010121222,0x24061df42127b524,0xdf83cb212360df09,0x2462b2d00cf28161,0xbb1e157b57b1e145,0x61b61b67675bbb5b,0xcc4b1311138fcc31,0x3303030c3cc0114b,0x21213e7f88fbeb83,0xdc28c38fbeb81221,0xb5bbb1157b57b111,0xc19161b61b1e75bb,0x330114bac4b1e1a,0x4b1abf57bac33202,0x511352df517b557b,0x12df11b7676777b1,0x7b551101e1652df0,0x1b775bbb5bbb57b5,0x2053414b15561b6,0xdbdb57b57b1e7352,0x71bcc2e75bbb5bbb,0x77cc71d1df61b61b,0xb993320203301017,0x5bbb5bbb9b957b57,0x2202922261b61b66,0x7b99220707992090,0x65bbb5bbb9b957b5,0x20292229261b61b6,0xb522201019920902,0xb565bbb5bbb57b57,0x220252229261b61,0x2df3b5c224141205,0xff32df57b57b3b86,0xb3b25bbb5bbb871d,0x1b3b1bfc1df3b663,0x23b2221d23b61b6,0x1c21df3b203b022,0xbb1157b57b112201,0x9161b31b665bbb5b,0xb09990114b94b1e1,0xbbdddd57b57b6602,0x2b21b21b665b2b5b,0xb31bdd3b21b21b3b,0x57b57b17b1e16631,0xb11fb1bbbb5202df,0xb1e75b15bbb5bfbb,0xb4b1e1fb19161b61,0xe91128280bbbb4bf,0x5bbb98c9957b57b1,0x28289961b61b5bbb,0x7b17b55990bb0199,0x5bfb252dfbb557b5,0x59161b61b5b15bbb,0x4240554b54b51515,0x83f8b140df57b152,0xb957b57b5557b27b,0x561b61b5bbb5bbbe,0xeb89505059524245,0x7b1221212106f8fb,0x1b1e65b65bbb57b5,0x4b64b6111e6161b6,0xb57b57b612020066,0xb02626a6665b65bb,0xbb57b57b766a5b05,0x606774e6765b65b,0xb9b957b57b672020,0x61b61b93b5bbb5bb,0x2b2b060199202099,0xb88f4cf57b57b3b6,0x20203b1e695b65bb,0x257b57b7662b0601,0x5b773e6765b25b26,0xb57ba667363905b0,0x26a1e6a5b35bbb57,0x57b57b6a05b05b26,0x361b31b735b35bbb,0x2330334b34b3112e,0x5357b57b37b31020,0x135b35b35b3bb3bb,0x4b3112e361b31b73,0x7b553132320334b3,0xb5b35bbb557b57b3,0x54b5153553361b31,0x57b354242350554b,0xb31b635b35bbb57b,0x334b34b3112e361,0xbb3157b57b310202,0x31361b31b935b35b,0x7b5531020233236b,0x31b735b35bbb57b5,0x235434b31535561b,0x35bbb57b57b35020,0x37733361b31b735b,0x57b7637020233030,0x1e36675b35bbb57b,0x62e1370202030377,0x11663e1331133116,0x33763362e1331133,0x31138f311e367676,0x1baabbbbaa30c3cc,0xb1ba1e377888c1ba,0x833bb33eb3381b31,0xdf3fb1df33a333bb,0x338c2e38d1df35c1,0x3313fb2e3124f]) (by decide +kernel)
def n44_d7_20 := decStates xRoots6 wBank 9 48 [0x1f088989f088549f,0x7024afdc8be1c131,0x6410495e150495e1,0x2dc67ba2dc70092b,0xe5b94f765b8020c,0x2b8b700420b7004,0x6001516e201516e0,0x39c52142dc00142d,0xb00050e70002428,0x5c01bd2dc01bc2dc,0x5b8037c5b801045,0x2a0b700424b70008,0x7096e002f96e00,0x5c008b2dc002b2dc,0x5b8037e5b801605,0x40cb7003f8b70023,0xd5316e008216e00,0x220d3dc4c0d2dc,0x700078b71c034b70,0x16e005a16e000a96,0x113dc52262dc0026,0x104b714800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_20 : LevelN true n44_T 7 n44_d7_20 := n44_g7 (decHints n44_P 1533 [0x1ac1102df7b17b17,0xb133111abf911e71,0xe97b97b95c7b37b7,0x299221e966f50df1,0x2df3b63b67b27b7b,0xf1e61b91ba71df14,0xb2692203b060e81d,0x5452e454541b21b1,0x1661466454545454,0x454646464641e52e,0xea1e544455561615,0x1ba1b0d1df1ea9b4,0x3773a472dfa39b1b,0xececdbdb1e733003,0xc1b1b71bcc7775c7,0xcc77cc1e7cc75c75,0x1baa9a34ea33005c,0xecaaa8da77aa91ba,0xe31b31b97373ec77,0x39225454375e3771,0x3022236360302283,0x4b54b9391e232207,0x223bb6b36bbb225,0x6b6b201302263603,0xb30b92254b54b212,0x1302223636030220,0x554b54b939223220,0x6030226b36bbb225,0x2524b4b205502263,0x26b36bbb2254b54b,0x20730226360302,0xbbb3354b54b76272,0x233673336336b36,0x9313003077330320,0x9113901e193b9b99,0xbbb3b99954b54b1e,0x119b96bfb9bb6b96,0x2290117760603b3b,0x9939930092290032,0xbbb2254b54b113b9,0x3022636030226b36,0x2293293222932301,0x938a1df23931e293,0x30333ec33bd62923,0xf5c2e372e3693630,0xe39335535c22b41d,0x239391e303036391,0x36bbb2254b54b233,0x22636030223bb6b,0xb29229326b6b2013,0x6b36bbb225554b54,0xb205502263603022,0x54b54b25225524b4,0x36030226b36bbb22,0x9229320020730226,0x6bbb3bb2254b54b2,0x9b322603063226b3,0x29b26b6b209b3022,0xbb3242df3354b54b,0x3b2e36030336b36b,0x2320030223202e3,0xbbb3bb2254b54b31,0x3022603063226b36,0x4b54b2126b6b209b,0x3063226b36bbb225,0x2123013032020260,0x6bbb35cf3354b54b,0x301e3202063336b3,0x354b54b31022003b,0x336b36bbb3442df3,0x2003b301e3202063,0x54b34b90ffb33b02,0x6b36b3bb1e35354b,0x333fb3bbfb90f6b3,0x29d1df360306c1df,0x3e21df36b326b36b,0x113300333372df3,0x24b24b553be0df33,0x30336b36bbb3eb53,0x40dbf53505335560,0x24b234b555335422,0xb36bfb3bb3eb5325,0xb533556030336b36,0xb224b4bdbf5354b4,0x3554b54b34b53354,0x6030336b36bbb1e5,0x55055033554b24b2,0x6b23bb3354b54b35,0x9b301e36030336b2,0x4b54b9dfb3132230,0x6b26b232333bb335,0x6b1e3603033fb9b3,0x4b39b6b226b6b9b3,0x336b36bbb3354b5,0x3335c3020263603,0x4bbd635c33011330,0x1e36b36bbb3354b5,0x32d30202336936,0x69b932d300307733,0x9b1e922202121196,0x61df922219992966,0x24361df022092222,0xdf9333221e393045,0x4b1e83162f1e3461,0xbbb8bb8bbeb854b5,0x608aa8aa8fb6bbb6,0x8336b06b039b3860,0x54bacabf122fbe7f,0xb11112dfa22df54b,0xf1df752df6bbb6bb,0x2033606077cccc0,0x4b54b1e82e133992,0xbbb6bbb8bb8bb225,0x8606062b62b28226,0x6b22826b313939b3,0x2254b54b1e90086b,0xbbb6bbb99b9b99b9,0x939606062b62b226,0x91e2922292201093,0x2e966229b9229900,0x54b029261df29222,0xb361df83f0bc52df,0xeb854b54b8854b24,0xaa8fb6b36b0ebb98,0xbbbb06b06b986060,0x122906f8]) (by decide +kernel)
def n44_d7_21 := decStates xRoots6 wBank 9 48 [0x170007897000e0b7,0x70f6001312e005a1,0x7b0011cb3238f67,0x5d8616a5df007b76,0x280c5da8c7b04ad4,0x31a818bb10018bb1,0x1767f03176090317,0x1103176061ec1a06,0x6c64062ec00062ec,0x65d8000c5982c0c5,0x1cbbe081cbb0d81,0x460397640039762f,0x6cd4072ec30072ec,0x63d8340e5d8240e5,0xe5d8440e5d81,0x332481cbb0581cbb,0x60f60d0617600039,0x61c2897618289760,0x610f6f41ec363a2e,0x81b2ec16180d9f7,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_21 : LevelN true n44_T 7 n44_d7_21 := n44_g7 (decHints n44_P 1778 [0x36b36bbb3354b54b,0x1330202336030933,0xa8a8bb88bb331313,0x30df8eb8eb8eb338,0x8bb8bb212dfeb331,0x3fbbb8bb8bb833bb,0xb3472df3a130df83,0xf33a8caeca7c1df9,0x3fbfb2e39b38ad1d,0xb662bbb88bb124f3,0x662b3e2181813382,0x3e28bb8bb833bb2b,0x311e262b62b6332b,0x40df902224b2e231,0x2e93392b662b9b9e,0x3542df92b662b3e2,0x2b3e299b9b99d7f3,0x39391e262b62b633,0x11662e102224b4e2,0x13311663e1331133,0x67633763362e1331,0xc311572df311e367,0xb662b9b99c930c3c,0x2b662b2e93391e22,0x9b9b992c33cb91e2,0x262b62b6332b1e29,0xd52df9393926af5e,0x22e93392b662b9b9,0x33642df92b662b3e,0xb3e299b9b99c71df,0x9391e262b62b6332,0x5454545426af4e23,0x116611e454545454,0x767446645542e166,0x5441e54616145546,0x5454545454545445,0x9a66eba66eb1e454,0x444691e64554aeba,0x55441e546cb69455,0x1b1b6614e6bba64,0x966bbaaa600db61e,0xe01e61b1b66fb1e6,0x1667e16611662e15,0x76767671e66e1661,0x9611672df6161616,0x81df3b5e1414111e,0x3b6077606071e15,0x3b01113b113b1601,0x7775e14143b3b06,0x3b6060103b111606,0x1403b603b3b1113b,0x61676742e1ab1ab4,0xabab0abab441ab61,0x1663cdbdb7464760,0x61b1b1e611e67600,0x7464767e03b1df5e,0x1e676661663cdbdb,0x3b1df66060606667,0x46403b603b3b6776,0xe6166060661661e1,0x464141403b606112,0x16611e0141414641,0x1e067677e02e1661,0x4000400477e06161,0x4416400476400411,0x461641464404abab,0x2df611661312df61,0x611e062e01616685,0x6872df0001060061,0x74616476600a1df6,0x66b52df63c912df6,0x7062e061e0161,0xabab609cf66972df,0x3ce5f742dfab4ab4,0x67673b3b0013c1,0x4c4f1e0c4f006161,0x1e0ab4ab47464141,0x667fafab46b22df4,0x52df1e01f5f10bf1,0x671f1df166952df4,0x66e72df8e071e067,0x67b47b4a1001a1df,0xb7b4aa4664006400,0x64001b1b667b4667,0x4647cab3e0646464,0xca667cabab666ab6,0x1e6ab64666447c7,0xb4ab4ab60ab60046,0x2ccba9ba9bcb9ca,0xc5cda1dff52df606,0x3d482df00cb6099c,0xbcccf0df282df990,0xba669bab464cccbc,0x5c669666060662cc,0xab646405c600cb60,0x6441e67c7ca667c6,0x4ab60ab6069c69ab,0x8f942dfa669bab46,0x91e01b1b1e613e61,0x464cf1df61e063d6,0x81dfa42dfa669bab,0x3d602d1e62b3e60,0xccbab464ab602d60,0x3e61b1b3e0a669b2,0x669b2ccbab4647e0,0xcb5c2e696606066a,0x4ab464a4a405c606,0xa669b1e09494ab46,0xe0a2c9bacb9a669b,0xb7e06cb695e01e61,0x644aa4aa0004004a,0x4049944ab64004ab,0xdf6ab469c64ab464,0x1dfb42dfa669b512,0xe661f6a662c69b18,0x6006f81df692e601,0x63d66cb69000aaf0,0x9b9949499602a1df,0xdf3e03d000a9ba9,0xe090063d69baf0df,0xdc42dfab464ab691,0xdf062e0600a669b3,0x64a4a461e01e6001,0xc22df41e09494ab4,0xf9a669b612dfab46,0x1e0a281df9bad42d,0x2f1dfa66a52df9b,0xf91e01e60c41df5e,0x4a1df3a1df66782d,0x2df66922dfaaf00,0xf66152df3df42df0,0x3d3b2e63d4e6fe1d,0x52dfd12df63b63b6,0x322dfbf1df0e1dfe,0xbf66522dfdf1df66,0xbff1df3d3d822dff,0x132df3bf4fc82df3,0xdf66332df1e1df66,0xd3d052dfe42df2e1,0x2df3b5e1df381df3,0xf66062df63b25fd8,0x3b63d6162df6ea1d,0x63b63d6a82df63b6,0xf3d3b6c5f3be82df,0xdb333bb33ab63bd5,0x333003313633362d,0xaa66552d3db333db,0xa6660300606066bb,0x7b7db6a33aa33daf,0xadad72d6662b67b6,0xd61b1b667b27b7b2,0x64141471e6767222,0x6611e01414146414,0xe067677e02e16611,0xa9c42ca47e061611,0xe09494ab464ab464,0xbacb9a669ba669b1,0xb695e01e61e0a2c9,0x62b7db766447e06c,0xbadad72d67b67b66,0xd66773e6767b7b67,2]) (by decide +kernel)
def n44_d7_22 := decStates xRoots6 wBank 9 23 [0x6b2486cbb1906cbb,0x301b3cc16090d9,0xd9e6000486cf30,0x1105e8e9105e8c80,0x5b4287e0070cb613,0xcbe0c08cbe00428,0x1197c0d1197c091,0x232d816232f80,0x57000765f060765f,0x6cfa000ecb6058ec,0x44121b3e822180]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7_22 : LevelN true n44_T 7 n44_d7_22 := n44_g7 (decHints n44_P 820 [0x6667b47b0064004a,0x67b7b47b040044,0x64004a601c600706,0xb47b00aa67b47b00,0x4a6000660067b7,0x440094aa00ab4ab4,0x1c01b1b2d0770094,0x66640064b44b004a,0x4440400064b4b44b,0x6001b01b70600766,0xaa640064b44b004a,0x64b4b44b644466,0xdf0600661e064040,0x4b641e04a6066d41,0xb6444040002e64b4,0x7607a1df664b4b44,0xb2b8b68b2b600760,0x1e2dbdb5b65b2b62,0x2b6332b1e262b62b,0x8b98b993b22262b6,0x665b9b5b99b99b99,0x92e292229262b62b,0xe51e0b2231319928,0x4b0e0b4b0e0b50b5,0xe56332b1e0b2ae0b,0x25e5252e21e51e21,0x391e22b662b5e51e,0x1e56332b1e21e593,0x2224b202fe5255e2,0x21e593392b662b4b,0x1e51e21e56332b3e,0xb8bbb5a5aaa252e2,0xbaa44aa1114148bb,0xa52ea4aa49b4d1c9,0x9b4a48bbb8bbbaa5,0x1df11c14d4daa9ba,0xc51c4aa4aa44aa4b,0xc48bbb8bbb3c3c51,0xf0e9b19b1bc1df41,0x49af1c4117af792d,0xb8b0b8b11550b55,0x8b0b8bfbfb2e0b8b,0xdf9ba4a4a4a48b0b,0xaf51459b091df792,0x55151c9b1c9b4448,0xb8bfb9bb888b58b5,0xc155a4a4aa8b88bb,0xb9b54449b459b11,0xdf51e0b1e545541e,0x4a41e0bfbee0b392,0x2df9b4554a4a2e4a,0xab8af555a1df9b89,0xb38bfb3bb335352e,0x31333aabab338b38,0xab351e3ab333abab,0xb92df32e50b5ab35,0xb0b32e0bfb30b2e5,0xb0b8b0b8bfb30b50,0x551e3ab33aab33a8,0xfe5351e32e5eaf53,0xeb83342feb8a8a04,0xb33aeb8330ceb3e5,0x51e33e5ab33a1e5a,0xe0b1e51e0b50b0c5,0x2e0b1e5c92df2e51,0xe0bfb0b0b55e0bfb,0xe5ab33a1e5ab33a1,0xb7b4441eaf551e33,0x42e01b1b01b04007,0x4aaa4047440072d1,0xb1b01b04007b7b44,0x43e074005c2d7701,0x404ab4]) (by decide +kernel)
def n44_d7 : List (List Nat) := ((((n44_d7_0 ++ n44_d7_1) ++ (n44_d7_2 ++ (n44_d7_3 ++ n44_d7_4))) ++ ((n44_d7_5 ++ (n44_d7_6 ++ n44_d7_7)) ++ (n44_d7_8 ++ (n44_d7_9 ++ n44_d7_10)))) ++ (((n44_d7_11 ++ (n44_d7_12 ++ n44_d7_13)) ++ (n44_d7_14 ++ (n44_d7_15 ++ n44_d7_16))) ++ ((n44_d7_17 ++ (n44_d7_18 ++ n44_d7_19)) ++ (n44_d7_20 ++ (n44_d7_21 ++ n44_d7_22)))))
theorem n44_l7 : LevelN true n44_T 7 n44_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n44_l7_0 n44_l7_1) (LevelN_append n44_l7_2 (LevelN_append n44_l7_3 n44_l7_4))) (LevelN_append (LevelN_append n44_l7_5 (LevelN_append n44_l7_6 n44_l7_7)) (LevelN_append n44_l7_8 (LevelN_append n44_l7_9 n44_l7_10)))) (LevelN_append (LevelN_append (LevelN_append n44_l7_11 (LevelN_append n44_l7_12 n44_l7_13)) (LevelN_append n44_l7_14 (LevelN_append n44_l7_15 n44_l7_16))) (LevelN_append (LevelN_append n44_l7_17 (LevelN_append n44_l7_18 n44_l7_19)) (LevelN_append n44_l7_20 (LevelN_append n44_l7_21 n44_l7_22)))))
def n44_x7 := toC16 n44_d7
set_option maxHeartbeats 0 in
theorem n44_len7 : 1079 = n44_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n44_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1079) (nx := n44_x7) hs n44_cfg n44_l7 n44_len7 rfl
def n44_d8_0 := decStates xRoots6 wBank 9 48 [0x85b9407f00940b7,0x3800c25b9847f007,0x78a3fc2c7f00c2cb,0x461fe183f806185b,0x5c02252fc03c72df,0x25f83c4a5f8044a5,0x94bf0c094bf0909,0x1297e0d1297e09,0x7c00252dc16252fc,0x6671fc02672dce23,0x2fc06012dc06012f,0x25b810025b81002,0x3004bf2b004b7078,0x6550093e160096e1,0x2fc24012dcc4012d,0x24f84c025b84c02,0x3804b70800497080,0x61f0096e1f0097e2,0x2fc50012de1a012d,0x25b808025b80802,0xe40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_0 : LevelN true n44_T 8 n44_d8_0 := n44_g8 (decHints n44_P 3885 [0x81811141515141e1,0x1e1841df7110111,0x1dfdbf11421df110,0x130f1152f02fe1d3,0xacb0f1dac9e70afe,0x35b1137b153517b3,0x3954df7111b3115b,0x110c131131b1b111,0xe13311336e1004df,0x7371333e13311337,0x30f310c333133e73,0x20b4b0b30c3ac311,0xb4b4b1e0bd84df0b,0xb3df202f93df6b26,0x222c34df22202224,0x54df054df22934df,0xb2ae6b2ee0b4e6b7,0xe262b62b6332b2e6,0x27b22dc2e239b381,0xe27b7b1e2e84df52,0xb2bcfb225b25b5b1,0x1e2a54df5b3df221,0x804df22cb2e21b1b,0x1e22b662b9b90cf9,0x91e22b662b2e9339,0x1e299b9b992c33cb,0xcb1e262b62b6332b,0x224b23939250f2e2,0x1e24b4b1e2f84df5,0x1a3dffb226b26b6b,0xe2b54df6b3df2202,0x54df22534df22001,0x9b90cf9222854df1,0xb3e22e93392b662b,0x99c3f3391f92b662,0x62b6332b3e299b9b,0xd0f2e239391e262b,0x4515144000250f22,0x51df010118181114,0x11df111121df1113,0x1e14114e31df010d,0x4140101e10001000,0xe01e15e014141e01,0x1167b456517b400f,0x764df010115b65b,0x4010cb1160c11600,0xe0141414641e0141,0x616100fe02e16615,0xfb67b456597b47e0,0xdf0cb0fb9b5b65ba,0xcb1e016262616674,0x494ab4641e0a4a40,0xc9bacb9a669b5e09,0x4447e06cb69de0a2,0x504155585556c56c,0x555005455941df75,0xdf555c11df5559bf,0x188146c456c44f31,0xc46c45152e141114,0xc46c46c446c45446,0x5548181418454446,0xc455454474474744,0xb4155b55b5556c56,0xb1b5455c54df7551,0x55cb5550c5554441,0x446c45446c46c44b,0x6c46c46c46c446c4,0x8181818141845444,0x11e4747414144554,0xe5455446c6c5541e,0xb4bceb555b55b5b4,0x1b5455d54dfab551,0x555444152525551b,0xe454545452e45454,0x48eb898eb8eb4a82,0xe494ab4ab4ab4455,0x455441e549cbcb91,0x1851061df51141e8,0x1a41df71101e16c4,0xf111321df111001e,0x1836f931df11b11d,0x8188fbbe18881881,0x1811e81818181818,0x888fc88dc1181871,0x89b9b87877781e71,0x5b6b26b5b85b11bb,0x6c485161df5845b8,0x888dc288281183e0,0xbb8b558b088dc8dc,0x82f010fbbb10e5b8,0x54556b19b11c13e0,0xf15e080dc2e80054,0x81800f3f0109b192,0x261df5854488dc88,0x888dc88e06c48455,0xdc2e8455408088dc,0x9b125f1000a6f00,0x541e05545546bf3f,0x80008dc1e87e054,0x38fb1bb81813bbee,0x13c1e1b12df13c18,0x1c333c122173cdb7,0xbb5b5bbb8b558b11,0x124f01c11101db0,0xbdb1113c3c13c111,0xb816bb1a2f9b111d,0xdf1a4868fb2bbb82,0x11b001b001411182,0xb558b01a3ca3c122,0x1c10001bb5b5bbb8,0x111e060f0109b1,0xfaa41e01000103c1,0xdf0a1b0074aa094d,0x7bb12211b1b00e54,0xa334d87822bb2287,0xbb0058b58b0aaa01,0x12e0104da5bbb5b,0x41e09bdb1c9b3e01,0xb00a0f4aa194dfaa,0x371b1b00f54df0a1,0xbba0c3a3d8f1ca73,0xa8a8fb3bb838fb1c,0xaaa0058b58b0aaa0,0x2dbb5ba5bbbd8f1c,0x9b09b2e0a05bfb,0xc17e0e6f11c1dbdb,0xb5d11c1c294df1c1,0x31c12212b662b3b3,0x22bb228fb1cbb1c3,0x58b58b1c1c1181c8,0x60df1c3c1c3c5c5c,0x3b113b5bbb5bbb3,0x2f0e9b19b1b2f01c,0x84b0c6f1c01192fd,0x4b4b0b0b394df0b,0xe6b228fb1bb1e06b,0x1bb6b6b833fb8880,0xb6b5b0e6b5b6b5b1,0xb0b8b0b8b4e0b6b5,0xfb2e6b06bebeb0b8,0xb5b6b5bfbfb1e6b0,0x9ba2fd2f9b7e05b6,0x9b1c9b000f3f0100,0xf485494df584101c,0x8383898339b3e0a3,0x3bb5b35bfb9bb01e,0xb58b081e55b85bfb,0x8042f9b8880058,0xe05b85bbb5bfb9bb,0x9b1e09b009b11c15,0xb594df0b80b4b0b,0xbb5e06b06b4b4b1e,0xbb0e6b88fbbb88fb,0x6beb02fe0b8e6bfb,0x6b06b6bfb2e6b01e,0xf9b00fe01e6bfb3e,0x7b0f3f0035f9bb1,0x5b45b4447b01b01b,0x441b07b07b01b054,0x4054445444544424,0x4e04005e41e01e40,0x1e700fe08a8a8787,0x5141e15e041f0700,0x1101118181114151,0x5bf11001e1b41df7,0xfde1341dfb31df11,0x9e70afe1c1f3e165,0x1117b151517b11e9,0x4df7111b1115b15b,0x11cb2e11b1b1e106,0xb117e716fe1a14df,0x1911e9111c1f2e1c,0x429210c1f7fa8f3b,0xdf0ccf09b889b455,0xf91df0c3b93e07a1,0xc45540d1fcb93b0c,0xb51df0e9f0dc88d,0x29111df2d3f1191e,0x54011f0011a9f50f,0x75fe1f89b89b5554,0xd1f0964f67f95e0,0x1f190011f000f1f,0xb455450f91b0f74f,0x6f9000d9f009b889,0xf1f019f9b0ff9f8,0xc9b1e8dc9441e544,0x7e0c51df057f000d,0x545541e05454043f,0x803f9b823f95e05,0xdc113100043f01fe,0xb118bfb31e1bf1df,0x1bb5b5b15bfbbb18,0x1880da117f1dfdb1,0xdc46b32c9b130c31,0xb01dc6c415361df5,0xc211df2dc1110dcd,0xce01df088111dc28,0x1818dc111818110d,0x1adb1dc1188dc00f,0xf9b11b9f1d111edb,0xf02f8312ff0f3896,0x8dc8c11c9fdc1175,0xfdb1100f88dc1811,0x9b177f1d1c7fa1bc,0xceb486b12ff0f05f,0x6c4dc85eb461df5d,0xc901dfdc0adcdc8c,0x631df8c01e80adc8,0x8800f88dc808dc8c,0x8a8a1e8eb8eb8a8a,0x800f8800f1e8dc8c,0x833f9ba84f1da8dc,0xbb6f9b8f2f8a15fa,0x101e1010111803f9,0x1514132f11cb03fe,0x1710111818111415,0xfdbf110171f11011,0x9e70afe101e1d31d,0x18111e8ac64f1dac,0x1426b228e15b85b8,0x1dc2110211148525,0x2110211dc211dc20,0xe818181812e808dc,0xb7db72e818181811,0x189b9b8db87dba89,0x2df612b5e1952df2,0x293312110f2b1685,0xe0df122182242542,0x23b01271f220270b,0x661221e122112210,0xb0df3b2e21122112,0xf7154f76e1f42dff,0x941e290c10c3b195,0xf855f1dc241525,0x3b02e7fdc44f9b82,0x21110704f2b01df,0x7172e10950f2cbf9,0x3f919b1791919191,0x5c719b19196f9b15,0x1e907f97b5f3b797,0x18814554562df010,0x4f2de013313e0100,0x424241e054541e0d,0x7e083311e21e0545,0x4114dca11aa111e2,0xdb1000db00178871,0x445a5a446bdb09b1,0xaadcaaadca081e0,0x4e0a4a41e084845e,0xb1b06fe08a8a0008,0xb01e14114001b001,0x440101e11b000101,0x1011818111445151,0x1df111821df1110,0x142e0e31df01000a,0x1e15e014141e014,0x1c92df5c716100fe,0xb9b7a74774cb6717,0x1b1b00992df071,0xc45540697775c777,0xdf25c11705cdc88d,0x743e011704f29311,0x5c2e0dbdb79ba774,0xf06097775c7771e0,0xf91713f5c171e0c2,0xa5f009b7a7477476,0x40c2f09775c77000,0x9b8a8adc94459594,0x1e0a4a49e022f0dc,0x3f9ba94f95e09494,0x55407de022f4e0a3,0xb1b000701b078874,0xe06bf2ce01e70001,0x554455441e054546,0x88db686771e05454,0x4e034f71e08db8db,0x77fc0df6770002af,0x8874554027f007f6,0xec0df7000fcf00db,0x1e05454ce0dc0df7,0x8f2f8a7f1e05454,0x7b7b00e6c00049f0,0xc46c56c7b4047b44,0x52e14111418817b6,0x155585556c56c4b1,0x921df55504557504,0x1df55504ae0df555,0x46c46c40546c6cf3,0x46c46c46c446c454,0x4455481814184544,0x5554554544744747,0xc7b555151df2df51,0xdf71418b8b17b6c6,0x1911c144ab411cf2,0xe0df15518556c54b,0x25511df21e505706,0x6c46c50550441155,0x147481816c4546c4,0x4580f5149187f157,0x46c6c4551529f2e5,0xcf1ab41b4f741881,0xe56c56c4b80f591d,0x47e0dfeb1e500f81,0x41e501e40455ab50,0x56c3e46c6c456c40,0x48eb894a82e46c44,0x4544ab4494ab4455,0x812e456c46c441e5,0xc6c5152e14111418,0x6c2e46c6c456c456,0x85551546c45446c4,0x1555150415550455,0x4184046c6c550455,0x4744747445548181,0x5b01118118455454,0x5b85b181085b885b,0x188514851486bbe1,0xe11e818181818188,0xc21df11101117101,0xf931df110866f111,0x1818711810181136,0x781e71888fc88dc1,0x8b118b89b9b87877,0xb1e1983dfdc11bb1,0xfdb11bb5b5bbbfbb,0xf1c11880da11783d,0x54546b1cb911e63d,0x10dcdb01dc181811,0x11dc29611df2dc11,0x81810dcf01df0881,0x111edb1adb18dc18,0x1853f9118f0df6af,0xe1f06f815f0df1bf,0x911cf0dfdc118118,0x3fa126fdb11881dc,0xdf916f0df0f0df18,0x9486b5f0df1bffe0,0xa8dc8800f8859485,0xadcdc8c1e89898a8,0x901e80adc973fdc0,0x888a8a08dc9a31df,0xdf16fa3e8dc8c00f,0xa4f0dfa894f9a7f0,0x18823f92bf98a7f8,0xfb9e181888111e81,0x181812e851485148,0x1dc11101e11e818,0xc1110811dc111dc1,0xc81888181818108d,0xdb87dba89b7db78d,0x89b9b8]) (by decide +kernel)
def n44_d8_1 := decStates xRoots6 wBank 9 48 [0x3716004b316004bb,0x96e1b0096e06009,0x12fc54012fc2e0,0x24025f8d4025f88,0x25f8047f06804bf,0x5804bf00004bf088,0x6000093e1c0093e0,0x2dc30012dc8c012d,0x25b880025b8a802,0x6804b704804b71a8,0x4b708804b7008ee0,0x92e0b0096e0000,0xc012ec000125c38,0x61fdda3f81802598,0x41e032fc08032bdd,0x57848065f950064f,0xcaf1380cbf0980c,0x701976020195e1f0,0x436032fc0e032fdf,0x5f900065f8bc065f,0xc00cbf2300c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_1 : LevelN true n44_T 8 n44_d8_1 := n44_g8 (decHints n44_P 3686 [0x4df0105e1441e144,0x1113b3df11100076,0x43e014140102b3df,0xe17e014141144114,0xf111eaf11106fe09,0x44e0801df0100095,0xdf10351df01e1411,0x140801df08af1601,0x3f7e0ab4ab43e014,0x1411402fe01c7f18,0x7071714e011e01e,0x5744001070001414,0xdb014e074745744,0x1db1db81dc781770,0xf000051df00013e0,0xfcf2e0851df2e0a5,0x76f777031df777,0x81451e47e0e4f070,0x4454544400070018,0xe04445444b707171,0x454447e01e42e041,0x1df0043e08a8a445,0x4441e0e51df4e0d5,0xe1010ee19e054445,0x6e156f3e10c11101,0x181118ce15141514,0xf119e711017106e,0x1341dfb31df11017,0x1164df77e11e901e,0x110c3b1112b3df71,0x154541e13b1e13b1,0x7111859f3b11182e,0x1f3b201077707017,0x113b11170f920107,0x3b0119128f3b1191,0x1264df77e13b3b02,0xb13b133e13b3df71,0x84e154541e133cb3,0xb111777070177181,0x71f3b20103b1113,0x21df3b3170f3b201,0xb03b203b3b113b37,0x71418b8b17b6c6c7,0x933144ab411364df,0x6c44b39c513e5151,0x1818156c546c46c4,0x1d15770501474855,0x3445f522e5215191,0x740550554445caf5,0x464df071bdb7a747,0xc7373777001b1b00,0xdf5c71310c371715,0x75454747407031f3,0xe08dc8dcdbdb7dba,0xd7772af1e05c05c4,0x1bbf1d21715c7771,0xe0c4f03099f5c217,0xb16664df612b5e17,0x3df213b3312120f2,0x122154241221227f,0x266702012218221e,0x212e2170f2221121,0x17b41e6c7b403b20,0xf0101b0115b85b81,0x110001b1b1e0764d,0x46c44b20cb1110c1,0x6c6c446c2441e06c,0x81282115e06c46c4,0x71f21104fe081818,0xe0d4f0200070f211,0xb8b87b7b445457b4,0xdf13e0864df01088,0x4b27b7b44b191ce3,0xe4007b7b46c46c4b,0xe045541e80004001,0x40048f01091d5f17,0x1df4446c46c54244,0x14b554b404554001,0x4e0964df01016b6b,0xc24011054243b331,0x11082213af25426,0x1219e012822c5f21,0x6f224bf0d1f37e02,0x41df09b889b4554d,0xc33b93e0b64df0c,0x32191039e3df93b3,0x5454804df93b1312,0xb89b54540011df55,0xe08dc8dc02f06f89,0x10046f03091d1d99,0x9f9211d193f1d219,0x477411f1e011f003,0x1b000701b01e7,0x41b1b000201b01e7,0x7447644000700747,0x7db6a6775e074747,0xf67701fe0adbadb7,0xf02000b5f677431d,0x1061605e16e0e4,0x601e17b4b0013310,0x3e2133112e21206,0x3e2133112e212066,0x220603012002200,0x1e20002212221272,0x1418817b46c6c7b4,0xc44b221e14441411,0x46c456c6c1e46c46,0x855252154182e46c,0x1504520445548181,0x1552155447447474,0x4554046c6c520452,0xb000701b01e14114,0x41402071710001b1,0x4574452440007001,0xb81dc282775e0747,0x734f9e013e01db1d,0x200004f277bbf27,0x1d41df76e16e0e4f,0x334df421df3b8af7,0x3b52f11334df3b11,0x417172e1434df28f,0x1791919191594159,0xff51df81dc919b,0xf981ecffa0dfdc9b,0x19b19105f9b1fe0d,0x776f907e21df3b07,0xdf97811df3b7975c,0x50f9cbf909111dc0,0xe1919f9a11df9909,0x11601df71e41df76,0xbf3b334df3b1165f,0x4df721df3b334df5,0x1dcf11d17172e1d3,0x521df1509f4153b4,0xdf0f0df1db173b1,0xdcbf0df177f1d16f,0x7125f13b81dc3b81,0x7031df3b075c71d,0x3b7621df3b740f3b,0x41df1d3b111ec0df,0x3f3b03b3bf9f86f7,0x146c6c403b74f3b9,0xd1ab41f41df74188,0xaf5a21df2e515911,0x446c3e46c46c44bc,0x894a82e456c6c56c,0xb4455482e5eb58eb,0xab44ab504550494a,0x41e50441e51e4544,0x51df00db7a747740,0x1d175c771d770000,0xf0d21df5c17031df,0xd51df00a4a40c4,0xab445ab44ab4ab40,0xf1da7f0df16f5e05,0xdc1d8adcdf0dfa84,0x5e022f0022f7e08a,0x1251df76e1ee049f,0x3bcb3b13bcb1eaf7,0x2e1222a44df131df,0x42524187f11d1717,0x1db173b1d5f155af,0xf1b9f1d18f0df6af,0x2f13b81dc282dcaa,0x2bbf2075c71d719,0x3b7431df3b7a4f3b,0xb67f1d3b111fc0df,0x40274f3b93f203b3,0x351df00188146c6c,0x4f05bf1421df1000,0x46c41e06c46c44bd,0xfe08dc8dc5e06c,0x451df001e8444544,0xb48f091521df1000,0xe43e03e46c454444,0x441e01e86e041e01,0xebf02fe0445454,0x54b4400445454440,0xb16b86b8fb14b41e,0x3e0c64df068f000f,0xb30f1d34df3bc1f1,0x4541e05454434df3,0xdf44001048f0005,0xf4e0df5544526c8e,0x8f0f81bf1e008,0x1dfdcbaf00f3f01,0xf69f88dc282daf3,0xf00f1f046f05fe00,0xf50f293f2e11df7b,0x9b889b4554b7f4a,0x41df1d9000751df0,0x19046f0a11df91d7,0x5454cbf911d93f1d,0xebf005545541e0,0x2bf91e0554455440,0xb88dc91e08b6f9b8,0x4e043f06fe088dc9,0xdf00db7a7477443f,0x1df7621df7000851,0xa4a4000e4f0081,0xe0ab4ab4000e51df,0xe1ce0a15fa4f0df5,0xdf1801df0178f705,0x701e14b0028f1721,0x9e0df180f1caf101,0xf0db105e0df97f22,0xaf001df112f15f0d,0xc2f0c4f017f1227,0x228bff6f51f0e4f2,0x110001b000de11af,0x11164df111264df1,0xe1011002fe1964df,0x1e71e071110110d,0x111251df11170777,0x1078f68f110054f,0x5e10ccfc41df0,0xf68fd41df1e41df1,0xdf17172e1c64df78,0x701451df0b4f1f41,0x6f101bcf126f1db1,0x651df00af758f70a,0x751df0fcf07a51df,0x157b41e6c7b40d9f,0x415551b4555b55b5,0x47b447b2006c6c1b,0x6c44b22551555150,0xc46c46c4423e46c4,0x22141846c446c446,0x4741424455481818,0xf522421215447447,0x77b44554246c6c9a,0xb75b75b7777b4575,0xb1e0764df0701b0f,0xc777001b001b2e01,0x7007474020cb7770,0x275e074747424000,0x72704fe0adbadb72,0x1e85e0a61df02002,0xbcb85b8cb8c8ebeb,0x1dfae1df2c2ca8c5,0x1df2c9b2ca2c9b8f,0xb80c0c9b2c2c9bce,0xc2c85eb0b1df52ce,0xc8c291dfecacbcb8,0x8c8c082c8c2c8ca2,0xb8a8a889c889c808,0x82c8c8a8a1e8eb8e,0xa82c8acf88acf88c,0xdf88aa83bfae61df,0xccb803f75f1cff61,0x113c1cb9c1d12df0,0xba12dfd02dfcb73c,0xac1cb29211977cbc,0xf09b889b455433ac,0xcf0cb0c9900c391d,0xcb0c0ccbcb9c00c3,0xac64f171df9cb0c9,0x554b42df0cb0ac33,0x339000cb009b8894,0x1e05454cb05fe0cb,0x8339b1e054545454,0x1df1691e35e08339,0x8fcb2b9482df2b18,0xb3c113c4abab4168,0x1b1b00082df0f5f1,0x9b45540e5f001221,0x90c0c900018f9b88,0xb1e0d91df0c71df0,0x4e018f03bfd7faba,0x4001b01b1b2e0e5f,0x1b02c9baacb9499,0x7cb95c791b000cb,0x9baacb94595940cb,0xb0005c95c90cb02c,0xb4ab41e0a4a41e0c,0x500fe0a9ba9b5e0a,0x55cb594f2df59c55,0x8beb7b7b9c1e57b5,0xab2f2dfab9c4eb8b,0x81e59c44122174ab,0x959c54405ab0eb5,0xeb1e59c454ab5055,0x55459c455ababeb,0x45557b4047b47b7b,0x49cbab4eb8897bcb,0xeb8e5cb5cb9cb9ab,0x41e5455ab54881df,0xe45eb45540545550,0x8eb8eb4a82e45452,0x1e52e4ab4ab44554,0x85b85b5b09989984,0xbacb8c5b85bcb890,0xcb9883df363dfcbc,0xcbcb9663dfcb9cba,0x89c88598598cdcb9,0x1e8eb8eb8a8a89c8,0xb9491dfeca2ccb8c,0xb89cb908cb9cb9ac,0xfa2e88c88c8a8a0c,0x1df88aa8d7fab81d,0x44823fe1fd81dfc8,0x9b1eacb944ab9ab9,0xfcb79674df0cb02c,0xcb1e07cbcb91b3d,0xb94ab4ab41e0a4a4,0xb9a9ba9b5e0ab94a,0xbcb900fe0a2c9bac,0x4abab4000cb6e09c,0x2e0cb090002caacb,0xcb007b3df66cb1b,0x2c0abab5454099c0,0x902ccb89b89b09b,0x1dfcb00f5f08a1df,0xf091df1e0cb900ca,0xbce088f671dfa91d,0xba8b8ba7b447b00c,0x41b1b00d64df09c1,0x166144454554544,0x44540004004509c0,0xea1df40aa455400,0x454541e0fa1df9c0,0xc1009c4e05544554,0x3dfcb73c113c1cb9,0xfcb77cbcbf64df7b,0xcb9cd3df1192cd3d,0x454dd3dfcbacaccb,0x2ccb89b89bcb9c5,0xcb691df88f0991df,0x900c3cf00cbcb099,0xccbcbaca9f791df9,0xccb2ccb9ccb9ccba,0x2bcb6074df6cb2b2,0x3df229cbcb91b3df,0x333b3b1cd3dfcbcd,0xcb89b89bcb9c5454,0x5c081df0a91df02c,0xcb0d3f0a1df1e95c,0x3b333b0a8f0c00cb,0xc4eb8b8beb7b557b,0x122174ab6174df69,0x344159c225225159,0xbeb855eb2e549c45,0x9c5955440eab050e,0xd4abab4453405505,0x4df08a1df1b4d114,0xf77912211b1b0027,0x77891df22922a91d,0xab54540ea1df0300,0x1dfb81df89b89bab,0x95e018f018f000e6,0x32e090c0c]) (by decide +kernel)
def n44_d8_2 := decStates xRoots6 wBank 9 48 [0x7f0680cbf0480cbf,0xcbf0880cbf018,0x60b0193e0b0197e0,0x2dc12032bc6a032b,0x123f81c065d80006,0x62fc323f824325ff,0xfeef1fc1c3f8341,0x550217e160215fca,0x7c26042bc24042fc,0x5f98c085f840085,0x10bf0e010bf0c01,0xd0215e090215e00,0x7400042dc16042bc,0x6160797fcb1fd4e3,0x2fc2c0f2dc2c0f2b,0x1e5784c1e5f9541e,0x783cbf0803cbf098,0x6020797e4c0797e1,0x2fc2e0f2dd6c0f2f,0x1e3ff301e5fa4c1e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_2 : LevelN true n44_T 8 n44_d8_2 := n44_g8 (decHints n44_P 3780 [0xcb1b1caa1c4abab4,0x73371b1b00474df0,0x54ab4ab409c032e0,0xe089b89ba0cacb54,0x5c0c5ccb0090cb91,0xe0871df0c0c591df,0x1c1cb9c13e00c032,0xb6574df6cb2b1c11,0xb12292cb1920f2bc,0x9c336f3df0ccb3b3,0x89b89b0ccb5454cb,0x9cb281df00c05c5c,0xccb67f2a1df9990c,0xb40a8f0c03b333b0,0x5b85b8fb97b41e57,0x674df0cb01b0fb9b,0xcb292cb191b1b1e0,0x541e054540cb1e01,0x9b89b5e055455454,0x900fe082c9b8cb98,0x57b000cb6e09cbcb,0x9088b8b87b7b4454,0x90e3df11e0774df0,0x5455457b7b409001,0x800040044007b7b4,0xdf0e91df5e045548,0x44400904554005a1,0xbfb4b554b4044455,0x74df0aa1df0fb6b6,0x220a1dfc1f191e08,0xed3df1791df229,0xf3cf229220c11903,0xf555454004df404d,0x5459c981df40e91d,0x89b89b581df681df,0x130dff61dfc81df,0x1df89b82ce81df9b,0xdf2a1df99e0acf38,0x1e0f1f0d1f009171,0xc90ccbb91df9003,0x4554d1f02cf371df,0x1e0974df0909b889,0x99055000dd3df339,0x8909b9b09b954540,0xf011f9cf038e089b,0xb2e96e090c0c9043,0x339cb09cbcb09b99,0x9c09b91c97b3e0cb,0x9cb939c399c33909,0x92c339b09b2c0933,0x5f030933990c33cb,0x5e39030cb900c30e,0xeb8897b4557b4000,0x49c99c9ab499cab4,0x5452e4545459c544,0xb58eb8eb4a82e41e,0x54ab4ab445541e5e,0x41e541e51e4ab545,0x8fcb4abab4045504,0xa1df01b0d8f2caad,0xf5c5c7cb1b1b000c,0xa4a400c1e07691d,0x4ab4ab4000fa1df0,0xa5ca2c5e05ab45ab,0xcb7e0a2c2da2c2c,0x4b49e05c2d2d5c3e,0xb6b86b8fb94b41e5,0x74df0da1df000fb9,0xa1dfc1f909cf7e0b,0x54f44df3a1df2924,0x1df005545541e054,0xdf545a81df40005a,0xf9b8d81df91e0781,0xf9b000130df0081c,0xfe0481df89b8f81d,0xdf1a1df90009cf01,0x571df471df94a1,0x99c9cb99c9cb9f1f,0x2c9bcb92c9bcb,0xbcb9074dfcbcb91b,0x74dfcb9000f64dfc,0x9c99c99c99b99c99,0xb0990cb999c999c9,0x92c9b2c9b2c9b2c9,0xf09b9b092c9b9bcb,0xdf771df9a1df191d,0xdf1e0ca1dfcb9a71,0x9cbcb90b61dfba1,0x57fe9fda1dfaa1df,0x1e57b40cb0cb9000,0xb4555b55b5eb57b4,0x52525151b4ab5551,0x54555047b47b5055,0x454454545452e454,0xeb898eb8eb4a8454,0x94ab4ab4ab445548,0x5441e5499c9c91e4,0xdaa1c4abab45459c,0xb1b00474df02d1b2,0x1b1b01b00073371,0x1dfab4ab402d031e,0xa2da9b1df0c7b,0xe5c4b1df1e02d02d,0xe0cb1df035c2d2d0,0x40000c030000c031,0xfb72f7b45ab5ab7b,0xdf01b0fb2d5ba5ba,0x5c1b1e0674df0eb1,0x1b00012d25c22d1,0xdf00a4a400c0001b,0x4ab4ab4ab4000fb1,0xdfa5ca5b1df5e0ab,0x3b1df0ca8b1df6b1,0xc0c5cab1df02fe0a,0xe0db1df0bb1df005,0x11c131f3b10000c3,0x3b6c74df63b2b3b1,0xcb2e271f23b20f2b,0xf2221f22023b3b33,0xac1df0c8c1df5c1d,0x20c2663b223bfd22,0x20c23b2221c1df1e,0xf53b7b21f3e23b33,0x5b3bfbe3f7b3b5f4,0xdf3b1b3bfb3b5bfd,0xf3bd74df8b3df3d1,0xf3b1b1bbc1df3bc0,0x8f03b2f8f2220074,0xf22203b10c0c3b0a,0xb5c5c3b21ffdfd21,0xc21f3c1df2221f3,0x1ffc1df3b4c1df0c,0x6c1df3b5c5c3b3b2,0xc9c1df7c1dffd22,0xc6ffd3bfd0c1df0c,0x5c3b5c3b3b223b3b,0x1df3b3b0d1df3b3b,0xdf20c2dc1dfb8f2c,0xb7cf1d1df223b1c1,0xba8f0c0c3b2274f3,0x1137b153517b30c3,0xc13113716115b35b,0x3224dfdf3df11030,0x113311662e100111,0x133113311663e133,0xe36767633763362e,0x530c3cc311c8f311,0x55751b5155b55b3e,0x2e5050c551551b5,0x513311332e102fe5,0x1e31e5733713311e,0xb2c132c2c31137e5,0x33313db34d3cbcb9,0x2c13139c39b39b31,0xdf2c32c9b5b35b5b,0x9b30c0c3db2c3be1,0xc119c19b2c30f1df,0xb3f11331db1ad119,0xf1332c119b19b9b1,0x33112c9bb3f19bb3,0xdf319bdb8d1df9b1,0x2df33003396f19d1,0x4355534003fb3366,0x8303332230360834,0x38b388b0033362df,0xb3a3a3fbbb30e5b3,0x8832c3330c3336b6,0x8382e3a388381e38,0xb2b3682df2b3c163,0x411282df13c4161f,0xdf23c11b661b13c1,0x3cc72df02e12e72,0x33bb5b5bbb8b118b,0x1df82c9b130c31e1,0x313c1e13c1e181ee,0xdf1dd1df11dbdb3a,0xa7c2c7c1ea3bfcd1,0xa9bec1ba0dcb9b2c,0xf9ba7db9b4d79b1b,0xba7c7caa2c9b492d,0xb0d0c0d9b5ba5ba9,0xbadb2c9bde1df2c9,0xaa9caa2c9b1f1df9,0xc9b5ea7ca7c3ea0d,0xaa2ca0daa0da9ba2,0x1dfed1df2eadbadb,0xdf88c003a33fdbfd,0x555eb4008fb83fc2,0x876671b661b89448,0x8b00887a2df88c08,0xfbbb80e5b8bb8b88,0x1df1832f1df388a8,0x1e82c9b830c3889e,0x9baa2e1df2e8988c,0x1e1df8a88aa3e1df,0x5eb488f2f8db889b,0x8c0030aa08944855,0x221008fb831e3df8,0xb88b88b880880881,0x9815bfb8bb5b85bb,0x88dc188aaa8aa3e8,0x88311332c9b830c3,0x7433694dfab34883,0x1b33e74df631bdb3,0x223733733222331b,0x37e3df033733223,0x3eb8b38bdbaddb4d,0x335b35b35bfb3bb3,0xbdb331333a4ddb31,0xc333db2e32e1dfd,0xe61df33db382c333,0xc1baec44a5ab57c4,0x6671b1ba6f74df6e,0xaa324dfaec0887,0xafb63414df6ec003,0xecaeca8ba8b1ea00,0xaaa5bbb5bbbaaa88,0xa8d1dffe1df888a8,0xa3aaa313115fadba,0xf0b34baa32ca9b0c,0x6b34b4b0b0b794d,0xf33223223fb33036,0xfef3df306b6b9d3d,0x3223fb330033424d,0xe0b6b0bfe3df3322,0xdf30b8b0b8b0b8b1,0xe6b32e6bfb36b7e1,0x6b5b6b5bfb36bfb1,0xed1df3dd1df33a5b,0x4f1df3334e1df33a,0x2ff0f3839d1df333,0x330c333f61df1e31,0xce8fa30c7c33132c,0xda30cec1b30d0ce,0x335b31b37333731b,0xc3924dfec35b1b5b,0xe8faaa0daae8faa0,0xea7c33a7c33a0daa,0x30cec0da33d8fec5,0xd8fa0daa0d5ba35b,0xa0da0c0d0ddb33aa,0x1df330c333e1dfaa,0xa384fdb3f1df3aad,0xc1c333b1df0c0c3,0xdb34d35d0c3c0c13,0x35b31310c330c313,0x5d10c30c35b0c5b3,0x11331db1ad115d11,0x13c13c5d15d11c33,0x30c3c5d133360df1,0xf3c5d13c0c5b135b,0xc30c3db13311360d,0xfdbfe1dfdb0e1df0,0x4f1df310c2c31e1d,0xc1df0c0c30c3b9f1,0x853894df50ceb330,0x9b3dfec3cd0c8c0c,0xc830c8c02e3a0c3,0xdf85b05b335b3030,0xb338a8a88cd88e30,0x2f8c8a8aeb332e8e,0xc842f8cd88cd8334,0xf33a0c5b835b30c8,0xf9b30c3a8aa8cd1d,0x6f02f5f1df386e1d,0xc9bbd1df330c333b,0x4df0bfb0b4b0b0c2,0x6bfb6b4b4b1e0b99,0x6b0afb3ab3dffb03,0x4dfe44dffbfb030e,0x323fb300fb8fb365,0xb1e6b0b6b244df32,0x6bfb2e6b8e1dfee0,0x3a1e6bfb6b6bfb6e,0xaa8fd1df9b33f1df,0x5f1df385e1df33a8,0x3f36f1df3331cf9b,0x45bc5412fdcf0f3c,0xfb8fb8fb8fb1e0bc,0xbde0545454545e08,0x9e0cb9f1dfaf1dfc,0xb4447b41b41b47b4,0x47b47b41b4a45b45,0x404544144424441b,0xa33a733708fe402e,0x2df237e41e300fe4,0x32b3631313131376,0x2121293552df3222,0x27272802df122112,0x1221ac2e02df2322,0x1221133112211331,0xb21212221326332b,0x313862df2123cb33,0x32122b3631131131,0x62b1e17e279e2131,0x22b662b1e11e22b6,0xe262b62b1e21e11e,0x31313962dfcb0c31,0x2df0c32227373131,0xb2cb12129290c375,0x2df9211372cb2cb9,0x93317172e19cb251,0xb19133919b179191,0x3997cf1df7933719,0x3834554b62df2339,0x1203ac0222303601,0x232f227272121212,0xfcb713e236312323,0xb661b9b7a7477420,0x77107392df066771,0xc771221333c113c1,0x671edb1e7accbdda,0xdf1df966777370c3,0xe720f77cccb0ccc7,0xdf2e71b7661b7db6,0xdb6db67676777592,0xcc65c662626670c6,0x77663e76677662e7,0x6767671e61edb766,0xd2dfac7003677fbf,0x8c88745540071730,0x71b1b769a2df671b,0x113c177107ac0667,0x72f02df2ac17ac3c,0xdf3d61e7cb33ac11,0xc7966777ac767ff1,0x17b557b5d1c1777a,0xf41c111417418b8b,0xdf11c2e133419f2d,0x1cac1112211e7602,0x911177313111accb,0xac1003cb1c1202df,0xb557b001113523df,0x3b111017018b8b17,0x1ac0011003dfac10,0x12012df2ac11e72e,0x711ac4e1cb33ac11,0xc18b118b1ac91117,0xa1db1bb5b5bbb5d3,0x181b63df85d1c111,0x11122173cdb7333e,0xdbdb1331ac3c8d3c,0x8bcb1c1902df9111,0x35a3df3c10038b55,0xdb0bb5b5bbb00111,0xc1e101ac03b11101,0x12df23c173cdb713,0x3c3e11c333c11121,0x13131ac9111dbdb1,0xb137b11313131313,0x11338e136d3df13c,0x333e13311337e133,0xdf31cb133e737371,0x8c45543939311712,0xac0c990cccc08c88,0x10acac03b3b6f3df,0xfac3c1ac13cac19c,0x1ccccac7cc719f1d,0x3b921ac1312dfac2,0xacac333cb0eac93b,0x1110170188145543,0x3ac003004dfac13b,0x2fac2191115e7be1,0xcb3ac111ac121113,0x1137b153517b2e32,0xb113711b3115b35b,0x3004df1032221131,0x27e13311226e1011,0x737371223e133112,0x1132f21cb1e2133e,0x3cb3ac2]) (by decide +kernel)
def n44_d8_3 := decStates xRoots6 wBank 9 48 [0x3f0883cbf0a83cbf,0x795e000797e1c079,0xf2dc1a0f2bc120,0x780feaa1dd543f80,0x50bf2b150bf558fe,0x22a17e282a17e162,0xffcd1fc2e542fc0,0x516e000517e0a,0x158bfe70fee61fc,0x61c2b17e092b17e1,0x1fc00562dc16562f,0x20162fc24162ff9e,0x69302c5f89c2c5f8,0xbf01058af12058b,0xb15e1b0b17e3a0b,0x6e162fcc6162fc2e,0x62fc2c3f8242c5fb,0x2c5f8442c5f8982,0x6858b705858bf0e,0x880b17a000b16e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_3 : LevelN true n44_T 8 n44_d8_3 := n44_g8 (decHints n44_P 3495 [0xc16d3df117176e1,0x79e10ac1ac113113,0xf21e1faf10c1115e,0xcb2ac33211132ffa,0x18b8b17b557b333,0xf104df105d111017,0x535514430011524d,0x1e1ac1ac1e174415,0x1211612df91113e7,0x8874554113cb3cb2,0x7cc066771b661bec,0x7163514df670030,0x76613c13c7171770,0x7cf1df667ac7ac77,0x73cb3cc2121777cc,0x36016b6b34b554b7,0x3404df02256f230,0x221211221de3df23,0x2df211221402df21,0x22763122112122b0,0x322322211213e237,0x1b3db73773737321,0x3231b37731b77376,0xe73a24df731b1b73,0x3e73377337776764,0x62edb33db7337766,0xf1df676770c76633,0x12df370c2332373f,0x13131335c3cc3779,0xb2122122b3631131,0x5e22b662b2e13137,0x21e15e22b662b1e1,0x2e214e262b62b76e,0x6b1fb34b153514b3,0xf3bb3df703fb16b3,0x44dffaf0322207c8,0xdf212df30ac30f3f,0x2df3317172e1f34,0x702df1ac1612df12,0xdb17502df302df22,0x1a2f1ac133902df1,0x2df122c02dfa02df,0xfdf1df3912df3710,0x2df227ac7cc7fb,0xcb22cb33171df3ac,0x8117b41e57b41113,0x1b2e01b0115b85b,0x4b000cb111211100,0x4455441e054541e0,0x81188115e0545455,0x2df11102fe081818,0x8145549e0cb111c1,0xcb1c12df11e018,0x54541e054540004b,0x57b3de082c8cb5e0,0x3115b35b1137b11e,0xb27b2131b113711b,0x13504df105222137,0x5152215151515105,0x513311222e13e535,0x7757737371221511,0x11022df252232235,0x7b753577b359c352,0x771b3fb75b35b773,0x2131b21b2131b713,0xe70773604df70322,0x3db7227e73377228,0x4e7373772272edb3,0x2df27223223222df,0x3302030c3cc27732,0x5b38b388b2230301,0x33222332b363bb5b,0x303a083455483331,0x833383383303803e,0x9b3131393d62df33,0x52df33222332b363,0xc338833455493334,0x901e3033b0422df8,0xb888b933393e3903,0x80e53df8c80bb08,0x5b5b35bfbbb31bb8,0x82e43df28878a8bb,0x33885454889b811,0x8a808809339880aa,0xb888b89b3e833833,0x8a8bb5b5bbbcd988,0x188c73df763df88a,0x8545488cd98563df,0x80888d3390aa0338,0x891e891caa833808,0x3373bd39b3131393,0x3322d3df2332e3df,0x308339545493331,0x3392e309301e3939,0xb4447b404047b493,0x441b2e41b4845b45,0xb47b404544144424,0x8338833808fe4047,0x351c7b39e41e3de4,0xc5b35b7dfb37b6d5,0xc3eb3df0c1b3fb1,0xc302000c2131bcc,0xc13004df0c032221,0xf6dc40df6d7d6d0a,0x36d6cf226dcc6d4c,0xccac6d242df6d1c3,0x331c7d221c7d1c7d,0xdf22cc7d1c7dac7d,0x822df0c30c3cc622,0x223220c3acccccac,0xb7fd6f642df2ac0c,0x554b32cf0c0c3ac2,0xf230360fb6b6b34b,0x2256f2300200232,0xf226dcb2303404df,0xdf22632df26d032d,0x22932df432df2232,0xf27d22d32df21c7d,0xc63722df22ccd22d,0x1e232223b22df22c,0x1df32221af4af2ac,0x2df4b32d6f3e2337,0x6b7dfb34b6d53583,0x32df03fbb32df6b3,0x2220cc8cf3fb3dff,0x30f3f44df442df03,0x7d6d534df5cf30ac,0x6d142df6dc40df6d,0x2df6d132df336dcc,0xf22732df6dac6d54,0x2df7dcc532df332d,0xdac7d33a32df7d52,0xe32dfc32df7d35f7,0x42df3cce22df7d22,0xccaca22df922df37,0x3acc22df22ccaccc,0xf33571df471df0bf,0xfb7f4af2d0f2225c,0xb1e27b222527b21a,0xf22bcfb225b25b5,0x222704df20272e21,0x1e22b662b9b7db70,0xe22b662b97979337,0x299b9b992c33cb91,0x7e262b62b6332b1e,0x5b1e25223939204f,0xb21b2bceb225b25b,0x22520212e21b222a,0xb662b5e51e25e502,0x2b1e21e513391e22,0x21e5255e21e5633,0x8645540062621660,0x860969b6661b661b,0xb5b68b688b0066db,0xb3361662221e6bb5,0x68666a1e68662b69,0x361b7343ab4db866,0x3232db333db2e31b,0xdb603db013323213,0xbb3ec3a33eb8b38b,0x3369b3633365b35b,0x5c385c333db32323,0x6661b661b7645543,0x20066dba60db6db,0xb68ba60062621660,0x6865b65bbb6866a8,0x62b363a2626dba4e,0x3030c3df09b34554,0x232133232039b03e,0x833eb8b38beb3133,0x2b9b35b35bbb38c3,0xb1e38323239b3633,0xb26b4b2e0b4b0b39,0x22202221c3df2026,0x202e24df222e34df,0x26b6b754df054df2,0x6b5b1e6b5b6b0202,0x2ae6b2ee0b1e6b5b,0x332b6b5b6b6b5b6b,0x239b381e262b62b6,0x1b41b1b447b4212e,0x445b45b5b1e47b44,0x41b47b47b41b4bca,0xe404cb4440c44424,0x133a1e29e42ce402,0x20f627e41e200fe4,0x572df12211224214,0x6023b012221b261b,0x626222b62b62b62b,0x1112122b62b62b33,0xd2df660021213e26,0x6886645540062622,0xa2df661b3a2df8c6,0xdf96076661b1b66a,0x9b616169600668a2,0x336352df662221e6,0x6966696669b92b69,0x7b5d1207f9666966,0xe2df120e8b227b25,0x20f2df412224274d,0x31212b662b1e1224,0x22216691652df193,0x212122212113b1,0x97b009292723df99,0xc90e8b997b7b9555,0x113b9093b0ff2df8,0x19990099103df990,0x19222912b662b9b1,0xb999b119339052df,0x229991919b991913,0x225b2c229c2229c2,0xe2940df222453df2,0xdf222953df222cb2,0x22b662b9b99c9753,0xe22b662b2e93391e,0x299b9b992c33cb91,0x3e262b62b6332b1e,0x9913939244f1e2cb,0x19115b15b5bcb991,0xdfcb9cb9b5b15bcb,0x995dcb4cdbcb9463,0xc1191919cb9773df,0x192e1db1ad19c119,0xc11db94d92ccb9b9,0x9b19b1e91cb19cb4,0xf914c4c119b192e1,0x1252df4c19db152d,0x4dfdb22729c2953f,0x263e2453df2c22b8,0xb63b23b2772221b6,0xccb2b662b2b662b2,0x32b1e262b62b1e22,0x3b2cb22262b62b63,0xe8b667b7b655567b,0x4df661b553dfad60,0x525564421b1b6608,0x7db065c016664462,0x166775c6662b6661,0x3762267672e6adad,0x279e27671e676763,0xb662b1e14e27b12e,0xb662b1e11e213312,0x32b1e11e21133112,0x3121262b62b1e263,0x288224254211e231,0x3df120270653df12,0x62b7e1029012227f,0xe2933170f216662b,0x2288224254212212,0x9222023b0753df8c,0x91222900292804df,0x2b62b9b919b11e91,0x2291e270f92e2666,0x43ab499229331292,0x1b853df1c330da33,0x35c073371e31b36,0x1339b3cb9c3319c6,0xc32322e369363336,0x527b235c395c3335,0x25b25b5b1e27b222,0xb22210f21b2bcfb2,0x222804df20212e21,0x3311e22b662b1e10,0xb91e22b662b91919,0x2b1e219b1912c33c,0xe2cb3e262b62b633,0xb2292923939270f1,0x2953df9b22c84df9,0xe292b44df223b23b,0x199b991919909293,0x2922262b62b6619b,0x13999270f93e2922,0x90e8b997b557b223,0x3c3df0a53df140df,0x9624df990115d909,0xc449252559442009,0x19b19b3f1e919195,0x212199919162b62b,0x66a8664554113939,0x6661b661bb53dfec,0x20066724df3b607,0xb6006262714df660,0x8d1df152df3b6613,0x6cf1df4e6961663b,0xb36392626b5f3b66,0xf9b33cd833455462,0x1e3034c3df0c53d,0x9331932e3df33039,0x2e36332b93133939,0x91e39320c3323239,0x4df227b222cbde23,0xb662b9b91c9222b4,0xb662b1e91e293392,0xb9b91e290c33cb92,0x62b62b1e26332b99,0x1c1df1e239392cb2,0x6b1e24b222524b22,0x2d53dffb226b26b,0x256f2202225c3df2,0x1e2854df154df220,0xb9650df9004e2020,0x3e22e93392b662b9,0xdf33252df92b662b,0x32b3e299b9b999d1,0x239391e262b62b63,0xeb28b2270f220c3e,0xdf222bc2c228b222,0xdf22212e2a222b84,0x2b662b1e18222c84,0xb662b919193311e2,0x9b1912c33cb91e22,0x262b62b6332b1e21,0x3939255f1e2cb3e]) (by decide +kernel)
def n44_d8_4 := decStates xRoots6 wBank 9 48 [0x122d2fdce3ff407f,0x52fc50552fc5a3f8,0x7a23f85caa5f808a,0x522fc16782fcf03f,0x117fd41ffa63f85f,0x6622fc00622fc1a6,0x2fde23f800c45b82,0x245f808245f87c24,0x2848bf2f848bf448,0x6430917e0d0917e3,0x2fc00122fc22122f,0x245d800245b82c24,0x789c265ff547f0c0,0x4af5884cbf0104ca,0x997e600997e1709,0x1e132fc1a132fc8c,0x7800265f844265fa,0x4b70584caf0584cb,0x6b0fe09099760009,0x188fe0d1897f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_4 : LevelN true n44_T 8 n44_d8_4 := n44_g8 (decHints n44_P 3433 [0x85b8fb97b41e57b4,0x111b2e01b0fb9b5b,0xe054548e011292cb,0x815e055455454541,0xfe082c9b8cb981,0x2527b29e0911cb11,0x225b25b5b1e27b22,0x2226c3df21b2bcfb,0xf202127b27b3e21b,0x652b51510222904d,0xb662b2e535152e25,0x1e25eb1513391e22,0x29c1e252b656332b,0x343ab45935245f2e,0x61b153df1c330da3,0x1337330e1b1e31b3,0x52df33710f6035c0,0xdb33062df3e52dfc,0xc1e365c36333663,0x5c3335c30c332323,0x7b222527b235c33b,0xbcfb225b25b5b1e2,0xb4e21b22210f21b2,0x4df2021221b21b1,0xdf62bad7db70222a,0xf3371e210f2b6262,0x62b3b7162df7b52d,0xf52dfd52df1e22b6,0xe6fdb3bdbad1df33,0xf2b6332b10f2e23b,0xc3e2a52df62b610,0x3871df33b299f2e2,0x5b2226b6b28b288b,0x6b6b27272bb5b5b2,0x22885454829b29b2,0x6608809331280660,0x888b822288338222,0x806a3df980bb08b,0x8a8bb5b5bbbfbbb8,0x88f63df9886b6b8a,0x6603388545488cb9,0xa833808808812210,0x12121288818894ca,0xf22de3df32727212,0x8331545412323256,0x2201302223636030,0x47b404047b411e23,0xb2e41b4845b45b44,0x4cb4440c4444b441,0xe208fe4047b47b40,0xb27e41e2de483381,0x5b25b2227b222527,0xb2228c3df21b2fb2,0x4df202120203e21,0x2b9b9f30df902228,0x62b2e93391e22b66,0xdf33462df91e22b6,0x32b1e299b9b99bd1,0x2e20c1e262b62b63,0xb38345543939239f,0x300333039c3df09,0x3939933993133039,0x32393336332b9393,0x1313391e3930c332,0x3a14df3373731313,0x5411e32133256f23,0x2e3731030833154,0xb3e533114e311330,0xc555444755155b55,0x824df55504cb5550,0x5452e45454005455,0x2e16614662e45454,0xe464646141644554,0xe5455441e5461611,0x55bceb555b55b5b4,0xe501e415252555ab,0x5452e45eb4554041,0xa976674662e45454,0x4cb6464644554aeb,0x441e5467671e46ab,0x26662b616db641e5,0x26226fb66db33662,0xb8b68b3b6db6a662,0xfb6bb3c3c666166e,0xb61b5cdb5b65b65b,0x5c6061db2e69b661,0x660e6b04b0b0b4b0,0xa336a66226226fb,0xba66226226fb661e,0x60b8b0b8b0b8b1e0,0xb03e6bfb61e6b07c,0xe05b6b5b6b5bfb66,0x6006db69b01b01b1,0x54601c669b000db0,0x42f9aa339b080045,0xa3afb961e0a0c3a3,0x80a8ba8b2eafb36,0x5bbb5bbb00aaa9b0,0x61610001b01b00,0xb2e0b4b0b9b1e09b,0xfb6aafb61e6b06b4,0x6ba62626fb65e0aa,0xae6b06b7cee0b1e,0x69bde01e6bfb6b6b,0x6517b6db00522df6,0x16115b65b1167b15,0x6b04df106cb1e167,0x67e16611662e1011,0x767671e66e166116,0x961138f616161676,0x16923dfab2b5561e,0x8b8b17b557b552b1,0xb41ab4911c144711,0x661b372df1ab3e1a,0x110abab04412211b,0xabab1ab141414ab4,0xdf3c2b1bb68b118b,0x5bbbfbbb2b1168a3,0x73df1c1e1db1bb5b,0x1481c63df8cb9110,0x2211b661b13c1114,0x3c1103cd72df0111,0x772df11dbdb1a111,0x12b12b1d7f672df1,0x1162b2b0c2e2b12b,0x2b4142b12b11162b,0x2b21b61b112b112b,0xb3b0661b221b661e,0x2b12b12b110e2b02,0xb1361162b2b332b1,0x142b42b12b1cb0e2,0xb6632b32b12b2b1e,0xb21b21b2b2b61b21,0x7b557b03b2b06612,0x169331443318b8b1,0xab49c92b556552b1,0x4341e1ab1ab41441,0x441ab212161b61b3,0x2b62b60abab0abab,0x62b33626222b62b6,0x1e14242b62b610f2,0x21261b21b2226122,0x1412b403b202112e,0x2b12b11e02b2b12b,0x142b412e0106000,0x1b1e02b012b2b11,0x1b0001b102b0001b,0x2b2b2dc71df001b0,0x18b8b17b447b602d,0x41e091ee3df10001,0x41e0444546542b44,0x1b01b00104114000,0xb404abab44124000,0x1e022b6b6b64b554,0x212414244e02b336,0xdf211221172df214,0x1b00220012122972,0x10200212101b0,0x5420622df22b72df,0x933900039b889b45,0x2b1360c32b1961e0,0xab4ab4abab7c3df9,0x13c13ccd1df672df,0x1210001b01b1e030,0xb4b4e5f1e0e5f002,0xb66b2bfb64b45652,0xdf2b38f6020fb2b6,0xe02c3df2bc8f6044,0xe0ab4ab41e014148,0x272dfab42472df41,0x1dd1df1772df1e0,0xf122a72df872df1e,0xdf2e01b001b6e0ab,0x2b6100722df22f72,0xb3e1b2b62b62b161,0x1e10062b002b3367,0x315e2011013315e2,0x2201e20e1b011013,0x18f3002201e2012,0x65b2b167b41e57b4,0xb47b21b622212b5b,0xab2b16ab2b161b47,0x4454540416ab2b04,0xe454541542145445,0x2441142e12214662,0x421211e464646242,0xc5564abab4411ab2,0x7b557cb76823df79,0x179c7c8b8b7c7b55,0x7a7664abab444122,0x979c7441b661b7c,0xc7cab764646607ab,0xaabab7ab77749c47,0xba5ba5b5b1b99a99,0xdcb9b5ba5b0da91,0xbcb9863dfcb90dcb,0x9a9aacb9873df9ad,0x7ca7c2ea9caa0daa,0xcbec1ba0dcb9b1ea,0x9a7db94d791b0da9,0x9ba9b2eacb9692df,0xf82df2eadbadb3ea,0x61676a94fdb092df,0xcb66611e62663c61,0x76677464cc65c676,0xb1b6661b661bdbdb,0x672e607601b77661,0xb676765c5c766677,0x61b71b767cb69b69,0x69676262cb661b72,0x663e7663e7662e79,0x99b9b976677db2e7,0x67672e671b7761b7,0x92df61e7792df2e7,0x32c6db6769c66772,0x62b61666226cb663,0xba669bab4643b65c,0x6363661b61b662cc,0x61b1b65c666cb966,0x7b5c5c05c601b776,0x226337c8b8b67b55,0x4441662262261666,0x7c766767646446ab,0x6644343461b61b7c,0xab07606776677676,0x26331c616169c6ab,0x643b65c67662b662,0x3636a669b0ccbab4,0x7675c2e69661b61b,0xaa9499405c605c5c,0xb062e05c95c9099b,0xa9ba99b994941e0c,0x5c901b01b1e090,0xb0001bcb09006767,0x8ba7b447b6001b01,0x3e0194e3df109a8b,0x41e0444546549444,0x1b00904aa4aa000,0x994004764007701b,0xfb6b6b64b554b404,0xf6622622638f6603,0x26226cb663e0ea3d,0xc64ab464cb3df662,0xa669bc82df6ab469,0x62c69bed1dff82df,0x1b01b0032e00d6a6,0xfdf1df66292df960,0xb692e0c2f06006fb,0x55460822df60c66c,0x6e0dd339039b8894,0xba9a9ba994949494,0x901b01b000c300a9,0xb090067670090c5c,0xa42f945959491e0c,0x5c95c900c042f9ba,0xab4ab41e0a4a46e0,0xa9ba9b1e094941e0,0xb6e0a2c9ba2c91e0,0x970c5c794e01b001,0xb64b456594b4cb00,0x92df0fb9b6b66baf,0xf62626a82df69e0a,0x94941e0a4a4db3d,0x82dfab46e82df41e,0x1df9ba092df91e0d,0xa66192df9b1e0afd,0xf9ee0a92df00063f,0xa22df922df66892d,0x9b69cb69c96c2f00,0x9007b3e1b63369b6,0x399c3399b91c9006,0xd339b09901c33993,0x1c339b90c33cb90,0x2e30c33cb309b9b,0xe1b022f5ca92df3,0x7b402d300cb90c30,0xb5b65ba7c67b41e5,0xb616262616555aba,0x6ab9041b47b47b91,0x54544544545404ab,0x76674662e4545454,0xc6464644aa4a7ca9,0xab6467671e46ab49,0x62b64ab9ab944ab7,0x2b3363e22b62b62b,0x2df2272b62b61b26,0x3322db22dd0cddf9,0x3b7273b2e20c4e26,0x7b2b5652b7b623b2,0x22fb2b5b65b2bfb6,0xc2b1b61b61e21b62,0xc04df2b061b2b160,0x62bad7db702bc0f6,0xe92df70c772272b6,0x72b662b3b71a2df7,0xdf0cdb0a2dfdd722,0x263bb2fdb3bdb0e1,0x62b60c2b0c62b61e,0x2a2df2727727762b,0x3b281df0c3b2a4f7]) (by decide +kernel)
def n44_d8_5 := decStates xRoots6 wBank 9 48 [0x3f01040bf14040bf,0x1760d0817e17081,0x6af1fc12102ec301,0xd16e000d17e1a1f,0x7e0b3597e6b1fc00,0x63fa887f490ee921,0x3a5a8003a5ef5,0x18272fbb03f9487f,0x7a2c4e5f9744e5f9,0x4bf0689cbf0489cb,0x1396e0b1397e0013,0xc272f836272f800,0x72fc441f2f7b23f9,0x3e5fa283e5f9d83,0x687cbf0487cbf0c,0x5e0b0f97e000f97e,0x72f8001f2dc161f2,0x49a3f8249a5f8d43,0x4c2fcd83f834d85f,0x34985f85c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_5 : LevelN true n44_T 8 n44_d8_5 := n44_g8 (decHints n44_P 3293 [0xa3df780bb08b888b,0x65bfbbb61bb80807,0xf43df28878bb5b5b,0x5454889b89b81182,0xb76ba2df671b6688,0x660880979b7881b1,0x8879b77888c88668,0xbb08b888b7878887,0xfbbb80809a3df980,0x63df88a8bb5b5bbb,0x88263df188d73df9,0x45488cb988173df9,0xa6ca2df691b89885,0x8808808876671b1b,0xa6a2df9aa5a2df89,0x8db8894a2df8a88a,0x799b119177188a7f,0x1170303e3df39010,0x933911723d3df291,0xf761b88c87545477,0xdf967761b71bea2d,0x790661e79767da2,0x6b43df6777976796,0xdf662221e61c6161,0x20226060cb336ca3,0xf54542b60b3df660,0x668668c1e1df4a2d,0xb61bfa2df661b3b6,0xdf3b4e6963b1e61,0x2c1df3b6600667fc,0x74e01be0c43df000,0xa4a40e1b1e0764df,0xe0ab4ab474647464,0xfa5a2df766776671,0x67670e1b1e0a2e1d,0xfa2df67034f072e0,0xdf5e072e06222df7,0x4df4e0cb02fe0d43,0x4a4a40e1b674df47,0x1e0ab4649494ab46,0xdf9ba6a2df9a669b,0x2df91e0a669ba3e1,0x2df666ff1df3d6da,0x2af2e0a52df66fa,0x4b1df8e00e1b049f,0x45b4447b2e07b000,0x414442444040845b,0x7b01b0ab444ab44,0xe40004001e41b07b,0x2df3e02e86685e05,0x7676e05b2df2e04b,0x67b45652b7b47e06,0x20fb2b5b65b2bfb,0x60c2bcb61b5e01b0,0xa41b2e01b0cb2b0c,0xab4ab474241e0a4,0xe1dfa0c2df72275e,0xe09c2df3e024e0a4,0x2e0f6f072e027276,0xe022b6b6b64b554b,0xab4241b3e02b336a,0xb2df2ab42db2df24,0xf22c2dfa22fb2dfb,0x2009b2df2a224c2d,0x2df000222e031e02,0x51f02002002df26c,0xb22df227c2df000,0xfb64b45652b4b472,0xf6020fb2b6b66b2b,0xb8cf6144df2ba82d,0x1e0a4a48e0fa3df2,0x2eb2df41e0ab4ab4,0x1c2df1e0cb2dfab4,0xf3c2df1e0a5e1dfa,0xdf00ab2dfa225c2d,0x28c2df4e029e0ac2,0xb4f6f51f00c22df2,0xb65bafb67b456597,0x626261600c0fb9b5,0xb2e01b01b2e01b01,0x494ab4641e0a4a41,0xabc2df9a669b5e09,0xcc2df3e0a6e1df9b,0x7e060c696e00c2e0,0xdd339039b8894554,0xa99b99494991bbe0,0xc33e00c3003a9b,0xb491e090060c692e,0x15b85b8117b41e57,0xc1110001b2e01b01,0xb0004b05b0cb1110,0x554455441e054545,0x1881188115e05454,0x4d2df11102fe0818,0x188145549e02c111,0x4b002c13d2df11e0,0xe054541e05454000,0x1517b1de08fb8fb5,0xb1115b15b1117b15,0x2115b1e11b111711,0x1d04df1015b5b1e1,0x7e76e1bc12fe1011,0xb1116d2df11cb4e1,0x7b41e57b48dcb8dc,0x1b0fbfb5b85b8fb9,0x11c2921c191b2e0,0x1e054545b2e05b1e,0x8fb5e05545545454,0xfe08fbfb8fb98fb,0xafe6b9e091c1c90,0xb8b0b8b03fe0bbc2,0x2dd2df20b0b8b0e0,0xb62b6332babf2e2a,0x2df29b2df2e2a262,0x2281e2102df222fd,0x381df382e217f69f,0x2d22df2e20e2df23,0xe0bf93df02fe6b21,0x63fa2e2dfaed2dfe,0x2df8ab2df22a8aa8,0xf221e2df8481df3e,0x7b117f00f69fe22d,0xb15bcb1297b15959,0xdf1c1b7bcfbcbfb5,0x921c5b11b7cb9ac3,0x9e04df9091115b12,0x71719c119c1109cb,0xe1fb1791919192e1,0x191cbfbfbcb1fb92,0x2df7971c717711fb,0xe2df19111c11977e,0x4e52e966f19e2df8,0x51b5bc1555b55b5b,0x505cb551551b5557,0xe11e59e102fe502e,0x5547e51e11e51e71,0x543e8b2455913df5,0xb542e541e50e7b45,0x242554454ab441e8,0x74de8b0e7b545455,0xb13b11e4ab4ab414,0xc9c555455441e543,0x9c55515757515150,0x515551527b57b4e5,0x227b477418b8b11e,0x512e51e14554557b,0xb9c59c3e51575751,0x7b27b55355512e5c,0x174748b18b111555,0x3345541e527b27b1,0x337441b661b7c7a7,0x3df75350c37575cb,0xdf6707ab0943df84,0x757b57b3434763f2,0xc4748b7c8b0e7cab,0x7ab212177ab79c79,0xe1224abab4abab44,0x21cb331212b662b1,0x221663b1af3df19c,0xb111213b157b27b2,0x112e211274248b28,0x6b0b4b243c1df242,0xf5350e4b05600b6b,0xe4b5444054b0643d,0x4b7b4b7b50e4b220,0xee2df22e0b524b7b,0x2414248b0b8b0b8b,0x9c44415242212174,0xeb5855526c6cf22,0xe5055095354405ab,0xab5a43df91e50c31,0xb57ba3f7b1e53454,0xab8beb8b0eeb5557,0x45212155ab4ab4ab,0xe0b4b24b9c54449c,0xab5040b0b6b0b6b0,0xf555344df5550455,0x4404554b4b04743d,0xb7b4b59e4b53e4b4,0xae0b54b7b4b4b7b4,0x4ab4ab41e0bfe2df,0x21f2df4554ab422e,0xb43e8b16c5032df2,0x545251b41b545551,0x41e541e50e7b1b1b,0x6747640e7b02fe8b,0x4545446743f2df64,0x4454545452442544,0xb455441e54616154,0xe8b5e54e7b1e51e8,0xb1e56332b16e202f,0xe51e253e255e20e7,0x4eb55b55b5552221,0x41b27b57b455757b,0x4cb5550c5557b41b,0x4745445454041e50,0x5444545454524224,0x541eb1eb12214714,0x1211e47474142445,0xb0e8b45544555242,0xab555ab5558b58b5,0xa23df555b23df555,0xe8b58b8b5e50e8b,0x58e8b1e51e8b5eeb,0xe59abab91eab4e8b,0x11e521ae591c1c91,0x5557575a23df1551,0xb17b557b1e511e51,0xb11c7b55417418b8,0x5e59112e51545547,0xb565b23dfeb555d1,0xb2e5151151221e52,0x8beb31e57b57b55e,0x559955ab4ab48beb,0xb335545547b11c7b,0xc23df7cab1db1aba,0x2ab57512211b661b,0xb0abab0447772252,0xb7343457b57b777a,0x44ab71114148b7c8,0xbab47ab4971c77ab,0xf7caba0daabab33a,0x1bcb6961b1b9d23d,0xcab0abab02e47337,0xc57b57b3434abab7,0x72e94948b7c8b0e7,0x44ababb52df11c17,0x1c1c334abab4abab,0x62be23df1c1c15d1,0xbcb1c3b3e12212b6,0xc57b57b31311c1c3,0xf41c48b9b8b9b1c1,0xf2df9991cb91e92d,0x1df1c4cb1c1187fa,0xb50e6b0b0b4b544c,0x5221e50560f23df0,0x5504b4b833df1522,0xf443df5225221e50,0xb4b4b53e4b0b343d,0xe0b554b7b4b7b4b7,0xb8b0b8b2c7f2df2,0xf9ab4ab4ab4ab48b,0xf51459202dfaf2d,0x516c1c91c9554448,0xb0033dfeb55cd81e,0x440550441c53505a,0x957b57b345554954,0x94ab48beb8b98eb8,0x1c15591c1c994ab4,0x7e595444cb594591,0xe5455ab54133dfeb,0x5eb4551e40455041,0x57b457b2e45452e4,0x8945548eb8eb4a84,0x94ab2e4ab4ab48eb,0xbcb5591c1c941e54,0x6b0b6b6b1e0b4b54,0x5ab504233df0b50b,0x55041e5040e4b045,0xb4b4b543df52525,0xdfae0b59e4b57e4b,0xb2e494ab41e0b8f2,0x9bf2df941e54ab4a,0x52e8b80f6c5132df,0xb04fe8b1e54e7b6e,0x51e35e59339ab33a,0xcaaab337e50e7b7e,0x71bcb6ab61b1bab7,0xb07b4441b1bab733,0xef2df6ab7cab0aba,0x7ca0f34535433ab6,0x1cab1c4ab4a7ca0e,0xbc52df71c777abab,0x54abab4abab44aba,0xab57b4eb55b55b3e,0x7b5152525557b455,0x41e5047b41b41b5,0x544ab45445eb4554,0x4aa2e45a0f455454,0x44554aebaeb7eba7,0x71c71e4ab4ab4747,0x1c2241e5441e549c,0x31c1e22b662b1c11,0xc3b31f1c3b7b2113,0xb3b3e213322661c1,0xf92df2271220e1c3,0x1df25215af2e21c2,0xeb55b55b5551e25c,0xe27b51b555ab51b5,0x57b5550c57b57b51,0x5ab2e5eb1e502e50,0xeb174e50c2e51e25,0x211e51eb1eb12211,0x521211e5ab7ab712,0x1e72e191e525552,0x91e10305e3df3901,0xe1933911124d3df2,0x8b111911157b57b1,0x19091117710708b1,0xc113b5d3b1911910,0x13b2223b12b662b1,0xb03b0cb333b533df,0x1c33df3b3b020223,0x57b3b7b3b3b5d5d1,0x5d5d3b13b153b57b,0x913b03b08b3b8b8c,0x3b3b0113b3b9991]) (by decide +kernel)
def n44_d8_6 := decStates xRoots6 wBank 9 48 [0xa5b8000a5f8147f,0x30000a5f0147e000,0x61c5fc387f00014b,0x4a1dc943f8887d05,0x84beed0fe761fc,0x47f868fe001096c0,0x5d1ffba3ff707fed,0x7f807fef8ffde1fc,0x412282fcb23ff847,0x5f870505f834505f,0x20b7058a0bf000a0,0x731808bf120fa001,0x17e090117e180117,0x22fc38022fc1a02,0x24045782c045f800,0x705808af06808af0,0x17e093497e000116,0x82fc1ab62fc1a86,0x105b800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_6 : LevelN true n44_T 8 n44_d8_6 := n44_g8 (decHints n44_P 3734 [0xb5b0b5b0e0b4b24b,0x4b1b455ab51b40b0,0x557b4b4b041e4b7b,0x4b4b7b4bcb5550c5,0xe4b0b0e4b7b4b6c5,0xe4b50e4b50e4b0b0,0xe4b50e4b51e4b22,0x4de0b50e4b50e4b5,0x21211e4ab4ab4142,0xb4b245544554b4b4,0x43e4b05600b6b6b0,0x4ba33df5350e4b00,0xb4b0b4b7b0e4b54b,0xe4b221e4b54b54b0,0xb54b54b54b54b521,0xdf22e0b0e4b221e4,0xb424ab4242e0b603,0x2422302df2803dfa,0xdf22903df44497f5,0x6b0e0b4b24b25232,0x455ab5040b0b6b0b,0x33df555444df5550,0xe4b0b5e4b551e4bb,0xe4b50e4b50e4b0b0,0xe4b50e4b50e4b50,0xdfae0b0e4b22e4b5,0x2e4ab4ab41e0b703,0xf22a03df4554ab42,0xeb0b0b597f55332d,0x4b2b13df25ab5ab5,0x55303df5713df54b,0xb03df0b7c0bab4b5,0xe1df0bd03df0b20b,0xdf22ab0beb0b50b7,0x82dfab813dfab172,0x2df2413df5abab5c,0x8f3aff13df25240,0xb55581dfa13df52,0x4b1e2522b565eb0b,0xe4b555403df5354b,0xc03df20b60b2b7b1,0xbe03df0b0b220b0b,0x13df20beb0b50b30,0xb0b220b0b213df20,0x2df2e2ab2dd2df20,0x2ab252b656332b27,0x222513df2bb2df2e,0x4e0df2251e2502df,0x5681df352e25e0df,0xf2432df2e2613df2,0xab5ab5eb0b0b523a,0xb555503df5d13df5,0xf03df0b7c0bab1e4,0xbeb0b50b8e1df0b,0xf0b20b313df113df,0x2dfabe13dfabed2d,0xb2df22ab5abab5d8,0x3df5781df023df5c,0x8f4e0df532df22c1,0xb55b55b3e55e0df0,0x25551b455ab51b4e,0xb47b404057b51525,0xe45eb45547b41e57,0x450c45545545a3f2,0x98eb8eb4a8445454,0xb4ab4ab445548eb8,0x1e5491c1c91e494a,0x5ab0eb5855545544,0x50400405551c5350,0x55531e59957b4405,0x8eb89eb90c345554,0x91c1c95594ab49ab,0x8bbc8b8b95444945,0xfbebfbeb7cebab0e,0xde8b5ebeb51e8beb,0xab372dfabc23dfab,0xb5abab5cbabd23df,0xdf5cb602dfe23dfc,0xdf6e0df233dff23,0xcb133df033df557e,0x7b41e6c7b45881df,0x101b0115b85b811,0x10001b1b1e0184df,0x4b07b0cb1110c11,0xc441e06c46c47b00,0x6c46c46c6c446c6,0xe08181881188115e,0xdf111533df11102f,0x188146c6c49e0052,0x433df1000633df00,0x6c40004b00623df1,0xf5e06c46c41e06c4,0xb1de08640df8640d,0x15b15b1117b11e57,0xb15551b111711b11,0xf04df1057b111217,0x1551515151510511,0x151159e12e515155,0x15cb2e157751e71e,0xb45cb1c5511833df,0x5b85b8fb97b41e57,0x284df0cb01b0fb9b,0xcb292cb191b1b1e0,0x42c547b2e07b1e01,0x55455454541e059c,0xc9b8cb989b89b5e0,0x9e09cbcb900fe082,0xfe0b913df20afe4b,0xe0b8b0bd33df204,0x2df24422448b0b8b,0xdf244223e4643447,0x2df222f33df2db2,0xdf8e0df22424227,0x29c24981df33e49e,0x2fe4b26c2632df2e,0xbe33dfae0bf13df0,0x4e82df4143df41e0,0xf243df4eb2df422e,0x32df22043df4a81d,0xc6c9e0df6c8e0df7,0x6c3e46c6c456c456,0x5446c46c456c446c,0xb4555b55b51546c4,0x6c006c6c1b415551,0x55155515047b447b,0x1847b46c6c4b57b4,0x4144554818181814,0x6c5541e11e474741,0xeb4554555455446c,0x545cb455459c2e45,0x5b55b5eb54545445,0x5151b4ab5551b455,0x4047b47b50555252,0xb8eb4a847b41e57b,0xb4ab445548eb898e,0x499c9c91e494ab4a,0x13e514e5455441e5,0x555b55b513e515e5,0x57b5151b515551b5,0x57b515257b5557b,0x1e71e11e59e102e5,0x45440007e51e11e5,0x43e044453e43e044,0xb2e01b0545b45b44,0x44547b4544424441,0xe83e07b07b0007b4,0x7b19e091c1c9de05,0x151515151257b155,0x5b1fb93e51551515,0xc3dfcb1b7fb9b5b1,0x1292cb7b11b7cb9c,0x5cb9114df901e57b,0x2c9b1cb92e17c170,0x597cb717715eb151,0x43df5911cb1157ab,0x9955ae0df1743df6,0x551e255ab5e52225,0x5555b55b5eb8e5cb,0x1e27b51b5ab5551b,0x5557b57b5cb57b5,0xb1912211eb1702e5,0xe597ab712211e51e,0x1e525552521211,0x3e04e42443e01e40,0x2e01b0545b45b444,0x4447b4444b47b41b,0x3e07b07b00054445,0x7e02121de02e8228,0x5144145445454555,0x55b5151e45454554,0xb57b415257b4555b,0x1555151b47b47b51,0x2b14114041e50455,0xb1412b445542e12b,0x542b12b11e474742,0x445454555455441e,0x5545cb454544ab45,0xb4555b55b5eb51e4,0x52525157b4ab5557,0x5041b47b47b51b55,0xba97eba74aa4041e,0x49cab474744554ae,0x41e54979c71e49ab,0xe43e01e400041e54,0xb0545b45b4443e05,0x44544424447b2e07,0x7b07b01b0544454,0xc43df3e05e81e01b,0x43df76e0d43df2e0,0xb78b2e74747e097b,0x3732e71b661b3378,0x713bb0c3717bb1c7,0x6075f3df0ae2df1c,0xbbd8f3ec3ec733a6,0xfcfc5bfb3bb5b35b,0x121779b79b79b777,0x1c82c1c777053df2,0x8b28b123e185b1df,0x13111212b662b221,0x1bf3df1b3f211c13,0x60df31311222663b,0x13b5b2225b25bbb3,0xdf282112e2127227,0x8b78b1e7545426c1,0xf3df7881b661b667,0x700bb07a07e2df70,0x86600716bb814df6,0xb5bfbabbaaeca866,0x77a78887875ba5bb,0xb4b77a9b1ca21217,0xb0b8b2e0b6b0b4b0,0x6b2b03df20b8b0b8,0x8e2df3310e6b0660,0x20e6b66b828016b0,0xbfb26b6b3b36b6b2,0x22712215b6b5b6b5,0x29b2221128221217,0xbeb9b1c5454211c2,0xc3df033eb8beb8be,0x9b9b093398809bd,0x99b13bb0c39b19bb,0x38c83389bcdbe2df,0xfb9bbbfcfc42f38c,0xc79b1c5b9b5bbb5b,0x89b89b21210e9b71,0x4b0e0b4b0b9b9b88,0xdf00fe0b2e6b0b0b,0xc3df70bb6b26bc03,0x4dffbfbbb07fbbbe,0xbb9e2dffbfbbb64,0xe6b88808fbbb6b6b,0xbfb6b6bfb2e6bfb1,0xb5b6b6b5b6bfb2e6,0x87a89b7053df75b6,0x9b89b9b8fb2df227,0x9cbcfb111932df22,0x940df9c553df9cfb,0xb9c9ccbde2df229c,0xbff2df9ca53df9cc,0xcfbbc22fbbcfbbcf,0xdfbcfbbcfbcbfbb,0x853dfcb572df2294,0x53df940dfcb940df,0xdf2cb3a2df940dfb,0xfd53df2653df2802,0xbc53dfcb2e7fbe0d,0xb88b885454422dfc,0xdf8900bb0aa08988,0x81221008fb8bb6e3,0x9885bbb5bbb08808,0x988dc188aaa8aa88,0x811188cb988473df,0xdbad4ddbab4ab42e,0x1b661b33eb8beb8b,0x22bb224d77bb1221,0xb04d8e3df01177db,0x11a1a13315bbb5bb,0x4c4caa5a2df0edb1,0x73df1c4c9dbe73df,0xdbd63df8cb94cdb6,0xb4ab4b81dfa63df8,0xbeb8b7ca7ca1e1ca,0xa73371b661b33eb8,0xa0c3ec3a01c8d02e,0xcb90da9a5bbb5bbb,0xf11c1cbdb1cdb1e9,0xcaaa16ff73dfd52d,0x1c186b1df1c8acb1,0xbeb8b1c11c10e1c1,0xe12212b662b33eb8,0xc33c313b1c8d3b3,0xbdb1cdb5bbb5bbb1,0x9cb94c191dda1cac,0xb1ccb116af083df9,0x545487c1df1c81cc,0x661baeca8ba8b1ea,0xbb0aa08876671b,0xafb6bb914df6ec,0xaaa5bbb5bbb8eca8,0xa152df573df888a8,0x1d63df14f0dfadba,0xacba9a73dfa1c1ea,0x2e0b6b0b4b0b4baa,0x3df0b8b0b8b0b8b,0x1bb06606b3d03dfe,0x2df1fb22bb22fbfb,0xb0fb214df06b6b6d,0x2dffb22bb220efbb,0x6b6b33e6b4e2df5e,0xfa5b6b5b6b5bfbfb,0xf273df772dfae73d,0xc2dfad63dfaf82d,0x2df483df083df4c9,0x1bf181252df94c90,0x1df973df8885f0df,0xb4c9b73df4c1c9c8,0xb9898995454111cc,0xd339098d03398b98,0xc38c31e80990888,0xca9a1ca5bbb5bbb8,0x911c19991c1c99a1,0xca7ca99888cb9989,0xae8faae8faa0daa7,0xa7ca7ca7ca7ca0da,0xaecec1ba0d0cec1e,0xc1ea7dbec4d7ec1b,0xec2ead8fecb24dfe,0xea5baec5baecaeca,0xa0dacb0d0ddbadb2,0x673df1cdb6a2dfaa,0x3dfaf52dfe52dfdb,0xaa7f0dfdb383df27,0xb1df7b1dfa73df1c,0x5d115d113c11c1a8,0xd11c14c2e1db1ad1,0x3c4d3c0c0c3c5d15,0xdf3c2e14c4c11db,0xe13c13c360df3c36,0x3c13c5b14c5b13c2,0x673df4cdb14c4c11,0x573dfdb0a2dfdd4c,0x4c1cbcb4c4a2dfdb,0x3df4c8f0df1483df,0xdf8c1dfb73df4c37,0x8cd885985984c9c1,0xeb8eb8a8a8e30df8,0xfeca0c0c8c9892e8,0x2f942f9a42f9fc3d,0x8c8a8a8880899084,0xa5b88c5b892e88c8,0xa8aa8672dfaa63df,0xf8bc2df9aa73df1c,0x82bf06f583df973d,0x462df91cb73df1c9,0xb4b0e0b4b0bcbcb9,0x3df00fe0b2e6b0b0,0x3dffb0bb6bfb6bf0,0x90bb0e6b0afbbb0d,0xbfbbb08fbbb454df,0x5e6b6e2dffb2bb2f,0x3dfa1e6bfb4e6bfb,0xa8092df9a383dff7,0x981c2dfa183dfa8a,0x3df98d81df9583df,0xa32df91f9683df28,0xab4ab45f0dfdc1bf,0x661b337ca7ca1e1c,0xba1b0d1cec73371b,0x6601c8d05baaa1b1,0xb3bb0d3a0c3ec3ec,0x3cdbdb2e9ba9baaf,0xdfa83df062df3c1c,0xb1df1ca2c1caadf0,0x21c2210e1c11c1a9,0x5d1c3c1e22b662b2,0xb1c8d3b5b2111313,0x3e20c33c33c22663,0xe29b2dd22ec3b3b1,0x12ac1df28c21aaf2,0xb1c3b58b58b3b11c,0xdf13b2223b12b662,0x23b03b01c333b4d2,0xb11cd2df3b3b0202,0xb5bfb3bbb3c3c3b3,0x3b013b3b15b3b5bb,0x113b3b9991913b0,0xb0b0b4b0b4b03b3b,0x6b2013df28e0b6b6,0xb0e6b0023e6b0660,0xe6b16b6bad2df33f,0xbfb26b6b66b2b5b0,0x6b36bfb0e6b221e6,0xe6b222e6bfb6b3b,0x2c2df22a872df22a,0xfbaf2822a02df29b,0xb211c229b222001d,0xb6b0b0b4b0e0b4b0,0x113df00fe0b2e6b0,0xb1d3dffb0bb6b26b,0x744dffbfbbb0afbb,0xb1e6bbd2dffbfbbb,0xbfb0e6bfb3e6bfbb,0xb0e6bfb0e6bfb0e6,0x1e6b23e6bfb0e6bf,0x22a8aa89bac83dfa,0xf229b89b9b83c2df,0x1dfdcbafc32d]) (by decide +kernel)
def n44_d8_7 := decStates xRoots6 wBank 9 48 [0x105a800105e8207d,0x38f47f05f88bf000,0xfee41fd623f8f47,0x223f81c7f030feb5,0x7448feb21fd1a3f9,0x1ffc83ff8c7f1d0f,0x7e0d0d97fe61ffca,0x32dc161b2fc001b2,0x17e5a1fd223f8003,0x171fc1a172fc1217,0x7c38172fc22172fc,0x65f8002e5f8e02e5,0x5caf0485caf0585,0xb96e0d0b96e0d,0x7f9c7f3b8ee771fc,0x4128e2fe043fc047,0x6327c1a632fd1c3f,0x5e3f800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_7 : LevelN true n44_T 8 n44_d8_7 := n44_g8 (decHints n44_P 3835 [0xbf83df0bfb0bbc0b,0xf0bee2df0b20bfc0,0xb593df0b2c0b393d,0xbc2fbfcfbbcfbfc0,0xcfbbcfbbcfb6b6b2,0xfc972df22fc6bfbb,0x22c1efc2cfc493df,0x5ff93df2fc2b02df,0xfc2c893dffc2dafc,0xb60bfb0bd83df0b,0x2df20b0b220b0b2b,0xdf0b7f2df0b30bfe,0x33df20b0b3b0b693,0xdf2603df20b0b22d,0xb1e2fb22b662b213,0xdf3b8d2df33fb6b6,0xe2fc25b1e6bfb793,0x2b62b6332ba72df2,0x3df24c2df2e2fc26,0x2fc1e2c02df22229,0xf33b2e27af301df2,0xd32df2e22c23e81d,0xfb0be83df0b2c5f2,0x3df0bfc0b093df0b,0xd93df0b8f2df0ba9,0xdf0b2e33df0bfc0b,0xb193dffb313df703,0xd2dffbb93dffbfcf,0xfc1e6bfbe93dffb9,0x2efc192dffcc93df,0xdf0a3dffc5c2df22,0x32df22993dffcf81,0x54547afdaf301dfe,0x39098d03398981e9,0x99080080cd998d3,0x90c38c39cd9b5b88,0xca91c8fb3bb0c389,0x88898993c1c1e9a1,0x557b4557b4545499,0x5454554455441e0,0x11e05b8165b6111e,0x1b2e081818816861,0x1b1e0764df010,0x4b01b0cb6110c611,0xf611be011e01b000,0x49e0352df611ca3d,0xe054541e05454545,0xdf8263df1e081811,0x1000da3df3e089e1,0x4b001d2df1ba3df,0x61517b6567b2e1ce,0x5b1165b68e166116,0x6761b66e16611661,0xb611261b11161b61,0x7660611314df6011,0x6161167676767166,0xddcc611ea3df61cb,0x7b4557b45454cccb,0x55455454541e055,0x5b8fb9b5b8fb91e,0x2c9b8cb989b89b1e,0x674df0cb01b2e08,0xe01cb292cb191b1e,0x5e0cb4e01b2e01b1,0x1e084849e09cbcb9,0x848464587b4567b4,0x5b0005b1e085e084,0x54df0083e02e8668,0x26166e0f54df2e0e,0xb0860c886cb88626,0x6db6db1b05b05b01,0x40010700014147e0,0x4741464577b4567b,0x65b67700db014e07,0x1db1db16615b1fb,0xdf00012e071e013e,0x1bae0992df000464,0xcb6770c677001b00,0x47e061611b2e01b0,0x9c0d64df000a4a,0xab4645ab7b4567b4,0x2c061f4e0ab4ab4,0x2c5bafb65b6fb2c0,0x1df2ca363dfcba66,0x274df000cb3e0aae,0x474df000082df000,0x162626165e0cb000,0x2e01b0001b01b000,0xea7e06d02df6cb1b,0xa57c7b6567baa662,0x6fb2ea7ca7ca7c66,0xbafb65b6fbfbafb6,0xafbafb0da66bcfb5,0xf66fbfb6abca0daa,0x60da0c6a60d6e74d,0x6261660daf74df6a,0x1b65bec5b61ba162,0xb06e0fec414df60a,0xdfdbab3df6a6db6d,0xdf2c9b3df0ca6901,0x67b1776762e1a291,0x7171711661577b65,0xfb65b67711616771,0x1db1db1db16615b1,0xc671666161161db,0x6169a2df67677677,0xb677261b7161b61b,0x1610677514df6071,0xf0ccc671bb3df616,0xb2b662b1e1cc391d,0xe122152b7b6567b2,0x65b612b2b16612b6,0x62227e122115b2b1,0x62b62b62b62b61e2,0xcb2b1b65b25b21b6,0xf2b1602b160c2b16,0x11c3df2121210614,0x2b1e1a2c0c3dfa21,0x52b7b1597b2b2b17,0x2b9191919112b2b1,0xfb9b5b1fb2b2b9b1,0x9b1cb912b2b15b2b,0xf2b1b2b19b1912c,0xfcb2e2b22b1b2b1,0xb2b92b3b2bcb92b1,0x2b1111b2b22b22b1,0xb1109cb2b614df90,0xdf12c3df2b12b112,0x2bad7db71e92ba01,0x7b2b10f2b6084df6,0x79c7722752b7b656,0xb662b3b73c3df7cb,0x75b2bfb65b6fb2b2,0xdf2cdb463dfcb722,0x2223b2cdb3bdbbe1,0xbcb62b6cb2b61e26,0x1b6aa2df62b610f2,0xb2b1b6cb2b1b61e2,0x2f2b714df602b161,0x5c3df2727727706e,0xcb4c3df3b2b01df7,0x57b454454454543b,0xe454545454557b42,0x15b17c65b6774662,0x5554a1417c17c166,0x5444546464164614,0xc6777b41b41b67b6,0x10477ab604cb6770,0x4abab4471ab64616,0xb454454457c4ab54,0x54545454557b4557,0x7c65b6abab4662e4,0xaa4a7ca7c76675ba,0xcb646ab464645554,0xab16262616544454,0xab6047b41b41b67b,0x4ab7ab646767040e,0x7b41b47b7e41eab4,0x15b4145b03fe41b4,0x7b47b41b2e42e166,0x45be414447b441b4,0x102e404cb4440c44,0x41b47b5e4a9e4616,0xb4a45b03fe41b47b,0x47b41b2e41ea1e75,0xe4cb4e47b441b47b,0x702e404544144428,0x662b66617db7e41e,0x775c5657b57b67b6,0x72e68b68b0ead166,0x661b61b484df661b,0x4225464633762267,0x172e676676756542,0x4b01e4b0b05c606,0xb7b4b7b4b0553e4b,0xb6b0b6b0b554b7b4,0xb8b0b8bf83df62e0,0x884df6004b4b8b0,0xb584df601b00061e,0x4551e4221e401b01,0x4221e407041e0545,0x706006767551e,0x40045604cf669c,0x55447b47b0044540,0x384df408ba8baaa4,0xc01b1e0784df1c00,0x545401b01b684df1,0x551e41e055445544,0x9c00616100551e4,0xb06e4b0b4b4b9c1e,0xb55e4b03e4b04b4,0xdf6e0b6b0e0b6b4e,0x4df000e4b1e0b093,0x444000a84df8e098,0x40041f044e054445,0x6bc3df1e05444244,0x76762e1700142df6,0x11661577b6567b17,0x771fb66777171717,0xb1fb16615b1265b6,0x71666161161a1a1f,0xba2df676772c6767,0xc6775b61b61b65b6,0x77814df607cb6770,0x671ec3df61616106,0x6e8f63ea2cdc3dfa,0x6a57c7b6567ba0da,0x66fb2ea7ca7ca7c6,0x5bafb65b6fbfbafb,0xfb62eafbafba66fb,0xdacb6a60da1e6fb,0x16262616ca2df6a6,0x60a5b61ba1b65bec,0xb6db0679fec914df,0xa673fdb0d3df6a6d,0x7a491dfcbfc3df8d,0x3377331733774347,0xb31b1339bdb33db7,0x3e39737cb3633761,0x2323371e3073010f,0xb1df393cb35c3373,0x211331122113313a,0x2113311221133112,0x6332b12216332b12,0x1762df2322237227,0xb2321212e2132313,0x7b6e12b8f293cb33,0xe13311221517b353,0x33112215b1135b38,0x1221111b3731b3e1,0x3012221133e73737,0x213cb220311a14df,0xb17393921156f212,0xb18b191911157b57,0x91113e710701e18,0x1443551553441019,0x7113939212119119,0x9b8ec87717154547,0x97776661b61b19b1,0x6300107bd0667797,0xd3df6003161124df,0x9392121777bd7675,0x1133113311331773,0xf337337731331133,0x33311311333712d,0x3213356f323114e3,0x122154b54b31321e,0x36b1413df2122121,0x121222c2112216b,0xf237227631221603,0x2b62df2301302232,0x322322211211e232,0x8339933193545421,0x9337939030133939,0xe3d62df3309301e3,0x1e39321330c32392,0x377337776762e739,0xb33777663e733773,0xb72edb33db73377d,0x77cb76633661b331,0x10f73773da2df676,0x233233377c24df37,0x35c35c3778d3df37,0x2e213312b662b1e1,0x3112b662b1e11e21,0xe26332b1e15e2113,0xdf21221262b62b76,0x7172e18e23131862,0xc221cb939c311331,0x39133119b1791911,0x133119b191229b13,0x75d3df70c2279337,0x31962df0ccb32229,0x39391133cb1d44df,0x72e12dc1df0c0c29,0x9331514b3534b171,0x3df22f33df19191,0xb3fb119b17513df8,0x19b1913396b1fb36,0x1fd2df122293df9b,0xf3738f103234df30,0x97bd7292df938d3d,0xdf3012226c2df227,0xfa62df303c1f1554,0xc320c233939c62d,0x4557b41e05454111,0x545455445544557b,0x3115b8135b3115e0,0x1b2e0833188138,0x3130c31303fe01b0,0x130c3131e04b0002,0x1e054549e0452df3,0xf81815e054545454,0xf10c1de080c8563d,0x54544e04b00452d,0x5424557b4557b41e,0x35b3fb95e0554554,0xc33cb98229b5b8fb,0x3de01b0001b2e082,0x2232238e0131e21,0x31517b3537b6e19e,0x5b1135b38e133113,0x731b3e1331113311,0x73737113731111b3,0x5b35b5b13131133e,0x30311b14df301213,0x19d3df3113130c13,0x5151515132c32c31,0x553551557b3557b1,0xb1135b33e12e5351,0x1b15115133113315,0x573371331111b373,0x5237b37b3131e577,0x39c330511c14df30,0x5935511ad3df3531,0xdb73377331743476,0x366361b31b1333c3,0xb1b31b71e3673633,0xc3371e3073023331,0xc35c5c3337331330,0x7b3537b11662e135,0x11663e1331133151,0x33113315b1135b31,0x736161b3731b62e1,0x1311367676337163,0xd14df301231b31b3,0x3df313130c330311,0xe13591df35c311bd,0x2b62b8224e154241,0xb33171f216670206,0x13e21222952df21c,0x45e0545403b20212,0x5e02242245454242,0x202fe03e283311e2,0x1e2562df23e0d4f,0x17b1517b6e11e200,0xae15b1115b01fe15,0x1e17e73e11b1711b,0x1004df1010111210,0x1ed3df11cb2e1011,0xaccbdd3dfac11]) (by decide +kernel)
def n44_d8_8 := decStates xRoots6 wBank 9 48 [0x7eb31ffd23ffa07f,0x7200ffea1fc16b32,0x1fcc03f92c7f438f,0x4c7f450ff061fc66,0x7ec1ffd63fc1c7f2,0x1fc16462fc12462f,0x387f840fe901fdd6,0x708860bf1a860bf5,0x24cbff68fe0b0c17,0x7f150fe0b4993e0d,0x42fc283ffbc7ff70,0xfe201ffe03f8002,0x743f97c7f7c8ff09,0x7f90fff11fd163fb,0x7cc7f460fe001a97,0x7f00024bf08824bf,0xfa0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_8 : LevelN true n44_T 8 n44_d8_8 := n44_g8 (decHints n44_P 3862 [0x7de8587b8587b8e8,0xbc7e85b8085b8088,0x71e1881b8781b5e8,0xcb8880c88813e81e,0x7e81e1085b85b808,0x5fe4047b4047b8e4,0x1b2e45e85b4845b0,0x40c4446cde41b444,0xe1047b47b404cb44,0x517b3537b6e17e41,0x1135b38e13311331,0x731b3e133113315b,0x3e737371331111b3,0xdf30123030313113,0x313130c330311a14,0x54543939311fd3df,0x1339398339933193,0x3003339337939030,0x30c3393332330930,0x62b1e8391e393313,0x8527b2227b2e22b6,0x2e2822b662b2e833,0x22e83385b2025b20,0x6332ba21b2221b2e,0xb2286e26b262b62b,0x5b25b202220c222c,0xc9cb30df9c383802,0xb2227b2e22b662b2,0xe3df3bcb33cb527,0x2fb2e22b662b3b9c,0x33663dfcb5b2225b,0x2cb30df3bcbce1df,0x2df21b2221b2e23b,0x1e262b62b6332b38,0x222022111df5e2cb,0x33b02f7f22202021,0xb2e22b662b1e13cb,0x3f12c331527b2227,0x4e2fb22b662b3b1b,0xfb25b2225b2bc2fb,0x72df2e21fb13b133,0xb582df21b2221b2e,0x20c4e262b62b6332,0x5b25b2122211df2e,0x3b02561df2220222,0x422441e0545432c3,0x454527b4227b4524,0xb282e2e43df25e05,0xf5b25b2225b2bc2f,0xb0001bae0833763d,0x20c2222d3df2ae01,0x220c222125e02,0xb662bad7db75e04b,0x337527b2227b2e22,0xb662b3b74e3df7cb,0xcb5b2225b2fb2e22,0x3bdbde1df33863df,0x21b220f2e23b2cdb,0x62b6332b20f21b22,0x311df6e2cb2e262b,0x21b211e21b1b222,0x3cb33b02661df222,0x4524422441e05454,0x2df2527b4227b27b,0x2f43df25e054545f,0xb2225b2bc2fb282e,0xbae0833963df5b25,0x23d3df2ae01b0001,0xbf023e022f02df22,0xb00220c222cb2006,0x11e01b00204b01b1,0x1517b3537b11226e,0x1135b3111227e133,0x31b11224e133115b,0x9db93db39111b3db,0x35b2135b2139dbdb,0xe211e24df2122322,0x9390311e14df3011,0xb252e25652b51513,0x2b2e5351527b2227,0xb2225b2fb2e22b66,0x1b2e25eb151331c5,0x6332b782df21b222,0x1df5e2cb1e252b65,0x2027b212227b2251,0x4b5cb3502761df22,0xb7b1e4b7b4b200fe,0xe0b5e4b913df24b4,0xb5b0e0b5b0bbc2b,0x1b0001b6e05e0b5b,0x12df2224d3df2ae0,0x2cb21e04b4b00220,0x4b4b7b4b220c22,0x1515151511e07b4b,0x551557b3557b1522,0x35b3111222e13e53,0x1221511513315b11,0x773737111b3731b1,0x237b2137b2135775,0x1e211034df252232,0x59350511f14df305,0x1332e15e515e517e,0xe513315b5555b515,0x7151b5551b513311,0x37b5557b512e5733,0x5257b57b514e51e,0x2e43e01e41e502e5,0x4441e87e01e40005,0x1b6e01e85b4545b,0x46c47b4447e01b00,0x544454443e01e17b,0x434763e07b07b000,0x37c733757b57b373,0x43461b31b8b38b7c,0x3732323334467363,0x1332321333733373,0xab34ab3440730232,0x5eb57b57b2e54344,0xb0508b38beb3eb85,0x232355446434ab3a,0x3525213505505353,0xb1e1354443452521,0x27b2227b2e22b662,0x662b3b15d1cb3315,0x2225b2fb2e2fb22b,0x2e21fb13b133fb5b,0x32b882df21b2221b,0x5e2cb1e262b62b63,0x5b212225b22611df,0xb33b02961df22202,0xe0b7bae0b1e6b3c,0x27e6b23e6b7e0b7b,0x6e6b5b0e6b5b6bbc,0x2c2ae01b0001b6e0,0x6b6b0022112df222,0xb6b220c222cb21e0,0xe71e05b6b004b6b5,0x37577b3537b77226,0x7fb35b3777227e73,0x722799b9b993395b,0xe73737171b3731b7,0x232231b2131b2133,0x3071e277134df272,0x2e139390377024df,0xb3537b1133177676,0x1166771717331577,0xdb5b1fb35b377133,0x61633161db1db133,0xdf67677cb6337711,0x1e31b3131b313ea2,0x31b373371234df31,0x377124df307231b,0x3457b57b773cb32d,0x41337c8b38b73734,0x44ab761b31b31343,0x55325273e3732323,0xab30ab3444734232,0x47b47b00a94df040,0x4a148ba8b7000400,0x1b01b01b00101000,0xf741241e04b2df40,0x72424441e097cf3d,0x384df404ab31e454,0x39bab434ab354540,0x1334d3a63df83,0x301b01b01b1e0303,0x1e323231e0cc2df,0x2327332327331e,0x24222e4545431e03,0xe24662e454542522,0x4133eb5b2225b272,0xe464342122424455,0x7222724522241e24,0xc145540452220422,0xc5d3b13b54543b19,0x88c0ccb1af1df3b1,0x13b03b062b62b83b,0x93b2c12df3b123b2,0xf3b3bcb0e3b9993b,0x33b3b33bac33d12d,0x4541e0545403b3b0,0xb1e0545454541e05,0x833983393e08339,0xf0c00cb005e304fe,0x2e17172e1000b42d,0x1919191597b1597b,0xcb5b1fb92e19b179,0xcb95b1bccbfb9b5b,0x7177119b1912c9b1,0x7cb91b72f3df3b1b,0xcb23b01973b7975c,0xb11cb3b11290cb01,0x195bf1434df3b19c,0x990929804df90911,0x587bce89cb99e3df,0x80885b80ee8587b8,0x81ea2e8cb3e85b80,0x24e81ea881b8a81b,0x8fb5e891c1c92818,0xbae43e8085b85b80,0x441e8be4047b4047,0x1b6e41e85b4845b4,0xcb944142ae41b444,0x47b47b40455e49cb,0xd99c99b990f93e40,0x597b3537b99c229b,0x90f9b90f9b2e9339,0xfb35b3fb990f229b,0x2bd99b9b993395b9,0x34f3df31b9b72df2,0xcb93ae3df39cb91b,0xb130cb02139bdbd9,0xf2922cb3cb22302c,0x91e2e11df4bf534d,0x3df390319a14df30,0x4b1f2df2293cb9be,0x2903df229c2954b5,0x6bfb90f229b613df,0xdf290f222c29b6b3,0x6030f72df22bd0e2,0x56f327c2df22bd63,0x3222302032f32020,0x302e28bf7bf291e2,0x33e2b91df30c2301,0xb883388336e824bf,0x888336e8587b3537,0xe85b8035b3088833,0xb3831b8a33aa33a1,0x23832312e31e8a81,0x3888388fb3388838,0x7172e1035b85b308,0xb3537b11c3311331,0xb173b1ce3df151c7,0xc33e63df1c13311d,0xb5b1fb35b3fb1c10,0xb75c337133111c13,0xb7b92df3b1b30c31,0x30c31330c133b73,0x4df310c23032300c,0xc33b1133421df1d3,0x3b2303b3f91df0c0,0x113311226e103f7f,0xe1227e1517b3537b,0xe15b1135b31e1331,0xb1db9b3db39b1222,0xbdbdb9bdb11b3131,0xb2135b2132232239,0x39b1e211e34df215,0x5454032c1130139b,0x7b455455454241e0,0x98229b5e0557b455,0x5b3fb980c33f63df,0x1b0001bce05b8fb3,0x21322132232233e0,0x12b172b1e105fe02,0x7b3537b11c331133,0xb12b3b1ee3df151c,0x33073df1c13312bd,0x5b1fb35b3fb1c10c,0xc32b2b332b11c13b,0x1b3231b2b20f0c30,0x3133b2b3b2b20f2b,0xf31231b3231b3313,0x3b1133821df1044d,0xb1df3b0c303b30c3,0x5454541e05454031,0xe0557b4557b45545,0xc33173df98339b5,0xce05b8fb35b3fb98,0x2312e33e01b0001b,0x511b2e01bde02313,0x5535515351515151,0x17c173e57b3257b1,0xb1c10c335d1c1331,0x15eb155b1fb35b3f,0xb30c31b79c337133,0x31357ab5d92df0c1,0xf35237b3237b3313,0x9c32e5921df1344d,0x4052b1df0c0c3055,0x55455454541e0545,0x39b5e0557b4557b4,0xfb980c33e30df983,0x1bce05b8fb35b3,0x23132312e33e01b0,0x3e01e47b2e07bde0,0x45b4445e8ae056e4,0xe01b0001bae05b45,0x4454244499c9c93,0xb6e07b4547b4443e,0x7b54b54e4b007b07,0x2e0b554b7b4b7b4b,0x8b393df30b6b0b6b,0x50ab4348b0b8b0b,0x2ad3df52e3ab4346,0x4caf534525255525,0x505501e3554b4b44,0x136c5552252259c3,0xb19b33113317172e,0x79b15d159b7b3537,0xfb33fbfb13311fb1,0x1fb5b1235b3fbfb1,0x31b79b33713311fb,0x70f3df72c9b1b30c,0x5b3235b33133139b,0x3c21df1644df3123,0xb0c309b39b39b113,0x54541e05454032c9,0x557b4557b4554554,0x3fb9cd833bcfb5e0,0x5b8fb35b3fb98fb3,0x2e33e01b0001bee0,0xb2e05bde02313231,0x47b47b00b94df045,0xa48ba8baaa000400,0x1b01b009090004a,0xf3df1775b2df401b,0x1e0473400162df1c,0xab5434441e04ab34,0x4bab434064044454,0xdf3ab43a0f3454b5,0x273dfa33053df813,0x493df31c6b36bfb3,0x1b003034e00d3a33,0xf339c2df301b01b0,0xf333912df3338d3d,0x232c8f33232bd3d,0xae3df334e0c4f030,0xbb1df031e00c1e3,0xc332232233f3df33,0x4545452e45454300,0x3eb73374662e41e5,0x5545b5555b5eb5a3,0x1e45ab5643464344,0x41e54255525151e3,0x41e50441e52e]) (by decide +kernel)
def n44_d8_9 := decStates xRoots6 wBank 9 48 [0x783faa47f06becbf,0x52fc220d2fc1a3fb,0xfe441ffea3f8701,0x4c3fad07f0a8fe1e,0x72d8fe8f1fc863f8,0x44bf00044bffb0f,0x6e3f9047f1f8fe0b,0x30017e001fc703ff,0x2c7f190ff0f1fc1,0x5e291fc923ffe07f,0x31dc16092bc16352,0x118b7298ee331dc9,0x3700060b7480ee00,0x496e001a96e000a1,0x6000696ea91dc000,0x16e001dc00112d,0x16002dc64002de1e,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_9 : LevelN true n44_T 8 n44_d8_9 := n44_g8 (decHints n44_P 3590 [0x3df54243b19f3df1,0xb8228c11c13b0c37,0xe292663b02062b62,0xb33b23b3e271f3b4,0x2e2f7f23b332ac3c,0x22441e054540023b,0x7b4227b454545244,0x33cb82e22c25e052,0xbee05b2225b2fb28,0xf222cb23e01b0001,0x12e2cb28e022312d,0x41e054541e04b4e0,0xb4557b4554554545,0x473df983315e0557,0xb8fb35b3fb980c33,0x133e01b0001bce05,0x5fe0231323133133,0x3311e22b662b1e10,0x15d1527b2227b21c,0x35d1c1e22b662b3b,0xb5b2225b2fb210c3,0x1b26332b1e211c13,0x262b62b20f21b222,0x33b212271f8e2cb2,0xc5c02f7f222023cb,0xd0e3b13b157b57b5,0x11c11c8b5d8b0e5,0x2b62b1a2df0cf3df,0x1d5fc44df9991916,0x14df03cb3cb11212,0x52448f3df0fc1df0,0x543b6114425531f2,0xe1df573df3b66154,0x1b61b1663b866ecf,0xb4e65d3df2e63b66,0x633b672626431df3,0x600d1df3b660063,0x562b002c0f662620,0x2b1e52521e51e25e,0x2eb2133eb1e22b66,0x32b1e21e55b2225b,0x1e5ab21b2221b263,0x222021e5212258e2,0x84df62bad7db7025,0x21c3371e220f2b64,0x7cf3df7527b2227b,0x3df1c1e22b662b3b,0x225b2fb2db0c3367,0x2b1e23b1cdb3b5b2,0x2b620f2b220f2633,0x2722bbfae2fa2df6,0x4d1df2220230c33b,0xb8eb8eb8a8a2e802,0xb7b85eb7b2e8eb8e,0xb8fb8fb8fb8a8a5e,0xb8fbfb8fb88fb88f,0xfa7e3dfa5b8fbfb5,0xf9ba924df0cac72d,0x2df8a324dfa8492d,0xc1ba414dfec1ba7a,0xf89b0c0c9b0b2df8,0xdfe44df424dfef3d,0xdf8631dfe01df654,0x137f2ff3df18c362,0x8080c89b0c9b828c,0x2e10efb5b8c09b5b,0xf19f2df10c2e1717,0x3dfac1524df104d,0x3df7b15204df7b10,0x1b63df2e1db17520,0x83df1124f11ac10c,0x715b1fba1f5b1fbb,0x392df7a24df0c717,0x1b7ac77cc77592df,0x2df1b7514df304df,0x10c6d3df11b2df2b,0x4df11752df552df,0xd31dfdbf11f44df4,0xf44df4b404df11ac,0xc0cac0ac89f114b,0x3cf20c0ac0cac3cf,0x281812e81110c0c0,0x7b8517b2e8181812,0x8181882821818151,0x5b8115b811818818,0x8adba89badba1221,0x121db11b1111b1db,0x11754df054df2282,0x85b2010185b20822,0x6b20c2e1cb189b9b,0x3b95c99b9f50df92,0x624df3e90f2df229,0x97b9597b9103df99,0xdf229b3b9b5c3b5,0xf1df9b9b773df9f5,0xb5b9bfb999b9b990,0xb5c93b223b5b9fb9,0x2df93b724df3b993,0x1b3b714df3b1b98a,0x2dfb44df293b2df9,0x154df2292512dfe0,0x220922cbf3b854df,0xb9220cbf03b254df,0x2091909cb99cb99c,0xb4142b41e0141422,0x452b7b4011e0ab4a,0xdf12b2b11e05ab7b,0x60f1e01ee1df1c63,0x5b1fb2b5b2bfb2d0,0x12b1001b0001bee0,0x1b00e31df012e02b,0x91df4e01b04b04b0,0x2dcb2b0c2bcb2d0d,0x4ab41e0a4a41000c,0xb4597b41e09494ab,0x3df9a9ba9b1e0597,0xb91e0a1f1df9ba87,0x1bce05bafb9b5baf,0x3e09dd5c9001b000,0xcb1e02915c25c19,0xe4bcb1e01b0001b0,0xe4b7b4b502fe4b53,0xe0b913df54b4b7b1,0x414745b0e0b5b01f,0xb51b4474454ab4ab,0x2df1af3df1551b4a,0xf31df5154b4b5465,0x4044b7b2e4b7b4b4,0x6c555cb50c555455,0x454545452e454545,0x4557b4557b454454,0x548eb898eb8eb4a8,0xab45b5eb55b55545,0xab51b2e494ab4ab4,0x41e5491c1c9551b4,0x54cb555425152555,0xe4b0555047b4057b,0xb7b4b7b4b7b04b05,0xf0b6b0b6b4e0b554,0xb8b0b8b593df693d,0x12dfc44df99e08b0,0xe4b444048f010096,0x4e91df0004445450,0xb242df9014df9455,0xb0e4b7b4b7b104b4,0x40044006c547b4b7,0x885547b47b47b000,0xf9e08b88b8455480,0x4df14554ebf0011d,0x4445544409009101,0x7b5547b47b904000,0xfe0b2e6b5547b4,0x1e6b0b0b7b0e0b7b,0x6bfc0e6bbc8e6bbc,0x5b0e6b5b6bbcbc4e,0x89b75f3df717716b,0x1b7814dfec1b787a,0x9b1bf3df16b2df8c,0x36f931df116b6b18,0xb6b4b6b4b6b5b6b8,0xc82c9b9b2c8086b5,0x10c8ccb9b0c9bcb8,0xb8a8a8bc88cd8811,0x8597b2e89898eb8e,0x898fb8fb8a8a597b,0x98fb88fb88bcfbcd,0x3dfa5b8fbfb5b8fb,0xb24df8dad72dfa8e,0xec1ba8aa8692df9a,0xd97b2df91ba914df,0xf454df214df898d8,0xd28d198a31dff01d,0x95b98cb99cb82918,0xe01e4fbfb9085b80,0x8a8a86678e05e41,0x4be05b4545b4441e,0x445424443e06767,0x2e1400445454441e,0x1919193311331717,0x3119b17597b3537b,0xb3fb919b19133913,0x4df3713315b1fb35,0xb797bd7792df93c2,0x8b2df91b3124df31,0x113712df3d44df33,0x1dfb31df11554df3,0x34b554df4b313334,0xb33cb93cb90362f1,0x7fe4b111032303c,0x4b4b7b0e4b7b4b7b,0xbbc204fe6b913df2,0xee05b6b5b0e6b5b6,0x22256f2001b0001b,0x6e0d4f021e02232f,0x554542000c2e2cb2,0xba13df3545a3f345,0x3973df8339b54b54,0xfbcd3833893df39b,0xf03001e3be06b36b,0x3232fd3df3300046,0x3df33030023230f3,0xf333030000c1e3be,0xe4b232133232a14d,0x200fe0b913df206f,0x5b0b5b0e0b5b0bbc,0x4221b2e464342424,0x4524b4b41e2ab21b,0x6c20c2e2cb24552e,0x4000584df00a4a42,0xb27b41e0ab434242,0xe0123df2527b4227,0x21e0a33d63df1e21,0x5b25b2225b2bc2fb,0xe4f022e02e200fe0,0x542000c2e2cb25e0,0x55455454541e054,0xb1e0557b4557b41e,0x91e080c33cd98339,0x1bce05b8fb35b3fb,0x3133e01e3001b000,0x4cb4e0cb1e023132,0x1e454545452e4545,0x8339833eb4a84555,0x45b5555b5eb54554,0x4551b2e49434ab43,0x51541e541e3ab51b,0xa45551e455425552,0xb434000684df00a4,0xb4537b41e0ab434a,0xdf1ca331c1e05ab7,0x3fb1c1e0a0c33a73,0x1e30cde05bafb35b,0xc6e0231323133e0,0x39d1e22b662b1e9d,0xb23b9d014df3b1c3,0x23df2527b2227b27,0x73df1c1e22b662b3,0x23b1c9d3b9d0c33b,0x5b25b2225b2bc2fb,0xb262b62b6332b1e2,0x20c2dc2df21b2221,0xc230c33b1e293f5e,0x452e454542f7f220,0x557b450c7b2e41e5,0x41e5eb5833eb4a84,0x4554ab4348339455,0x1e541e59432e4ab5,0x7b5045550541e34,0xa4a49c55047b457b,0x4ab434000784df00,0xe0ab4341e05ab453,0xa0c3342f1ca331c1,0x3e0a0c33d8f1c1e0,0x30c01b0001b4e00c,0xc2e03733733e01e,0xc1e01b001b01b000,0x545454241e054540,0x822353df253df5e0,0xe080c8c73df5d2df,0xe04b0020c22d3dfd,0x42933df41e054544,0x3df5e054546f2df5,0xf7d2df822063dff5,0xdfde082f1df8d73d,0x4b0002e12df2d24,0xbb13dfae4b3e06bf,0x9e0b163df2e0b5e4,0xb2f12df2f24df9e0,0xb27e4b1e04b000e4,0xb24b7b0e4b7b6e4,0xb26e0b6b0e0b6b4e,0x6434ab20422041e0,0xf222034df22422e4,0x5224b4b02422022d,0xe4b7b4b7b4b049af,0x6c2e24554044b7b0,0xbbc2e6bde0b1e6b2,0xb2122df22c9e09e6,0xa4a41e06b004b6b6,0x4224b4000884df00,0x42241e0ab434524b,0x6b2226b2fb21e022,0x3e21e0a33e73df,0xdf2201b0001b8e02,0x3e022322df222134,0x1b01b000a61df02,0xf92001e24e01b00,0x4b9bd9bc3df99b99,0x3df3e9339594b353,0x9bc13dfa03df2204,0xb36b3fb990f9b90f,0x9b99b9b993396b9f,0x91e2df90f22993df,0x9a82df903944df30,0xbd9892df93734df3,0x92228c2df22bd9bd,0xcf303c1f9554df30,0xdf9834df39642df5,0xcf3222634df231a1,0xbe4b8bfe11df7bf5,0xb8e0b56e4b54b4b5,0xa93df2e0b6b0e0b6,0xb504550494341e0b,0x1e540e4bab432e4a,0x44df5041e5041e34,0x4a4caf6c55525255,0xab434000984df00a,0xf41e05ab4b4534b4,0x1e0e13dfab43143d,0xf1df33383dff73df,0xafb36b3fba83dfa3,0x3c93dfc83df1e06b,0xa92df3e02e2dfa3,0xe0ac2df8e0a92df0,0x742df333734df36,0x300db1df0cb1df4e,0xf008cf32323844df,0x42454541e05454c4,0x8222c82c8cb5e05,0x4b3e0312df22cbde,0xdf98f98f850df000,0x33850df2b662b950,0xb524b2224b2af2df,0x3e23b850dfc44df3,0x483df083df2b662b,0x6b2fb298f4f1df33,0x23bd2f98f3b6b222,0xdf20222026332b3e,0x232f2e262b62b2a2,0x5e2cb232a1df33b,0x22027cf1d1df1e2,0xb03e4b271f203e20,0xb52e4b04b4b0ae4,0x93df0b6b0e0b6bee,0x5a1df06fe01e0bd,0xf9354df944545444,0xe4b48f000e4b542d,0x6bf13df03fe4b543,0xdfde01e6bf93dfae,0xbd4f00642df22534,0xf13df24b4b204fe4,0xb2a3df23e0b2ae0b,0x4346b0b6b0e0b6b0,0xab20422042422e46,0xf2e2a34df2e24554,0xe4b9af252252942d,0x4000a84df00a4a40,0x4b42242241e0ab43,0x223df2524b4224b2,0xe21e0a33183df1e0,0xb2226b23a3df2fb4,0xe21e02002de06b26,0xa42df2e2b34df2,0x4000a61df200e4f2,0x41e05545541e0545,0x4b4023df545243df,0x583df91e0554b455,0x3df9b1e085f1df33,0x6b3fb93e2df8330a,0x9cf08fe06b8fb3,0xf2e00bf333834df3,0x323554df39cf0046,0x2330f]) (by decide +kernel)
def n44_d8_10 := decStates xRoots6 wBank 9 9 [0xe3d8187b14800b7,0x5824365d860365d8,0x763f08c7e0e06cb,0x44365f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l8_10 : LevelN true n44_T 8 n44_d8_10 := n44_g8 (decHints n44_P 647 [0xdf339d2b662b1e9d,0xe23b9d354df3bbf2,0xdf2524b2224b24b4,0xdf283df2b662b423,0x9d3b9d6f1df33683,0x4a3df2fb4e23bb1f,0x6332b6b26b2226b2,0xf2022202e262b62b,0xdf234a1df33bec2d,0x93f22642df3e2634,0xe12227cf21d1df22,0x2df1364df2e17172,0xe1db1701864df0cf,0xf1017f1df1783df2,0xdf70007da3df1082,0x7a64df0982df7564,0xdf0852df1664df10,0x351df1c64df964,0x61f9c07a1dfb64df,0x2df9ce64df9c2c9c,0x2f2df9c174df9cce,0x9c774df0cb9c9ccb,0x61f2c61f2c61f2c0,0x2c2c883dfcb61f2c,0xdf02c61f0cb8f1df,0x2dfe42df374dfaa3,0x74df000474dfcbf6,0xdf574dfcb0eb1dfa,0xb74df874df0cba12,0x74df00c51dfb51df,0x40e1b174db140cb9,0x4777b4677b471467,0x664074a94df40747,0x1ad1ad166716614,0xb77b4164461440a1,0x44006464167b467,0x884df6061610e1b0,0xf60677484df67071,0x1df384df0077584d,0x40e1ba0d40da40ea,0xb4ab43f2df746a0f,0x2dfab7b46a0f7b4a,0x640a0f4b94df40ef,0x8f1cae8f1c766746,0x464640aa0a661cae,0xba0f7b4cb6446cb4,0x77004400cb67b467,0x2df66484df666776,0xd51df7984df6026,0xdf9c784df1c00e1b,0x1df2d684df600fa1,0x2e40e1b4445440fb,0x7b0007b4e01e45,0xe45e08a8a86671e4,0xb007b07b00042e05,0x51df072e06767007,0x84df6e0584df000e,0x5a5a1e8b0e1b0006,0xf52c5c42df5333df,0x94dfa02fe8b57d1d,0x2ca194dfa182dfa0,0xb12df294df2c5aa5,0x1df594df394df52c,0x2c494df55261df16,0xf5ab5ab1e8bbc8b5,0x51e8b5d42df5733d,0x8bbc2e8bbc2e8b1e,0xfab694dfab8bbc5e,0xbab52cab0cab282d,0x794df52c0c0c2c5a,0x5461df361df994df,0x50b1df2c894df0c5,0x94df000e7b08fe8b,0x1b7e0b94df2e0a,0x1b00042e06e401b0,0x5c75c7001b001b0,0xe7b1e41e0451e43e,0]) (by decide +kernel)
def n44_d8 : List (List Nat) := (((n44_d8_0 ++ n44_d8_1) ++ (n44_d8_2 ++ (n44_d8_3 ++ n44_d8_4))) ++ ((n44_d8_5 ++ (n44_d8_6 ++ n44_d8_7)) ++ (n44_d8_8 ++ (n44_d8_9 ++ n44_d8_10))))
theorem n44_l8 : LevelN true n44_T 8 n44_d8 := (LevelN_append (LevelN_append (LevelN_append n44_l8_0 n44_l8_1) (LevelN_append n44_l8_2 (LevelN_append n44_l8_3 n44_l8_4))) (LevelN_append (LevelN_append n44_l8_5 (LevelN_append n44_l8_6 n44_l8_7)) (LevelN_append n44_l8_8 (LevelN_append n44_l8_9 n44_l8_10))))
def n44_x8 := toC16 n44_d8
set_option maxHeartbeats 0 in
theorem n44_len8 : 489 = n44_d8.length := by decide +kernel
def n44_d9_0 := decStates xRoots6 wBank 9 34 [0x7e011dc023f8947f,0x3f83c7f020fe031,0x2a8fe161fcac3f95,0x7c263f8487f310fe,0x7f0f8fe271fc203,0x361fc043f8a07f26,0x798c7f0b8fe1b1fd,0xfe931fc303f9187,0x223f8347f048fe35,0x7058fe001fc383f8,0xe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l9_0 : LevelN true n44_T 9 n44_d9_0 := levelStep_fast (nl := 489) (nx := n44_x8) (decHints n44_P 2771 [0xbb42df8bbc8b7b8b,0x81b05b05b7b7b1e8,0x8bcfb1b0bcadb1df,0xb5e1df8bcfb9e1df,0xdf8bcfb602df8bcf,0xc1e5bee8b5e5b202,0x2e5b05b5bbc6e5bb,0x2c0f3f025f092f0,0xc6f02ce3fa6f2c1e,0x2ca2f0072fa1f35f,0xcc0f1491df17b6c0,0xbc15b15b1bc17b6,0x642dfeb1dfd6f71b,0x10001b1b19f0c3f1,0xf52f1702dfccf24f,0x2df02f33f102dff9,0xc6c06c7016c16cb2,0xf6c03f16c6c05f16,0x1006c96f064f6cd9,0x114f100f1a9f10db,0xa1f101b1f1d1f00f,0x9f089f100f0f7000,0x101f00c7f00c1f0e,0xe2fe0f1b9f57f43f,0x9f59f02f33f0041f,0x6c060ff2f0079f0c,0xf00f31f6c91f23f,0xf0f8fb7f67f0d3f0,0x9f15fb0f12fb2f86,0x6c00f6c142dfc9f5,0x7f6c06cf1f0640df,0xf006cbcf0e1f6c7,0xf82f00f11f065f0,0x7f084f0072f00f00,0xa0df075f00ecf003,0x591df9c7bcb0d2ff,0xb2cbccb7b9cf4fcb,0xb0df1b0bc2c5bcb5,0x742dffb1dffc0dff,0xfcb1b1b55f0d0fcb,0xf30fcbae1df39f24,0xa4f13f0004e1df99,0x45f02c9cacf9c6cf,0xccb70f9c76f9c09c,0xc22f0b5fcb9ca7f9,0x2cacf2c02cacf009,0xb04f2c2c54fcbacf,0x53f00af002cacf0c,0x95fcb0dc0df94f0,0x40f0cb07fc2fcb1e,0x3f000d2f60fec0df,0xc8b7b8b044f0a4f1,0x7b7b1e8bc42df8bb,0xc1dfbc1bfb5bbc5b,0xfbcbcfb1b0dbcfb0,0xbed1dfbcbcfbbe1d,0xcfbd12dfbc0fb0e5,0xde8b1e5b8b5b0bcb,0x6e5bbc2e5bbc2e5b,0xd66f0db4f0d5bbc,0x9f0ddcf2c0d5af0c,0xc0c97f0c2c87f0d0,0xb1f08f29f80f69f2,0xf2c3af0c2c17f82f,0x7f1691df17b10c04,0xbc15b15b1bc17b12,0x1b751f11c1df71b1,0x2f26f0c1d1df16f1,0x2f1e12df5f0df013,0xc2e17172e101bf5,0x1706f16f0df183f1,0xdf10c1fe0df2e1db,0xf0c717711e3f10f0,0xdf7be0dfae0df72b,0x26f0c16f1e7f77f0,0x18e0df7e0df6e0df,0xdfe0f1bf0df8f0df,0x7b00c07f0c6af9e0,0x5b0007b000791df0,0xe01b2e01b0bc05b0,0xdf1e0532dfce1df1,0x6cf00cd1dfbd1,0x545454541e05454,0x1df8001df8daf5e,0xf0c0c7afde080c83,0xe8b7b8b044f8e0c5,0x1df11b25bbc5b7b2,0x1bc20e5b1b1bc22c,0x2fe1df1bc2802df,0xb1e5b01bc2f12df1,0x221ae5bbc2e5bde8,0xb4bfdb2cdb73fdb1,0x1df212121b01dfd,0xf2ce01df2c214f1f,0xf2991df9c7b2001d,0x1df2cbc27b9ca01d,0x511df2c5b25b5b42,0x1df5bf1b24a1dfbc,0xbf21b10f901df24c,0x21d1df28fcb32f9,0xdf30f2022dfe11df,0xf9c2c9cb3f9c0b11,0x1df229c10f9c811d,0xc7bf9ccb9c9ccb31,0x2cb3f2cb3f2c6bf9,0x2c2c611dfcbb3f22,0xfb3f2cb3f2ccb69f,0xc11dfcb111df2210,0xdf10f8bf10fcb10f,0xe0df9bf228fcb211,0xa11df8e0df7e0df6,0xfcb241fe2f321df2,0x1df07b0c5fcb121d,0x5b05b0007b000a9,0x22df001b2e01b0bc,0x902df000142dfb,0x1e05454000dd1df0,0x921df5e054545424,0xde0817f8a21df822,0x79f2e029e0df2caf,0xb5b7b2e8b7b8b2e0,0xbcfb0dabcfb1e5b1,0xdabcfb0dabcfb0da,0xb1e5b00bca0da000,0xe5bbc3e5b1b5bde8,0xdb71fdb9e1b5bbc9,0x65fdbbbfd5f02c,0x91df17b102c431df,0x5b1bc17b1031df1b,0x11e1b36f1bbc15b1,0x1a02dfa31df631df,0xf003c1df931df51f,0x100c3f1122dfd31d,0xf1b31df2e11e1b1e,0xe11e1b01e31df0db,0xb025f10166f1cbf1,0xf193f18e1b36f0e1,0x9f1ebff31df0111d,0x9c7bcb053f48f008,0xcb7b9c131dfcb3cf,0x1bbc2c5b0d5b0dbc,0x41df631dfcb1b58f,0xe4f901dfcbde1df8,0xb41df000e1bbb1df,0xd9c00d0fcb222df,0xc941df9c1e1b2c0d,0x1df0cb9c9ccbd4f9,0xd2c0d2c1e1b09cc4,0xddcf2c0d46fcb0,0x4e1b58f4e1b02c0d,0xe0dfa41df741dfcb,0xdfd41df0cbbe0dfa,0xe41df0037fc1f051,0xf07b0095fcbf41df,0xb05b0007b000d91d,0xe1df1e01b01bbc05,0xdf9b1df1e0632dfe,0xdf000b02df000ab1,0x41e1b54540e1bcb1,0x8f1e1b1e05454545,0x7f8651df8b01df86,0x2e1b78f1b1b1e088,0xdf0e1b03e1ba51df,0x211dfe7f851df751,0xf7b2e075f001f2e0,0x8b5b8b5b0e8b7b2c,0x31df55c1df71b58b,0x61df9af50e7b1b70,0xfa61df27f5c02dfb,0xc0f5322df505891d,0xf3e7b171df3e7b05,0x1de8b961df9e7b2c,0x57ab5d4f7a8f7177,0xe61df5311df13bf1,0xff61df5503f11cf,0xb5b1e8b7bf5f7b57,0xdf8b471df8b5b8b5,0xdf56c1dfab1b5d81,0x671df9af51bab131,0x571dfa01df50f1df,0x22df5050e7b091df,0xe7b8b7b7b05f4f54,0xdfabde8b4e7bf5fb,0xb871dfabdbfab771,0x3f88fcb5abab5cba,0xf64fe5fa71df5cb8,0x5fcbc71dfd7f55e1,0xb8b5b0e8b7b07b5b,0x1e01b2e01b08b8b5,0x1df1e0732df1f1df,0xd02df000f81dfe8,0xe7b8b2e7b191df00,0xb0e7b04e7b961df9,0x481df381df9e0de8,0xe8b7b8b7e06bf06f,0xbee8b2e5b8b8b7b0,0xc1dc1df71b15bbc5,0x2dfbcbc10e5b1b7b,0xbc01761dfbcbc101,0xc1e5b0bcbc1722df,0xb5bbc3e5bbc2e5bb,0x91df717711e5bbc5,0xf168f70a1df72c7e,0x1df1a1df12c1f91d,0x1df2c921dfa9f13a,0xb0e8b7b8bdaf2c2a,0xc5bee8b2e5b8b8b7,0xbcfbf7fbc1bfb5bb,0xb7f1dfbcbcfb1b0d,0xfb0e5b361dfbcbcf,0xb0bcbcfb822dfbc0,0xd9cf0d3e5bbc9e5,0xdca1df7a1df0dcbf,0xf0d9a1df0d46fcb0,0xda1df8a1dfcb651d,0xa1df611dfcbfe0df,0x1fd1ffa1dfaa1df5,0x1dfba1dfcba21df1,0x7b8b301df54fcbea,0x8b1e5b8b8b7b0e8b,0x1b2e01b05b05bde,0xf1e0932df8f1df1e,0x12df000261df161d,0xbbc5e5b461df0001,0x1df2c9e05b5b09e5,0x7b7b7e02c0f0df2b,0x7b1b7b7b1b6e7b8b,0xd42df3e7b171df2e,0x5b0e8b5b4e8b0e7b,0xb0bf1b1b0e7b9e8b,0x42df2e1b942df2e1,0x4fbf57c1df40e1ba,0xc1df4031df5011df,0x31df55e0df4faf58,0x700e6f4922df4001,0xc1df0811df79c1df,0xfbc1df00f1f7b8fa,0x1df17b17172e1045,0xb19c2e19af17b13f,0x1db17381df17cf1c,0xb1e15b1bc15b1bc1,0xf71b112c12c12c1c,0x771631df11b7af1d,0xfcb77d1dffc1df71,0x751df73d1df7741d,0xdf28fcb4f0df16f1,0x1a22df4d1df01d11,0xd1df0d1df0c4f24f,0x128fcb16f19d1df8,0xbcaf43f1ad1dfc8f,0x2e054547afcb8cfc,0x454007b04f1df07b,0x5b0bc05b8e054545,0xe0880f85a1df8181,0x74f00fe01b0001b2,0xdf000712df000b6f,0x1df12e1df1000521,0xfbe7b6e03e1df0a1,0xe8b5e7b2cf7b7b2c,0x2215e8b5b0e8b5b8,0x41df11b2fbf21b11,0xab5941df75f1df73,0x32df2521210e7b57,0x2df22f1df1205f18,0xf205a01df2aaf1b1,0x6f1df5024af5d22d,0xbf1b1bad7db7576f,0xfbf27b772270e1b0,0x7bf1df7371df77b2,0xe1b07cf1df0771df,0xb7bc25b2bc772271,0x2fdb0dbb4fdb9cf5,0x36f1b1b36f3e1b09,0x27270e1b78f6e1b,0xf1df70f0f7a32df2,0x1df2baf7c12df29,0x1af7e22df2009,0x1e0545400afdf1df,0x7b0e02df07b05454,0x82c82c5e0545400,0x4e0df0bc05b05b00,0x1b6e082c8cb5b0,0x32df0612dfae01b0,0xb00df0df0cf0df0e,0x5f5e0cb6afff1dfc,0xfe7b2e0002df1e0a,0x1e7bf5f7b7bf5f00,0x1e8b5b0e8b5bce8b,0xabb31dfabbf1dfab,0xb5faf51bab9cab0c,0x9c5abab5251dfab1,0xdf5fd1df9c9c0c0c,0xf5621df9c27f5b12,0x577fd9fc32dff02d,0x7f9c332df0c50e7b,0x5fcf5032df5055a,0xdf1b1be8f0d0da0f,0xf5f1dfa0f0e1b942,0x1dfa0f0ca0fa8fa0,0xba0ffaf0c7ba0f87,0xf212df0081df18f7,0x3f0de91df1e1b0a0,0xc0dca1df7a1df0d7,0xb0dbc0b1df0d5af0,0xf3f0d05b0dbc0c5,0x1b58f1b1b58f7e1b,0xd1dffc1dfa51df2e,0x1dfc11df2bf0c0c7,0xcc12df0c1e1df0e,0xdf0821df721df51f,0xb084fe9fd32df312,0xdf94f432df0c00e1,0x2af132df0c000dc0,0x5d9c1df2e5d0034f,0xc0c5d3bf225d20f,0x7b2b12df27b5d88f,0x12df5d281df181df,0x71f5d20f481df5d9,0x8a1df5d22f91df5d,0xdf5d97f0c0cda1df,0xf5b5dbc25b2bc1b1,0x2220f5da6f5d2b1d,0xfa41df0c0c20f93f,0x1df1b2c12df21b20,0xfa12df20f451df35,0xd1df0d1df851df20,0x29bf226f0c9d1df8,0xdf22e1df9bfd11df,0xf0df0c2b9f57ff32,0xcc2f0cff1df26f4,0xf49f232df20512df,0xe7bd42df3e7b02f6,0xb5b01fe8b07b7b0e,0x31df0cf1df05b0e8,0x2e0c41df0212df0e,0x51df41b0922df41b,0xbf6f0df912df7cfb,0xbcf96f4cf522df07,0xf5d22df56e1df40,0x22f622df0c21df4c,0x4f5032df5302df40,0xb1ba4a40e7b8af4f,0xab4ab40e1ba42df1,0x22df07b2e0ab4ab4,0xa0a1df1e1b007b09,0xe0a09fa9a1dfa4bf,0x1b0be1b5b0bc05b4,0xdfa12df3d1df01b,0xecf0c7f2e08bf7f,0xdf6e0c3f0e22df1e,0xb4b0e1b00d0f0132,0xb04bac1df4b0b4b6,0x1df4b4b832df24b4,0xdf4bf02df4b1cfe6,0xb4b04b522df4ba71,0x4bd22df27b291df7,0x81df581df681df7b,0xdf6bd5f6b0881df9,0x1df26b6b3a1df1a1,0x29f6baa1df6b6bf0,0xc3b1df6bc6f6b06b,0x25b6b5b1df6b1dfb,0x2005b561df5b6bbc,0xebff31df00a32df,0x1b2e0d41df0312df,0xdfd51df1b0e22df2,0x32df2ad1dfc8fc51,0x21df2bf0df8f0dff,0x9f02f33f03e1df03,0x40fc22df3e0c9f5,0x232df2402df502df,0xf33f601dfeaf30f2,0xdfa3fcda3f02f74,0xfa3f0a3fbc1df0e3,0xca3ff61dfa3f6f1d,0xc71dfd7f0c332df0,0xc7ba3f0a3f622df0,0xfc81df7b0c032df0,0x1df0431dfcd0b81d,0xba1dfcde01dfcd2a,0xd0cd3af0c0cea1df,0x5b0cbc8b1df0a2fc,0xf0df1df05bcdbc0c,0xe41df0432df0c048,0x32df0c1b2e0f41df,0xcff51df061df1b01,0xc22df0121df0c0c8,0xdf0fa0dff2f442df,0xc232df0c7e1df8e1,0xf0d21dfe21df52f0,0x3f2e0a4f13f0002d,0xb0b4b6b4ba4fa5f1,0x4bc32df4b04bb8f4,0x1df4b04b4cf4be5f,0xdf781df4b242df39,0xfa1df6bbbf6b0a81,0xf6b35f6b06b08f6b,0x6b62f6b7b1df4b1d,0x51df0d32df0661df,0xdf0e51df05cf2e00,0xdfb32df0ec0df442,0x6f59f801df50f542,0xc9fb]) n44_cfg n44_l8 n44_len8 rfl (by decide +kernel)
def n44_d9 : List (List Nat) := n44_d9_0
theorem n44_l9 : LevelN true n44_T 9 n44_d9 := n44_l9_0
def n44_x9 := toC16 n44_d9
set_option maxHeartbeats 0 in
theorem n44_len9 : 34 = n44_d9.length := by decide +kernel
def n44_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l10_0 : LevelN true n44_T 10 n44_d10_0 := levelStep_fast (nl := 34) (nx := n44_x9) (decHints n44_P 62 [0xb7ba2f7b8b7b5b7b,0xd2f7be3f7bb2f7b1,0xb92f7be0f7b25f7b,0xd0f5bf3f5bf4f5b1,0xbc6f5b50f5ba6f5b,0x31f1b24f1b5bb0f5,0xb14f1ba1f1bb1f1b,0x91ff8f82f35f72f1,0xf62f52f79fe2fe6f,0xc3f30f41f60fc0]) n44_cfg n44_l9 n44_len9 rfl (by decide +kernel)
def n44_d10 : List (List Nat) := n44_d10_0
theorem n44_l10 : LevelN true n44_T 10 n44_d10 := n44_l10_0
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 11 := lowSearch n44_B n44_l10 (by decide +kernel)

def raw : Nat := 18085047621121994480
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n44_T) (V := 13) (p0 := 4) (p1 := 12) (p2 := 13) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n44_B n44_L h hlt

end PEqualNP.Outside.V_meta_130111__k13

theorem PEqualNP.Outside.V_meta_130111__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085047621121994480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085047621121994480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130111__k13.upper, PEqualNP.Outside.V_meta_130111__k13.lower⟩

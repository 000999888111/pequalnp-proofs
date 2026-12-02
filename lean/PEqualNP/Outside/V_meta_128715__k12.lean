import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128715__k12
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xa0a0a0a0a0a0a0a
def w5 : Nat := 0xffccffccffccffcc
def w6 : Nat := 0xffaaffaaffaaffaa
def w7 : Nat := 0xc0c0c0c0c0c0c0c
def w8 : Nat := 0x5500550055005500
def w9 : Nat := 0xc0c0c0c0c0c0c0c0
def w10 : Nat := 0x3030303030303030
def w11 : Nat := 0xffff0000ffff0000
def w12 : Nat := 0x5555000055550000
def w13 : Nat := 0xcc00cc00cc00cc
def w14 : Nat := 0xaa00aa00aa00aa00
def w15 : Nat := 0xaaaa0000aaaa
def w16 : Nat := 0x3333000033330000
def w17 : Nat := 0xcf8a0f0ace8a0a0a
def w18 : Nat := 0xff000000ff000000
def w19 : Nat := 0xffffffffaaaaaaaa
def w20 : Nat := 0xcc8a0f0acc8a0f0a
def w21 : Nat := 0xf0a0f0a0f0a0f0a
def w22 : Nat := 0xcc880000cc880000
def w23 : Nat := 0xaaffaa00aaffaa
def w24 : Nat := 0xcf8a0f0acf8a0f0a
def w25 : Nat := 0xcccc0000cccc0000
def w26 : Nat := 0xff30f0f0ff30f0f0
def w27 : Nat := 0xcfcf0f0fcece0a0a
def w28 : Nat := 0x3330f0f03330f0f0
def w29 : Nat := 0xaaffaa55aaffaa
def w30 : Nat := 0xeeeeaaaaeeeeaaaa
def w31 : Nat := 0xffffffff00000000
def w32 : Nat := 0x3322ffaa3322ffaa
def w33 : Nat := 0xff20f0a0ff20f0a0
def w34 : Nat := 0x3030f0f03030f0f0
def w35 : Nat := 0xbbaaffaabbaaffaa
def w36 : Nat := 0x5555555500000000
def w37 : Nat := 0xff00ff00000000
def w38 : Nat := 0xffffffffcccc0000
def w39 : Nat := 0xccff00ffcccc0000
def w40 : Nat := 0xcc88cc88cc88cc88
def w41 : Nat := 0xccdd0000ccdd0000
def w42 : Nat := 0xfcfcf0f0fcfcf0f0
def w43 : Nat := 0xffaa0000ffaa0000
def w44 : Nat := 0xf0a0f0a0f0a0f0a0
def w45 : Nat := 0xff00f000ff00f000
def w46 : Nat := 0xf0f0f0f0a0a0a0a0
def w47 : Nat := 0xf0f0f0f0a0a0a0a
def w48 : Nat := 0xfff0f0f0fff0f0f0
def w49 : Nat := 0xf0f0f000f0f0f0
def w50 : Nat := 0xff000000aa000000
def w51 : Nat := 0xffffff00aaaaaa
def w52 : Nat := 0xffaaffaaaaaaaaaa
def w53 : Nat := 0xffaa00aaffaa00aa
def w54 : Nat := 0xff000000ff550000
def w55 : Nat := 0xff000000ff005500
def w56 : Nat := 0xcccc0c0ccccc0c0c
def w57 : Nat := 0xffaa0f0affaa0f0a
def w58 : Nat := 0xcccc0044cccc0044
def w59 : Nat := 0xcccc0000cccc4444
def w60 : Nat := 0xdddd5555cc880000
def w61 : Nat := 0xffffffff2222aaaa
def w62 : Nat := 0xeeffaa00eeffaa
def w63 : Nat := 0x3020f0a03020f0a0
def w64 : Nat := 0x3020f0a03020f0a
def w65 : Nat := 0xffffffff00aa00aa
def w66 : Nat := 0xff55ff5500000000
def w67 : Nat := 0x88008844cc44cc
def w68 : Nat := 0xff55ff55aa00aa00
def w69 : Nat := 0xaa00aa00aa00aa
def w70 : Nat := 0xff005500ff00
def w71 : Nat := 0xfff0f0f0aaa0a0a0
def w72 : Nat := 0x3300ff003300ff00
def w73 : Nat := 0xfff0f0f0ffa0a0a0
def w74 : Nat := 0xffff00ffaaaa00aa
def w75 : Nat := 0xffaaaaaaffaaaaaa
def w76 : Nat := 0xaaaaaa00aaaaaa
def w77 : Nat := 0x2020f0f03030f0f0
def w78 : Nat := 0xffffaaaaeeeeaaaa
def w79 : Nat := 0xff000000ff00
def w80 : Nat := 0x2222aaaa2222aaaa
def w81 : Nat := 0xff22ffaaff22ffaa
def w82 : Nat := 0xff00ff00cc0000
def w83 : Nat := 0xffffffff00aaaaaa
def w84 : Nat := 0xff30fff0ff30fff0
def w85 : Nat := 0xf0a0f0a0a0a0a0a0
def w86 : Nat := 0xffa0f0a0ffa0f0a0
def w87 : Nat := 0x3322332233223322
def w88 : Nat := 0xfffff0f0fffff0f0
def w89 : Nat := 0xf0f00000f0f0000
def w90 : Nat := 0xff000000ff0000
def w91 : Nat := 0xff00ff00aa00aa00
def w92 : Nat := 0xff00ff00aa00aa
def w93 : Nat := 0xffaa0000ffaa
def w94 : Nat := 0xffff0000aaaa0000
def w95 : Nat := 0xffff0000aaaa
def w96 : Nat := 0xff003300ff003300
def w97 : Nat := 0xcccc0000cccc
def w98 : Nat := 0xfaa0faa0faa0faa
def w99 : Nat := 0xf0f00000f0f00000
def w100 : Nat := 0xccccc0c0ccccc0c0
def w101 : Nat := 0xff000f00ff000f00
def w102 : Nat := 0xf0f00000f0f0
def w103 : Nat := 0xc0c0c0c0c4c4c4c4
def w104 : Nat := 0xcccc00cccccc00cc
def w105 : Nat := 0xff00ffffaa00aaaa
def w106 : Nat := 0xcc00cc44cc44cc
def w107 : Nat := 0xff000055ff0000
def w108 : Nat := 0xaaaaaaaa
def w109 : Nat := 0xffeeffaaffeeffaa
def w110 : Nat := 0xffaaf0a0ffaaf0a0
def w111 : Nat := 0xfffaf0f0fffaf0f0
def w112 : Nat := 0xccee00aaccee00aa
def w113 : Nat := 0xff55f050ff55f050
def w114 : Nat := 0xffaaffaaff00ff00
def w115 : Nat := 0xeeeeaaaacccc0000
def w116 : Nat := 0xaaaaaaaa00000000
def w117 : Nat := 0xdddd5555cccc0000
def w118 : Nat := 0xff55ff55ff00ff00
def w119 : Nat := 0xff555555ff000000
def w120 : Nat := 0xff00ff0000000000
def w121 : Nat := 0xffccff00cccc0000
def w122 : Nat := 0xff000000ffff0000
def w123 : Nat := 0xffccff00ffccff00
def w124 : Nat := 0xf000ff00f000ff00
def w125 : Nat := 0xccccff00ccccff00
def w126 : Nat := 0xffccff00eeccaa00
def w127 : Nat := 0xfff00000fff00000
def w128 : Nat := 0xfff00000fff0
def w129 : Nat := 0xffaaafaaffaaafaa
def w130 : Nat := 0xfff00000ffa00000
def w131 : Nat := 0xfff00000ffa0
def w132 : Nat := 0xff330000bb330000
def w133 : Nat := 0xff00ff00ffaaffaa
def w134 : Nat := 0xffffffffff00ff00
def w135 : Nat := 0xffff0000ff000000
def w136 : Nat := 0xdddd0000cccc0000
def w137 : Nat := 0xddddddddcccccccc
def w138 : Nat := 0x88880000cccc0000
def w139 : Nat := 0xff550000ff000000
def w140 : Nat := 0xcccc4444cccc0000
def w141 : Nat := 0xffffffffeeeeaaaa
def w142 : Nat := 0xee00aa00ee00aa
def w143 : Nat := 0xdddd555500000000
def w144 : Nat := 0x5555555544440000
def w145 : Nat := 0x3322aaaa3322aaaa
def w146 : Nat := 0xff55555500000000
def w147 : Nat := 0xffffffffff000000
def w148 : Nat := 0xffff00ffff000000
def w149 : Nat := 0xaaffaaffaaaaaaaa
def w150 : Nat := 0x2222aaaa3322ffaa
def w151 : Nat := 0xff880000ff880000
def w152 : Nat := 0xffa0ffa0ffa0ffa0
def w153 : Nat := 0xffa00000ffa00000
def w154 : Nat := 0xffffffffa0a0a0a0
def w155 : Nat := 0x5f5f5f5f00000000
def w156 : Nat := 0xa0a0a0a0a0a0a0a0
def w157 : Nat := 0xffa0a0a0ffa0a0a0
def w158 : Nat := 0xffa0ffa0a0a0a0a0
def w159 : Nat := 0xffffa0a0a0a0a0a0
def w160 : Nat := 0xff50ff50ff50ff50
def w161 : Nat := 0xaf00af00af00af00
def w162 : Nat := 0xafaf0000afaf0000
def w163 : Nat := 0xff505050ff505050
def w164 : Nat := 0xbb330000bb330000
def w165 : Nat := 0xffffffffaa00aa00
def w166 : Nat := 0x55ff55ff00000000
def w167 : Nat := 0x55aa55aa55aa55aa
def w168 : Nat := 0xeeccaa00eeccaa00
def w169 : Nat := 0xbb33aa00bb33aa00
def w170 : Nat := 0xcc00cc00cc00cc00
def w171 : Nat := 0xf000f000f000f000
def w172 : Nat := 0xf000f000f000f00
def w173 : Nat := 0x3377000033770000
def w174 : Nat := 0xcc88ffaacc88ffaa
def w175 : Nat := 0x3322000033220000
def w176 : Nat := 0x50f0f00050f0f0
def w177 : Nat := 0xff550000ff550000
def w178 : Nat := 0x5555505055555050
def w179 : Nat := 0xff55ff55f050f050
def w180 : Nat := 0xff55ff55ff550000
def w181 : Nat := 0xcccccccccccc0000
def w182 : Nat := 0xff00ff00ff000000
def w183 : Nat := 0xffffffffaaaa0000
def w184 : Nat := 0x5555ffff00000000
def w185 : Nat := 0xcccc8888cccc8888
def w186 : Nat := 0xff00aa00ff00aa00
def w187 : Nat := 0xcccc4444cccc4444
def w188 : Nat := 0xff00ffaaff00ffaa
def w189 : Nat := 0xf5f5f0f0f5f5f0f0
def w190 : Nat := 0xa0a0f0f0a0a0f0f0
def w191 : Nat := 0xaa00ff00aa00ff00
def w192 : Nat := 0x88888888cccccccc
def w193 : Nat := 0xaa00aa00ff00ff00
def w194 : Nat := 0xaaaa0000ffff0000
def w195 : Nat := 0xffff000000000000
def w196 : Nat := 0xfff0fff0aaa0aaa0
def w197 : Nat := 0xf0fff0ffa0aaa0aa
def w198 : Nat := 0xfffff0f0aaaaa0a0
def w199 : Nat := 0xf000f00ff00ff00
def w200 : Nat := 0xf0f0000ffff0000
def w201 : Nat := 0xc0c0c0c0cccccccc
def w202 : Nat := 0xcc00cccccccccc
def w203 : Nat := 0xff0000ffff0000
def w204 : Nat := 0xff00ff00ff00
def w205 : Nat := 0xcccc0000cccccccc
def w206 : Nat := 0xff000000ff00ff00
def w207 : Nat := 0xeeaaeeaaeeaaeeaa
def w208 : Nat := 0x33ff000033ff0000
def w209 : Nat := 0xff330000ff330000
def w210 : Nat := 0xfaaafaaafaaafaaa
def w211 : Nat := 0xfff00000fff0000
def w212 : Nat := 0xccc0ccc0ccc0ccc0
def w213 : Nat := 0xfff0fff0fff0fff0
def w214 : Nat := 0xff0f0000ff0f0000
def w215 : Nat := 0xf000f000f000f0
def w216 : Nat := 0xafaaafaaafaaafaa
def w217 : Nat := 0xaaaafafaaaaafafa
def w218 : Nat := 0xff00fff0ff00fff0
def w219 : Nat := 0xf0f0ffffa0a0aaaa
def w220 : Nat := 0xf000f005f005f00
def w221 : Nat := 0xf0f00005f5f0000
def w222 : Nat := 0xfff0fff0ffa0ffa0
def w223 : Nat := 0xfffff0f0ffffa0a0
def w224 : Nat := 0xffffff00ffffff00
def w225 : Nat := 0xcccccc00cccccc00
def w226 : Nat := 0xffffff00aaaaaa00
def w227 : Nat := 0xaaaaffaaaaaaffaa
def w228 : Nat := 0x7777000033330000
def w229 : Nat := 0xdd55dd55cc00cc00
def w230 : Nat := 0xff00ff00
def w231 : Nat := 0x7777555533330000
def w232 : Nat := 0xf555f555f000f000
def w233 : Nat := 0xff00ff00f000f000
def w234 : Nat := 0xff00ff00ff0000
def w235 : Nat := 0xf5f5f5f5f0f0f0f0
def w236 : Nat := 0xf500f500f000f000
def w237 : Nat := 0xaa000000ff000000
def w238 : Nat := 0xffff5555ffff0000
def w239 : Nat := 0xff005500ff000000
def w240 : Nat := 0xff005500ff0000
def w241 : Nat := 0xaeaeaeaeaeaeaeae
def w242 : Nat := 0x5550555055505550
def w243 : Nat := 0x3333ffff00000000
def w244 : Nat := 0xffffff00000000
def w245 : Nat := 0xaa00aaaaaaaaaa
def w246 : Nat := 0x5555555555005500
def w247 : Nat := 0xaaaaaaaaffaaffaa
def w248 : Nat := 0xffffaaaaaaaaaaaa
def w249 : Nat := 0xfff0fff0ff00ff00
def w250 : Nat := 0xff33ff0033330000
def w251 : Nat := 0xff00ff00ff00ff0
def w252 : Nat := 0xf0fff0fff000f000
def w253 : Nat := 0xfffff0f0ff00f000
def w254 : Nat := 0xfff0f0f0ff000000
def w255 : Nat := 0xffff0000ffff00
def w256 : Nat := 0xf0a0f0a0a0a0a0a
def w257 : Nat := 0xff33000033330000
def w258 : Nat := 0xff00ffff00ff00
def w259 : Nat := 0xaa00aa00aaaaaa
def w260 : Nat := 0xff88ff88ff88ff88
def w261 : Nat := 0x7700770077007700
def w262 : Nat := 0x7777000077770000
def w263 : Nat := 0xffffffff88888888
def w264 : Nat := 0x7777777700000000
def w265 : Nat := 0xff44ff44ff44ff44
def w266 : Nat := 0xbb00bb00bb00bb00
def w267 : Nat := 0xbbbb0000bbbb0000
def w268 : Nat := 0x4444444444444444
def w269 : Nat := 0x5f005f005f005f00
def w270 : Nat := 0x5f5f00005f5f0000
def w271 : Nat := 0xf0f0f0f00000000
def w272 : Nat := 0xfafafafafafafafa
def w273 : Nat := 0xfa00fa00fa00fa00
def w274 : Nat := 0xfa00fa00fa00fa
def w275 : Nat := 0xc4c4c4c4c4c4c4c4
def w276 : Nat := 0xff0aff0aff0aff0a
def w277 : Nat := 0xf500f500f500f500
def w278 : Nat := 0xffffffff0a0a0a0a
def w279 : Nat := 0xf5f5f5f500000000
def w280 : Nat := 0xf0f0f0f000000000
def w281 : Nat := 0x5050505050505050
def w282 : Nat := 0x44cc44cc44cc44cc
def w283 : Nat := 0x55ff000055ff0000
def w284 : Nat := 0x55000000550000
def w285 : Nat := 0xcccccccc
def w286 : Nat := 0xfffffffff0f0f0f0
def w287 : Nat := 0xffffffffffff0000
def w288 : Nat := 0xffff0000
def w289 : Nat := 0x5500000055000000
def w290 : Nat := 0xaaff0000aaff0000
def w291 : Nat := 0xffaaff00ffaaff00
def w292 : Nat := 0x5500ff005500ff00
def w293 : Nat := 0xaaaa0000aaaa0000
def w294 : Nat := 0xffffaaaaffffaaaa
def w295 : Nat := 0xff00aa00ff00aa
def w296 : Nat := 0xff005500ff005500
def w297 : Nat := 0xffffffff0000aaaa
def w298 : Nat := 0xffff555500000000
def w299 : Nat := 0xff55ff00ff55ff00
def w300 : Nat := 0x55005500ff00ff00
def w301 : Nat := 0x55550000ffff0000
def w302 : Nat := 0xffff00000000
def w303 : Nat := 0xff00ff0055005500
def w304 : Nat := 0xffff000055550000
def w305 : Nat := 0xf0f0f0f0
def w306 : Nat := 0xa0a0a0a0f0f0f0f0
def w307 : Nat := 0xff0cff0cff0cff0c
def w308 : Nat := 0xf300f300f300f300
def w309 : Nat := 0xaaeeaaeeaaeeaaee
def w310 : Nat := 0xaaaaeeeeaaaaeeee
def w311 : Nat := 0xff00ffccff00ffcc
def w312 : Nat := 0xaaaaaaaaeeeeeeee
def w313 : Nat := 0xff00ff00ffccffcc
def w314 : Nat := 0xff00ff0033003300
def w315 : Nat := 0xffff000033330000
def w316 : Nat := 0xaafaaafaaafaaafa
def w317 : Nat := 0xff00f000ff00f0
def w318 : Nat := 0xafafaaaaafafaaaa
def w319 : Nat := 0xff0fff00ff0fff00
def w320 : Nat := 0xfafafafaaaaaaaaa
def w321 : Nat := 0x5555555550505050
def w322 : Nat := 0xff00ff00f000f0
def w323 : Nat := 0xaaaaaaaafafafafa
def w324 : Nat := 0xff00ff00fff0fff0
def w325 : Nat := 0xff00ff000f000f00
def w326 : Nat := 0xffff00000f0f0000
def w327 : Nat := 0xafafafafaaaaaaaa
def w328 : Nat := 0xff0fff0fff00ff00
def w329 : Nat := 0xf000f000ff00ff00
def w330 : Nat := 0x5555550055555500
def w331 : Nat := 0xaaffaaaaaaffaaaa
def w332 : Nat := 0xffff000000ff0000
def w333 : Nat := 0xffffff00ff00ff00
def w334 : Nat := 0x5555555555550000
def w335 : Nat := 0xaaaaaaaaffffaaaa
def w336 : Nat := 0xff00ff00ffffff00
def w337 : Nat := 0xff00ff000000ff00
def w338 : Nat := 0xaaaaffffaaaaaaaa
def w339 : Nat := 0xff00ffffff00ff00
def w340 : Nat := 0x8888888888888888
def w341 : Nat := 0xcccccccc00000000

def s0_T : Nat := 0xe2e2e2e2e2e2e2e2
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [0x2,0x20,0x40,0x80]
def s0_QM : List Nat := [0x1,0x4,0x8,0x10]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0xcacacacacacacaca
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [0x2,0x8,0x40,0x80]
def s1_QM : List Nat := [0x1,0x4,0x10,0x20]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [0x2,0x4,0x8,0x20]
def s2_QM : List Nat := [0x1,0x10,0x40,0x80]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0xd8d8d8d8d8d8d8d8
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4,6,7],[0,1,2,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [0x8,0x10,0x40,0x80]
def s3_QM : List Nat := [0x1,0x2,0x4,0x20]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 0x7272727272727272
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,4,5,6],[0,2,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [0x2,0x10,0x20,0x40]
def s4_QM : List Nat := [0x1,0x4,0x8,0x80]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 0xee20ee20ee20ee20
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,9,10,11,13,14,15],[0,1,2,3,4,6,7,8,12])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [0x20,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s5_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x100,0x1000]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 0xeea0eea0eea0eea0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,7,9,10,11,13,14,15],[0,1,2,3,4,6,8,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [0x20,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s6_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x1000]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0xe2aae2aae2aae2aa
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,10,14),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (0xff00ff00ff00ff00,3,[0,1,2],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,7,9,13,14,15],[0,2,4,6,8,10,11,12])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x2000,0x4000,0x8000]
def s7_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x800,0x1000]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0x0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 0xf088f088f088f088
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (0xcccccccccccccccc,3,[0,2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,7,12,13,14,15],[0,1,2,4,5,6,8,9,10,11])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [0x8,0x80,0x1000,0x2000,0x4000,0x8000]
def s8_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x800]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0x0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 0xf4ccf4ccf4ccf4cc
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,6,7,10,12,13,14,15],[0,1,4,5,8,9,11])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [0x4,0x8,0x40,0x80,0x400,0x1000,0x2000,0x4000,0x8000]
def s9_QM : List Nat := [0x1,0x2,0x10,0x20,0x100,0x200,0x800]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 0x232023202320232
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,4,5,9],[0,2,3,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [0x2,0x10,0x20,0x200]
def s10_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 0xa320a320a320a32
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],true) := mkSlice (w := 1) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(0x3333333333333333,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],true)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,9,11],[0,2,3,6,7,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [0x2,0x10,0x20,0x200,0x800]
def s11_QM : List Nat := [0x1,0x4,0x8,0x40,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[1,2,3,0]]
def s11_d_3 : List (List Nat) := [[w4,w1,w2,w3],[w0,w2,w3,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 2 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [0x3210]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 0xcd88cd88cd88cd88
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,7,8,10,11,14,15],[0,1,2,4,5,6,9,12,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [0x8,0x80,0x100,0x400,0x800,0x4000,0x8000]
def s12_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x200,0x1000,0x2000]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 0x7520752075207520
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,8,10,12,13,14],[0,1,2,3,4,6,7,9,11,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [0x20,0x100,0x400,0x1000,0x2000,0x4000]
def s13_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x200,0x800,0x8000]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0xf5e0f5e0f5e0f5e0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,6,7,8,10,12,13,14,15],[0,1,2,3,4,9,11])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [0x20,0x40,0x80,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s14_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x200,0x800]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 0xf7e2f7e2f7e2f7e2
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,5,6,7,8,9,10,12,13,14,15],[0,2,3,4,11])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [0x2,0x20,0x40,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s15_QM : List Nat := [0x1,0x4,0x8,0x10,0x800]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,0,1,3]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w6],[w7,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 4 [0x3210]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 0xfda8fda8fda8fda8
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,7,8,10,11,12,13,14,15],[0,1,2,4,6,9])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [0x8,0x20,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s16_QM : List Nat := [0x1,0x2,0x4,0x10,0x40,0x200]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0x0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 0x7f2a7f2a7f2a7f2a
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s17_B s4_B s4_L (by decide +kernel)
def s17_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14],[0,2,4,6,7,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [0x2,0x8,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s17_QM : List Nat := [0x1,0x4,0x10,0x40,0x80,0x8000]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 0x5d085d085d085d08
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,8,10,11,12,14],[0,1,2,4,5,6,7,9,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [0x8,0x100,0x400,0x800,0x1000,0x4000]
def s18_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x80,0x200,0x2000,0x8000]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [0x0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 0xfca0fca0fca0fca0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,7,10,11,12,13,14,15],[0,1,2,3,4,6,8,9])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 0xd180d180d180d180
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false) := mkSlice (w := 4) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true),(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[7,8,12,14,15],[0,1,2,3,4,5,6,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [0x80,0x100,0x1000,0x4000,0x8000]
def s20_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x200,0x400,0x800,0x2000]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,3,1]]
def s20_d_3 : List (List Nat) := [[w8,w0,w1,w2],[w0,w9,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 2 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 2) (nx := s20_x_3) (decHints s20_P 4 [0x3210]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 0xd1c0d1c0d1c0d1c0
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (0xff00ff00ff00ff00,3,[0,1,2],true) := mkSlice (w := 8) s21_B s2_B s2_L (by decide +kernel)
def s21_Z : List SliceD := [(0xff00ff00ff00ff00,3,[0,1,2],true)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,7,8,12,14,15],[0,1,2,3,4,5,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [0x40,0x80,0x100,0x1000,0x4000,0x8000]
def s21_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x200,0x400,0x800,0x2000]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0x0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 0xf380f380f380f380
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[7,8,9,12,13,14,15],[0,1,2,3,4,5,6,10,11])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def s22_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x400,0x800]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 0xdfcadfcadfcadfca
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (0xff00ff00ff00ff,3,[0,1,2],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (0x3333333333333333,3,[0,2,3],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
def s23_Z : List SliceD := [(0xff00ff00ff00ff,3,[0,1,2],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,8,9,10,11,12,14,15],[0,2,4,5,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [0x2,0x8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000]
def s23_QM : List Nat := [0x1,0x4,0x10,0x20,0x2000]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[2,0,1,3]]
def s23_d_3 : List (List Nat) := [[w0,w1,w2,w6],[w10,w0,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 4 [0x3210]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 0xfbc0fbc0fbc0fbc0
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,7,8,9,11,12,13,14,15],[0,1,2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def s24_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x400]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 0xee20a0a0ee20a0a0
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,1,5),(3,17,25),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (0xffff0000ffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s25_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s25_B s9_B s9_L (by decide +kernel)
def s25_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[5,7,13,15,21,25,26,27,29,30,31],[0,1,2,3,4,6,8,9,10,11,12,14,16,17,18,19,20,22,23,24,28])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x200000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s25_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x10000000]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,1]]
def s25_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 4 [0x1e021]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 0x8a0f0a008a0f0a
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,1,5),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s26_B s11_B s11_L (by decide +kernel)
def s26_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,8,9,10,11,17,19,23],[0,2,4,5,6,7,12,13,14,15,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [0x2,0x8,0x100,0x200,0x400,0x800,0x20000,0x80000,0x800000]
def s26_QM : List Nat := [0x1,0x4,0x10,0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x7e0]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 0xff75ee20ff75ee20
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false) := mkSlice (w := 4) s27_B s15_B s15_L (by decide +kernel)
def s27_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[5,9,10,11,13,14,15,16,18,20,21,22,24,25,26,27,28,29,30,31],[0,1,2,3,4,6,7,8,12,17,19,23])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [0x20,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s27_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x80,0x100,0x1000,0x20000,0x80000,0x800000]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x5e0]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 0x75f520a075f520a0
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,1,5),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (0xff00ff00ff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) s28_B s13_B s13_L (by decide +kernel)
def s28_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[5,7,13,16,18,20,21,22,23,24,26,28,29,30],[0,1,2,3,4,6,8,9,10,11,12,14,15,17,19,25,27,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [0x20,0x80,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s28_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x20000,0x80000,0x2000000,0x8000000,0x80000000]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0x0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 0xfff0eea0fff0eea0
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (0xffff0000ffff,4,[0,1,2,3],false) := mkSlice (w := 0) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(0xffff0000ffff,4,[0,1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,9,10,11,13,14,15,20,21,22,23,24,25,26,27,28,29,30,31],[0,1,2,3,4,6,8,12,16,17,18,19])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [0x20,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x1000,0x10000,0x20000,0x40000,0x80000]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0x0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 0xf505e000f505e000
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
def s30_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[13,14,15,16,18,24,26,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,17,19,20,21,22,23,25,27])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x9e0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 0xf7ffe2aaf7ffe2aa
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,10,14),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) s31_B s15_B s15_L (by decide +kernel)
def s31_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,9,13,14,15,16,17,18,19,20,21,22,23,24,25,26,28,29,30,31],[0,2,4,6,8,10,11,12,27])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [0x2,0x8,0x20,0x80,0x200,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s31_QM : List Nat := [0x1,0x4,0x10,0x40,0x100,0x400,0x800,0x1000,0x8000000]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 511 23 9 512 (ofL [18049651735527937,144397213884223496,2256206466940992,262657]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [0x8e0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 0xfdcda888fdcda888
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) s32_B s20_B s20_L (by decide +kernel)
def s32_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[3,7,11,13,15,16,18,19,22,23,24,26,27,28,29,30,31],[0,1,2,4,5,6,8,9,10,12,14,17,20,21,25])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [0x8,0x80,0x800,0x2000,0x8000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x4000,0x20000,0x100000,0x200000,0x2000000]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [0x5e0]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 0xf5cdf088f5cdf088
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (0xffff0000ffff0000,5,[0,1,2,3],true) := mkSlice (w := 16) s33_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) s33_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (0xff00ff00ff00ff,4,[0,1,2,4],false) := mkSlice (w := 0) s33_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) s33_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s33_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (0x5555555555555555,4,[1,2,3,4],false) := mkSlice (w := 0) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (0xcccc0000cccc,3,[0,2,3],false) := mkSlice (w := 2) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false) := mkSlice (w := 2) s33_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_8 : SliceProp true s33_R s33_T (0x3333000033330000,3,[0,2,3],true) := mkSlice (w := 16) s33_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_9 : SliceProp true s33_R s33_T (0x1111111111111111,3,[2,3,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_10 : SliceProp true s33_R s33_T (0xaaaa0000aaaa0000,3,[1,2,3],false) := mkSlice (w := 17) s33_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_11 : SliceProp true s33_R s33_T (0xf000f000f000f,3,[0,1,4],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
def s33_Z : List SliceD := [(0xffff0000ffff0000,5,[0,1,2,3],true),(0xcccccccccccccccc,5,[0,2,3,4],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcccc0000cccc,3,[0,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0x3333000033330000,3,[0,2,3],true),(0x1111111111111111,3,[2,3,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf000f000f000f,3,[0,1,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_11
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[3,7,12,13,14,15,16,18,19,22,23,24,26,28,29,30,31],[0,1,2,4,5,6,8,9,10,11,17,20,21,25,27])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [0x8,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s33_QM : List Nat := [0x1,0x2,0x4,0x10,0x20,0x40,0x100,0x200,0x400,0x800,0x20000,0x100000,0x200000,0x2000000,0x8000000]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 12 12 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,1,2,5,10,3,6,9,4,8,7,12,13,11]]
def s33_d_5 : List (List Nat) := [[w12,w0,w1,w2,w3],[w13,w0,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 16 [0xa279118876346300]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 2 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 2) (nx := s33_x_5) (decHints s33_P 25 [0xb2e0234253451e1,0xe0252b21e011b5e1,0x5]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 0xffcfa000ffcfa000
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,20,22),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (0x3333333333333333,4,[0,2,3,4],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) s34_B s24_B s24_L (by decide +kernel)
def s34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[13,15,16,17,18,19,22,23,24,25,26,27,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,20,21])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s34_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x100000,0x200000]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,3,2,1,4,5,6]]
def s34_d_3 : List (List Nat) := [[w14,w2,w5,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 1 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w14,w1,w2,w3,w11],[w15,w1,w2,w3,w11],[w0,w2,w3,w5,w11],[w16,w0,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 1) (nx := s34_x_3) (decHints s34_P 2 [0x11]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 4 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 4) (nx := s34_x_4) (decHints s34_P 14 [0x633500422100]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def stop_T : Nat := 0xff75f0f5ee20a0a0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,1,5),(3,17,25),(4,7,23),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (0xffffffff00000000,6,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x3333333333333333,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xffffffff,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x5555555555555555,6,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xff00ff00ff00ff00,5,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,5,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (0xcccccccc00000000,5,[0,2,3,4],true) := mkSlice (w := 34) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[0,1,3,5],false) := mkSlice (w := 20) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,5,[0,3,4,5],false) := mkSlice (w := 6) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xcccccccc,4,[0,2,3,4],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (0x3333000033330000,4,[0,2,3,5],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (0xaaaaaaaa,4,[1,2,3,4],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (0xf000f000f000f0,4,[0,1,4,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[0,2,4,5],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xffff0000,4,[0,1,2,3],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0x5500550055005500,4,[1,2,4,5],false) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x3333333300000000,4,[0,2,3,4],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (0xff00ff00,4,[0,1,2,4],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[1,2,3,4],false) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xf0f0f0f0,4,[0,1,3,4],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (0x333300003333,4,[0,2,3,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xcccc0000cccc,4,[0,2,3,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0x4444444444444444,4,[2,3,4,5],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (0xff000000ff0000,4,[0,1,2,5],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf0f00000f0f0000,4,[0,1,3,5],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (0xf0000000f00000,3,[0,1,5],false) := mkSlice (w := 20) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (0x33000000330000,3,[0,2,5],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (0x8888888800000000,3,[2,3,4],false) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (0x404040404040404,3,[3,4,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (0xf0f00000,3,[0,1,3],false) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (0x88888888,3,[2,3,4],false) := mkSlice (w := 3) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (0x303030300000000,3,[0,3,4],true) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (0x3300000033,3,[0,2,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (0xc000c000c000c0,3,[0,4,5],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (0xcc000000cc,3,[0,2,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (0xc0c0c0c0,3,[0,3,4],false) := mkSlice (w := 6) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(0xcccccccccccccccc,7,[0,2,3,4,5],false),(0xffffffff00000000,6,[0,1,2,3,4],true),(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xffffffff,6,[0,1,2,3,4],false),(0x5555555555555555,6,[1,2,3,4,5],false),(0xff00ff00ff00ff00,5,[0,1,2,4,5],false),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xcccccccc00000000,5,[0,2,3,4],true),(0x303030303030303,5,[0,3,4,5],false),(0xf0f00000f0f00000,5,[0,1,3,5],false),(0xc0c0c0c0c0c0c0c0,5,[0,3,4,5],false),(0xcccccccc,4,[0,2,3,4],false),(0x3333000033330000,4,[0,2,3,5],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xf000f000f000f0,4,[0,1,4,5],false),(0xcc00cc00cc00cc,4,[0,2,4,5],false),(0xffff0000,4,[0,1,2,3],false),(0x5500550055005500,4,[1,2,4,5],false),(0x3333333300000000,4,[0,2,3,4],true),(0xff00ff00,4,[0,1,2,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4,5],false),(0x505050505050505,4,[1,3,4,5],false),(0xaaaaaaaa00000000,4,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x333300003333,4,[0,2,3,5],false),(0xcccc0000cccc,4,[0,2,3,5],false),(0x4444444444444444,4,[2,3,4,5],false),(0xff000000ff0000,4,[0,1,2,5],false),(0xf0f00000f0f0000,4,[0,1,3,5],false),(0xf0000000f00000,3,[0,1,5],false),(0x33000000330000,3,[0,2,5],false),(0x8888888800000000,3,[2,3,4],false),(0x404040404040404,3,[3,4,5],false),(0xf0f00000,3,[0,1,3],false),(0x88888888,3,[2,3,4],false),(0x303030300000000,3,[0,3,4],true),(0x3300000033,3,[0,2,5],false),(0xc000c000c000c0,3,[0,4,5],false),(0xcc000000cc,3,[0,2,5],false),(0xc0c0c0c0,3,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(0,[(3,0,4)]),(5,[(3,0,4)]),(11,[(0,1,2)]),(4,[(1,0,4)]),(7,[(1,1,3)]),(12,[(1,0,3)]),(11,[(3,0,3)]),(7,[(0,0,3)]),(1,[(2,0,3)]),(10,[(2,0,2)]),(7,[(3,1,4)]),(13,[(1,0,3)]),(7,[(2,0,4)]),(0,[(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,13,15,21,25,26,27,29,30,31,32,34,36,37,38,39,44,45,46,47,48,50,52,53,54,56,57,58,59,60,61,62,63],[0,1,2,3,4,6,8,9,10,11,12,14,16,17,18,19,20,22,23,24,28,33,35,40,41,42,43,49,51,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [0x20,0x80,0x2000,0x8000,0x200000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM : List Nat := [0x1,0x2,0x4,0x8,0x10,0x40,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x10000000,0x200000000,0x800000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x2000000000000,0x8000000000000,0x80000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 57 57 1073741823 34 30 1073741824 (ofL [1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825,1073741825]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,1,7,16,10,6,3,5,12,4,11,19,0,20,8,9],[27,24,18,21,34,38,48,36,26,14,15,22,17,13,30,29],[44,46,50,25,35,32,33,43,39,49,45,31,28,51,42,86],[100,134,57,58,93,59,153,202,65,71,85,90,60,64,69,70],[72,96,101,129,220,247,63,78,97,104,105,106,112,132,292,62],[66,73,77,79,80,83,89,94,95,102,111,130,137,52,61,68],[74,76,81,82,87,88,92,99,103,108,120,121,133,135,136,142],[145,155,180,230,306,307,67,75,84,91,98,107,109,110,113,118],[119,123,126,128,131,143,151,154,156,253,321,379,114,122,125,140],[141,148,150,160,162,222,245,251,252,315,117,139,144,146,152,157],[158,159,23,161,164,171,174,175,205,217,218,219,243,246,249,250],[257,258,271,282,283,284,285,287,313,314,318,319,320,322,359,371],[115,116,124,127,138,147,167,169,170,173,185,189,196,208,212,213],[221,224,225,229,231,232,237,241,244,248,254,255,262,268,269,270],[274,276,277,281,286,289,290,311,316,317,327,338,339,342,343,346],[348,349,350,351,352,353,354,355,356,358,360,361,366,367,368,370],[372,373,381,387,391,392,396,442,40,149,166]]
def stop_d_2 : List (List Nat) := [[w17,w18,w19],[w20,w18,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w21,w22,w18,w19],[w23,w22,w2,w19],[w1,w24,w18,w19],[w25,w24,w18,w19],[w25,w26,w6,w19],[w17,w3,w11,w19],[w27,w18,w6,w19],[w28,w18,w6,w19],[w29,w25,w2,w19],[w30,w26,w6,w31],[w32,w0,w33,w31],[w0,w20,w18,w31],[w34,w35,w18,w19],[w36,w30,w3,w26],[w37,w0,w26,w38],[w0,w39,w26,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 4 [0x8d8d7d7d]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 16 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w32,w0,w2,w18,w19],[w21,w22,w3,w11,w19],[w22,w2,w18,w6,w19],[w21,w40,w18,w11,w19],[w23,w40,w2,w11,w19],[w41,w2,w18,w6,w19],[w1,w24,w3,w11,w19],[w34,w1,w18,w6,w19],[w25,w42,w18,w6,w19],[w25,w24,w3,w11,w19],[w34,w25,w18,w6,w19],[w32,w2,w18,w6,w19],[w32,w2,w3,w43,w19],[w25,w44,w18,w6,w19],[w21,w25,w18,w6,w19],[w21,w25,w3,w43,w19],[w25,w2,w45,w6,w19],[w25,w46,w18,w6,w19],[w27,w3,w6,w11,w19],[w47,w25,w18,w6,w19],[w25,w3,w6,w48,w19],[w23,w25,w2,w3,w19],[w25,w18,w6,w48,w19],[w49,w25,w18,w6,w19],[w23,w25,w2,w18,w19],[w23,w25,w2,w6,w19],[w25,w2,w50,w6,w19],[w51,w25,w2,w6,w19],[w25,w2,w18,w52,w19],[w25,w2,w18,w6,w19],[w25,w2,w3,w53,w19],[w25,w2,w54,w6,w19],[w25,w2,w55,w6,w19],[w21,w1,w18,w43,w19],[w21,w22,w3,w43,w19],[w56,w2,w18,w6,w19],[w1,w2,w18,w57,w19],[w23,w1,w2,w43,w19],[w29,w1,w2,w11,w19],[w58,w2,w18,w6,w19],[w59,w2,w18,w6,w19],[w32,w36,w0,w2,w18],[w0,w60,w2,w3,w43],[w32,w0,w2,w18,w31],[w21,w0,w22,w18,w31],[w23,w0,w22,w2,w31],[w0,w1,w24,w18,w31],[w34,w30,w18,w6,w31],[w25,w2,w18,w6,w61],[w32,w0,w42,w18,w31],[w0,w25,w24,w18,w31],[w34,w32,w0,w18,w31],[w0,w25,w26,w6,w31],[w62,w0,w25,w2,w31],[w32,w0,w44,w18,w31],[w21,w32,w0,w18,w31],[w63,w32,w0,w18,w31],[w64,w32,w0,w18,w31],[w32,w0,w2,w45,w31],[w32,w0,w3,w48,w31],[w32,w0,w18,w48,w31],[w49,w32,w0,w18,w31],[w28,w0,w18,w6,w31],[w0,w25,w3,w48,w65],[w34,w30,w3,w66,w11],[w67,w46,w3,w68,w11],[w25,w46,w3,w68,w11],[w69,w27,w3,w11,w19],[w69,w25,w3,w48,w19],[w70,w69,w25,w2,w19],[w0,w25,w3,w71,w31],[w34,w35,w3,w11,w19],[w34,w72,w0,w18,w19],[w0,w25,w3,w26,w19],[w35,w25,w2,w18,w19],[w0,w25,w3,w73,w19],[w0,w25,w46,w3,w74],[w0,w27,w18,w3,w19],[w25,w3,w75,w48,w19],[w76,w25,w3,w48,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 16) (nx := stop_x_3) (decHints stop_P 38 [0xfadad8d7d8d7d7d,0xfb0f41f7d10f32f1,0xd8d7d7ddd8d20fb0,0x51f10f51fad8d7dd,0xcbdd20f42fb3f32f,0xb0f30f32f30f30f]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w28,w0,w18,w3,w19],[w0,w25,w3,w71,w19],[w77,w36,w3,w11,w78],[w34,w36,w30,w18,w3],[w79,w34,w36,w30,w3],[w36,w25,w30,w3,w48],[w80,w72,w36,w2,w18],[w80,w36,w25,w3,w48],[w34,w72,w36,w0,w18],[w36,w0,w25,w3,w26],[w28,w36,w0,w18,w3],[w0,w30,w3,w26,w31],[w0,w25,w81,w48,w31],[w0,w25,w3,w48,w61],[w34,w0,w35,w18,w31],[w0,w3,w26,w31,w38],[w37,w34,w0,w18,w38],[w28,w0,w3,w26,w31],[w37,w0,w25,w26,w31],[w34,w0,w39,w18,w31],[w82,w0,w25,w48,w31],[w0,w25,w3,w48,w83],[w28,w0,w18,w84,w31],[w25,w85,w18,w52,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 16) (nx := stop_x_3) (decHints stop_P 14 [0xf51f40f40fcb20f,0xd50facedaced30f4,0x50fe]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 104 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w1,w3,w86,w11,w31],[w32,w0,w2,w3,w11,w19],[w0,w25,w2,w18,w6,w19],[w0,w25,w2,w3,w43,w19],[w0,w22,w2,w3,w43,w19],[w25,w2,w18,w6,w31,w19],[w22,w2,w3,w6,w11,w19],[w21,w40,w2,w3,w11,w19],[w21,w40,w3,w11,w19],[w40,w2,w18,w6,w11,w19],[w41,w2,w3,w6,w11,w19],[w87,w2,w18,w6,w11,w19],[w1,w42,w3,w6,w11,w19],[w34,w1,w3,w6,w11,w19],[w25,w1,w2,w18,w6,w19],[w25,w42,w3,w6,w11,w19],[w34,w25,w3,w6,w11,w19],[w32,w2,w3,w6,w11,w19],[w25,w44,w3,w6,w11,w19],[w21,w25,w3,w6,w11,w19],[w25,w2,w3,w6,w88,w19],[w89,w25,w2,w3,w6,w19],[w25,w46,w3,w6,w11,w19],[w47,w25,w3,w6,w11,w19],[w25,w2,w18,w3,w6,w19],[w25,w2,w18,w6,w11,w19],[w25,w2,w18,w6,w19],[w79,w25,w2,w3,w6,w19],[w90,w25,w2,w6,w11,w19],[w25,w2,w91,w6,w11,w19],[w92,w25,w2,w6,w11,w19],[w25,w2,w3,w43,w6,w19],[w93,w25,w2,w3,w6,w19],[w25,w2,w3,w52,w11,w19],[w25,w2,w3,w6,w94,w19],[w95,w25,w2,w3,w6,w19],[w25,w2,w3,w6,w11,w19],[w1,w2,w96,w6,w11,w19],[w97,w1,w2,w18,w6,w19],[w16,w2,w18,w6,w11,w19],[w90,w16,w2,w6,w11,w19],[w98,w1,w2,w3,w11,w19],[w21,w1,w44,w3,w11,w19],[w1,w44,w18,w6,w11,w19],[w21,w1,w2,w3,w43,w19],[w21,w1,w18,w6,w11,w19],[w21,w1,w3,w43,w11,w19],[w21,w1,w3,w43,w19],[w1,w99,w2,w18,w6,w19],[w100,w2,w3,w6,w11,w19],[w1,w2,w45,w6,w11,w19],[w56,w2,w3,w6,w11,w19],[w1,w2,w101,w6,w11,w19],[w1,w2,w3,w57,w11,w19],[w102,w1,w2,w18,w6,w19],[w47,w1,w46,w3,w6,w11],[w1,w46,w18,w6,w11,w19],[w90,w1,w46,w6,w11,w19],[w103,w2,w3,w6,w11,w19],[w47,w103,w3,w6,w11,w19],[w47,w1,w18,w6,w11,w19],[w90,w47,w1,w6,w11,w19],[w1,w3,w6,w48,w11,w19],[w49,w1,w3,w6,w11,w19],[w23,w1,w2,w3,w11,w19],[w1,w18,w6,w48,w11,w19],[w49,w1,w18,w6,w11,w19],[w23,w1,w2,w18,w11,w19],[w23,w1,w2,w6,w11,w19],[w1,w2,w50,w6,w11,w19],[w51,w1,w2,w6,w11,w19],[w1,w2,w18,w43,w6,w19],[w93,w1,w2,w18,w6,w19],[w1,w2,w18,w52,w11,w19],[w1,w2,w18,w6,w94,w19],[w95,w1,w2,w18,w6,w19],[w104,w2,w3,w6,w11,w19],[w1,w2,w18,w6,w11,w19],[w1,w2,w3,w53,w11,w19],[w1,w2,w105,w6,w11,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 104) (nx := stop_x_4) (decHints stop_P 112 [0xad8d7b0bbb7d7dfc,0xfad332b10f9b8d33,0xfb0f41f41f32f10,0xf42fb3f51fdd20f2,0xf61f50fed8d40f30,0xddc0f71f62fc3f52,0xf91f81f42fadb3f,0xf82f72f62f52fed4,0x4d92f4d0bfdd3fa1,0x4d4d50f30fa2fa1f,0xf40f0e4db1fa1ffd,0xf9b50f8d00fed10,0x32b00f9be3f332b0,0x2f9db2f9db2f61f3,0x91f81fc0f71f62f5,0xfa1fc1f82f32f72f,0x60fc1f00fadd3fd1,0x92f4dd0ffd]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w90,w1,w2,w52,w11,w19],[w106,w2,w3,w6,w11,w19],[w106,w2,w91,w6,w11,w19],[w107,w1,w2,w6,w11,w19],[w1,w2,w54,w6,w11,w19],[w93,w1,w2,w3,w43,w19],[w22,w2,w3,w43,w6,w19],[w58,w2,w3,w6,w11,w19],[w93,w58,w2,w3,w6,w19],[w59,w2,w3,w6,w11,w19],[w1,w2,w55,w6,w11,w19],[w108,w25,w2,w18,w6,w31],[w32,w36,w0,w2,w3,w11],[w36,w0,w25,w2,w18,w6],[w36,w0,w25,w2,w3,w43],[w36,w0,w22,w2,w3,w43],[w32,w0,w2,w3,w11,w31],[w21,w0,w22,w3,w11,w31],[w0,w22,w2,w18,w6,w31],[w21,w0,w40,w18,w11,w31],[w23,w0,w40,w2,w11,w31],[w0,w41,w44,w3,w11,w31],[w0,w41,w2,w18,w6,w31],[w93,w0,w41,w2,w3,w31],[w93,w87,w0,w2,w18,w31],[w93,w32,w0,w2,w3,w31],[w0,w1,w24,w3,w11,w31],[w34,w0,w1,w18,w6,w31],[w32,w0,w1,w2,w18,w31],[w34,w30,w3,w6,w11,w31],[w25,w30,w2,w18,w6,w31],[w25,w2,w3,w6,w11,w61],[w80,w25,w2,w18,w6,w31],[w32,w0,w42,w3,w11,w31],[w0,w25,w42,w18,w6,w31],[w0,w25,w24,w3,w11,w31],[w34,w32,w0,w3,w11,w31],[w34,w0,w25,w18,w6,w31],[w0,w25,w2,w18,w109,w31],[w32,w0,w25,w2,w18,w31],[w32,w0,w44,w3,w11,w31],[w21,w32,w0,w3,w11,w31],[w32,w0,w2,w18,w6,w31],[w32,w0,w2,w3,w43,w31],[w63,w32,w0,w3,w11,w31],[w64,w32,w0,w3,w11,w31],[w32,w0,w2,w3,w88,w31],[w89,w32,w0,w2,w3,w31],[w32,w0,w2,w18,w3,w31],[w32,w0,w2,w18,w11,w31],[w32,w0,w2,w18,w31],[w79,w32,w0,w2,w3,w31],[w90,w32,w0,w2,w11,w31],[w0,w25,w44,w18,w6,w31],[w0,w25,w44,w3,w43,w31],[w21,w0,w25,w18,w6,w31],[w21,w0,w25,w3,w43,w31],[w0,w25,w2,w45,w6,w31],[w0,w25,w2,w3,w110,w31],[w0,w25,w3,w6,w48,w31],[w23,w0,w25,w2,w3,w31],[w0,w25,w18,w6,w48,w31],[w49,w0,w25,w18,w6,w31],[w23,w0,w25,w2,w18,w31],[w23,w0,w25,w2,w6,w31],[w0,w25,w2,w18,w6,w31],[w0,w25,w2,w3,w53,w31],[w0,w22,w44,w3,w43,w31],[w21,w0,w1,w18,w43,w31],[w21,w0,w22,w3,w43,w31],[w0,w56,w2,w18,w6,w31],[w0,w1,w2,w18,w57,w31],[w23,w0,w1,w2,w43,w31],[w0,w58,w2,w18,w6,w31],[w0,w22,w2,w3,w111,w31],[w0,w25,w2,w18,w3,w65],[w79,w0,w25,w2,w3,w65],[w0,w1,w3,w48,w11,w65],[w25,w30,w2,w3,w66,w11],[w34,w0,w25,w3,w66,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 104) (nx := stop_x_4) (decHints stop_P 126 [0x60fade3f30f2ba2f,0x4df3f4db1fd0f60f,0xd70f8d5dc2fcbf3f,0xf70f10fe1f70f5da,0xd5ddcf5d41fe1f32,0xf720fd2fd2fb0f5,0xfdd01ff0ff0fe0fe,0xf14fe2f04f51f801,0x4f85de2fb3fe0f04,0x2f11ff1fe2f01f82,0xf34f5d30f11ff1f4,0x7d15f34f68f58f15,0x40f5d5d44ff5ff3f,0x850f11f70fed8f1f,0xc68f5b71f858f61f,0x854ff5f81fc0f88f,0x1f82f72f844f91f8,0xf70f00f92f85d4de,0x1fc1f9d8b2f70fe3,0x3ff2ff2f85d60fe,0x3f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w0,w25,w2,w18,w3,w66],[w67,w2,w3,w68,w11,w19],[w25,w2,w3,w68,w11,w19],[w1,w46,w3,w68,w11],[w69,w1,w42,w3,w11,w19],[w69,w25,w42,w3,w11,w19],[w69,w34,w25,w3,w11,w19],[w69,w25,w2,w3,w88,w19],[w69,w89,w25,w2,w3,w19],[w69,w25,w46,w3,w11,w19],[w69,w47,w25,w3,w11,w19],[w69,w25,w2,w18,w3,w19],[w79,w69,w25,w2,w3,w19],[w69,w25,w2,w3,w94,w19],[w95,w69,w25,w2,w3,w19],[w69,w100,w2,w3,w11,w19],[w69,w103,w2,w3,w11,w19],[w69,w47,w103,w3,w11,w19],[w69,w1,w3,w48,w11,w19],[w69,w104,w2,w3,w11,w19],[w69,w106,w2,w3,w11,w19],[w70,w69,w1,w2,w11,w19],[w69,w59,w2,w3,w11,w19],[w34,w0,w112,w3,w11,w31],[w69,w34,w30,w3,w11,w31],[w0,w25,w2,w3,w113,w31],[w69,w0,w25,w3,w48,w31],[w8,w0,w25,w2,w18,w19],[w8,w36,w0,w25,w2,w18],[w0,w25,w2,w18,w114,w31],[w36,w0,w25,w2,w18,w3],[w34,w0,w115,w3,w11,w31],[w34,w116,w30,w3,w11,w31],[w0,w117,w2,w3,w11,w19],[w36,w0,w25,w2,w3,w94],[w25,w2,w3,w118,w11,w19],[w36,w25,w2,w18,w3,w19],[w1,w2,w3,w119,w11,w19],[w0,w25,w3,w48,w31,w19],[w51,w0,w25,w2,w3,w31],[w0,w25,w2,w18,w120,w19],[w37,w0,w25,w2,w18,w19],[w92,w0,w25,w2,w18,w31],[w0,w25,w2,w3,w74,w31],[w0,w2,w3,w121,w11,w19],[w0,w25,w2,w122,w3,w19],[w0,w1,w3,w73,w11,w31],[w0,w1,w3,w71,w11,w31],[w34,w0,w1,w18,w3,w19],[w79,w34,w0,w1,w3,w19],[w34,w0,w30,w3,w11,w19],[w0,w25,w42,w18,w3,w19],[w34,w72,w0,w3,w11,w19],[w34,w0,w25,w18,w3,w19],[w79,w34,w0,w25,w3,w19],[w0,w25,w2,w18,w123,w19],[w35,w25,w2,w3,w11,w19],[w72,w0,w25,w2,w18,w19],[w0,w25,w2,w45,w3,w19],[w0,w25,w124,w2,w3,w19],[w0,w25,w46,w18,w3,w19],[w79,w0,w25,w46,w3,w19],[w0,w27,w3,w11,w19],[w47,w0,w25,w18,w3,w19],[w25,w2,w3,w75,w11,w19],[w25,w2,w18,w3,w75,w19],[w76,w25,w2,w18,w3,w19],[w0,w25,w18,w3,w48,w19],[w0,w25,w3,w48,w19],[w49,w0,w25,w18,w3,w19],[w0,w25,w2,w50,w3,w19],[w51,w0,w25,w2,w3,w19],[w0,w25,w2,w18,w91,w19],[w92,w0,w25,w2,w18,w19],[w0,w25,w125,w2,w3,w19],[w0,w25,w2,w18,w3,w19],[w0,w25,w2,w3,w74,w19],[w0,w2,w3,w126,w11,w19],[w0,w25,w2,w54,w3,w19],[w70,w0,w25,w2,w3,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 104) (nx := stop_x_4) (decHints stop_P 107 [0x64f25f9c64f25fcb,0xd92f78f64f6b6b9c,0xd1f35f74fc0f35f4,0x5fcbf2f803f5b74f,0xfcbcb0b0b5ccb4d3,0xf88fdbfc0bfd8888,0x2f80f84fbbdd5c20,0x94f94f84f80fb3f0,0x3f21f52fbb61f80f,0xb8bcb78fc3fabab1,0xfbb6d8b8bbb6d1ea,0xf23f33f4d4d23f62,0xcb35f71f12f81f33,0xbbb98fbb9cbbbbcb,0xdd3fbbbb4a1f91fb,0xbba2f413fbb4d0bf,0x74f]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w0,w25,w2,w55,w3,w19],[w0,w1,w46,w3,w127,w19],[w128,w0,w1,w46,w3,w19],[w0,w56,w2,w18,w3,w19],[w1,w2,w101,w129,w11,w19],[w0,w1,w46,w3,w130,w19],[w131,w0,w1,w46,w3,w19],[w0,w1,w3,w73,w11,w19],[w0,w1,w46,w3,w11,w74],[w1,w3,w75,w48,w11,w19],[w49,w1,w3,w75,w11,w19],[w76,w1,w3,w48,w11,w19],[w0,w1,w3,w71,w11,w19],[w0,w59,w2,w18,w3,w19],[w106,w2,w3,w52,w11,w19],[w0,w2,w3,w132,w11,w19],[w0,w25,w2,w18,w133,w31],[w108,w0,w25,w3,w48,w31],[w34,w0,w117,w3,w11,w31],[w0,w117,w2,w18,w3,w31],[w0,w117,w2,w3,w11,w134],[w34,w36,w30,w3,w11,w31],[w80,w36,w2,w3,w11,w38],[w34,w36,w0,w3,w11,w38],[w36,w0,w25,w2,w3,w135],[w36,w136,w2,w3,w11,w78],[w80,w36,w136,w2,w3,w11],[w77,w36,w0,w136,w3,w11],[w36,w0,w136,w2,w18,w3],[w0,w137,w2,w3,w119,w11],[w36,w138,w0,w2,w18,w3],[w0,w117,w2,w3,w118,w11],[w36,w0,w25,w2,w3,w139],[w36,w0,w140,w2,w18,w3],[w34,w36,w0,w1,w18,w3],[w79,w34,w36,w0,w1,w3],[w36,w117,w30,w2,w3,w11],[w80,w36,w117,w2,w3,w11],[w34,w36,w0,w117,w3,w11],[w36,w117,w2,w3,w11,w141],[w36,w0,w117,w2,w18,w3],[w34,w36,w0,w30,w3,w11],[w34,w36,w30,w3,w11],[w36,w30,w2,w3,w123,w11],[w36,w25,w30,w2,w18,w3],[w79,w36,w25,w30,w2,w3],[w80,w72,w36,w2,w3,w11],[w80,w36,w25,w2,w18,w3],[w79,w80,w36,w25,w2,w3],[w36,w0,w25,w42,w18,w3],[w34,w72,w36,w0,w3,w11],[w34,w36,w0,w25,w18,w3],[w79,w34,w36,w0,w25,w3],[w36,w0,w25,w2,w18,w123],[w72,w36,w0,w25,w2,w18],[w36,w0,w25,w2,w45,w3],[w36,w0,w25,w124,w2,w3],[w36,w0,w25,w18,w3,w48],[w36,w0,w25,w3,w48],[w49,w36,w0,w25,w18,w3],[w36,w0,w25,w125,w2,w3],[w36,w0,w56,w2,w18,w3],[w37,w34,w0,w1,w18,w31],[w34,w0,w30,w18,w3,w31],[w79,w34,w0,w30,w3,w31],[w79,w142,w0,w25,w2,w31],[w0,w25,w30,w3,w48,w31],[w0,w25,w2,w18,w81,w31],[w0,w25,w2,w18,w3,w61],[w79,w0,w25,w2,w3,w61],[w0,w25,w143,w2,w18,w3],[w80,w72,w0,w2,w18,w31],[w80,w0,w25,w3,w48,w31],[w34,w0,w35,w3,w11,w31],[w34,w72,w0,w18,w31],[w34,w144,w0,w3,w11,w31],[w34,w0,w18,w3,w31,w38],[w79,w34,w0,w3,w31,w38],[w37,w34,w0,w3,w11,w38],[w0,w25,w3,w26,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 104) (nx := stop_x_4) (decHints stop_P 120 [0x13f21fbbb2fbbb1f,0xbbd0f98fdb33f23f,0xbcb06f06f8b8b7cb,0xb5c8b8b5ccbcb0bc,0xb55f45f5c8b1eecc,0xfa4f55f43f9b45f9,0x45f26f53fcb16fa4,0x8fcb53fa4f55f53f,0xb16f43fcbcbbbcba,0xfe0f65f0ecb9c1ec,0xd43f24fac55fac45,0xf5dcb75ff0f8ecf5,0xf16fcb75f7becfa4,0xb4f0e5bfc88b4f84,0xcbd36f8b53f80fac,0xfbc14f5b65fbd5ba,0xf885bac0e5b26f02,0x63fbc0dfc5b36fc4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w37,w34,w0,w25,w18,w31],[w34,w0,w39,w3,w11,w31],[w0,w35,w25,w2,w18,w31],[w0,w25,w3,w48,w31,w38],[w37,w0,w25,w2,w18,w38],[w82,w0,w25,w2,w18,w31],[w145,w0,w2,w18,w3,w31],[w0,w25,w3,w75,w48,w31],[w0,w25,w2,w18,w3,w83],[w0,w25,w2,w18,w3,w146],[w76,w0,w25,w3,w48,w31],[w28,w0,w18,w3,w31],[w0,w25,w3,w48,w31,w147],[w0,w25,w3,w48,w31,w134],[w49,w37,w0,w25,w18,w31],[w0,w25,w2,w18,w52,w31],[w25,w2,w18,w52,w31],[w0,w25,w2,w3,w148,w31],[w0,w149,w25,w2,w18,w31],[w0,w25,w39,w2,w18,w31],[w0,w25,w2,w18,w148,w31],[w25,w85,w3,w52,w11,w31],[w150,w0,w2,w3,w11,w31],[w0,w1,w3,w48,w11,w83],[w1,w85,w18,w52,w11,w31],[w90,w1,w85,w52,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 104) (nx := stop_x_4) (decHints stop_P 51 [0x5d94fd4fbd63fd4f,0x3f46fbd46f7bb4f8,0x3fcb56f8cb56f5b2,0xac54fac66f5bc4f3,0xbfd8cbac88a8f12f,0xbac85f7b7bbcac80,0xf85fd4f0b0bfd7b7,0x85f56]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ stop_d_5_2) ++ stop_d_5_3) ++ stop_d_5_4)
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) stop_l_5_2) stop_l_5_3) stop_l_5_4)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 346 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w2,w3,w151,w31],[w16,w0,w2,w3,w152,w11,w31],[w0,w1,w3,w152,w11,w88,w31],[w0,w1,w2,w18,w152,w11,w31],[w0,w1,w2,w3,w153,w31],[w0,w1,w2,w18,w3,w11,w154],[w16,w155,w0,w2,w3,w11],[w155,w0,w1,w2,w18,w3,w11],[w156,w0,w1,w45,w3,w11,w31],[w0,w1,w2,w3,w157,w11,w31],[w0,w1,w2,w3,w158,w11,w31],[w156,w1,w2,w3,w52,w11,w31],[w0,w1,w2,w3,w11,w159,w31],[w16,w0,w2,w3,w160,w11,w31],[w0,w1,w2,w18,w160,w11,w31],[w0,w161,w1,w2,w3,w11,w19],[w36,w0,w161,w1,w2,w3,w11],[w0,w162,w1,w2,w3,w11,w19],[w36,w0,w162,w1,w2,w3,w11],[w0,w1,w2,w3,w163,w11,w31],[w0,w164,w2,w3,w11,w31],[w1,w2,w3,w6,w11,w165],[w0,w25,w2,w3,w11,w165],[w166,w0,w25,w2,w3,w11],[w16,w166,w0,w2,w3,w11],[w167,w1,w2,w3,w11,w31],[w0,w168,w2,w3,w11,w31],[w0,w169,w2,w3,w11,w31],[w0,w40,w2,w3,w11,w19],[w0,w25,w2,w3,w6,w11,w19],[w0,w1,w44,w3,w11,w19],[w21,w0,w1,w3,w11,w19],[w0,w1,w2,w18,w6,w11,w19],[w0,w1,w2,w3,w43,w11,w19],[w0,w1,w2,w3,w43,w19],[w93,w0,w1,w2,w3,w19],[w25,w2,w3,w6,w11,w31,w19],[w1,w2,w18,w6,w11,w31,w19],[w9,w1,w2,w3,w6,w11,w19],[w7,w1,w2,w3,w6,w11,w19],[w170,w1,w2,w3,w6,w11,w19],[w40,w2,w3,w6,w11,w19],[w87,w2,w3,w6,w11,w19],[w25,w1,w2,w3,w6,w11,w19],[w25,w2,w3,w6,w11,w19],[w97,w1,w2,w3,w6,w11,w19],[w16,w2,w3,w6,w11,w19],[w1,w171,w2,w3,w6,w11,w19],[w172,w1,w2,w3,w6,w11,w19],[w1,w44,w2,w3,w6,w11,w19],[w1,w44,w3,w6,w11,w19],[w21,w1,w2,w3,w6,w11,w19],[w21,w1,w3,w6,w11,w19],[w1,w99,w2,w3,w6,w11,w19],[w1,w2,w3,w6,w11,w88,w19],[w102,w1,w2,w3,w6,w11,w19],[w89,w1,w2,w3,w6,w11,w19],[w1,w46,w2,w3,w6,w11,w19],[w1,w46,w3,w6,w11,w19],[w47,w1,w2,w3,w6,w11,w19],[w47,w1,w3,w6,w11,w19],[w1,w2,w18,w3,w6,w11,w19],[w1,w2,w18,w6,w11,w19],[w79,w1,w2,w3,w6,w11,w19],[w90,w1,w2,w6,w11,w19],[w1,w2,w91,w3,w6,w11,w19],[w1,w2,w91,w6,w11,w19],[w92,w1,w2,w6,w11,w19],[w1,w2,w3,w43,w6,w11,w19],[w1,w2,w3,w43,w6,w19],[w93,w1,w2,w3,w6,w11,w19],[w93,w1,w2,w3,w6,w19],[w1,w2,w3,w52,w11,w19],[w1,w2,w3,w6,w94,w11,w19],[w95,w1,w2,w3,w6,w11,w19],[w1,w2,w3,w6,w11,w19],[w108,w25,w2,w3,w6,w11,w31],[w108,w1,w2,w18,w6,w11,w31],[w36,w0,w40,w2,w3,w11],[w36,w0,w25,w2,w3,w6,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 550 [0xc0c5b5b3b3b1e2b,0xda2c05bafb1b5b5b,0xcfc1e5b2b2b06fc7,0xd6dbfc44aaebeb66,0x1653bfc9fc1b7fc7,0xfcecab236fc1958c,0xb7b3c7b2b774c4c9,0xb43c3c2b2b221c2,0xe47b7bac3c448b8b,0xbac0bebebbcac0b0,0xb3c7b2b440beb7b7,0xc3c1b1b7c7c3c3c7,0xb32b3774c4c7b7ba,0xb7c1e39b8b332b32,0xb3bb10fadbbab8d8,0x32b0e39bab332b32,0x9bbb0e32b2b332b3,0x2b3bbbbad2b22bbb,0xb32b32b39b10f48b,0xb9b2b2e39b32f332,0xb41f1e32b3bb2bb,0xf39b4c4b0b41f0b,0x32b33dd320f339bb,0xb3f9b39b3e32b51f,0xeb2e32b42f32b1e3,0x61f50fed9b40f30f,0x62fc3f9b9b52fb0f,0x7c7c91f81fc0f71f,0x4dfdd3fa1f82f72f,0x3f0b00fb1fa2f92f,0x9bd1fc1f2b9db2fe,0xf60f4c4c1e9b9d0e,0xc2f6bf3feb2e9bd0,0x32b0e3c2f9bc3f33,0x70fc2f20f3e32b5d,0x62f33dd39b0e3c2f,0xd2f0e32be1f32b9b,0xb01f71ff0f1e3e0f,0x14f2be2f9b2b04f9,0xf3311fc0ff1f24f3,0x34f36b311f339b81,0x9b11f58f9b3e315f,0x9b91f0e311f3368f,0xf72f3e344ff5f32d,0x42f51f2b03ff2f54,0x5f60fd1fa1f82fed,0xff1ff0fe1f5d64f2,0xf2b2b35f78ff5f34,0xb02f80f84f88f74,0x23f6d13f9b21f94f,0x2b33f2b6d2b22d3f,0x4f15f2b2bd0ffd2b,0xd98f9b0b12f2b2b4,0xe39b4d3306f9b2b2,0x20e32b45f74f32d1,0x9b92f0e32b55f2b2,0xd2f9ba2f9bb0f5e3,0x9ba4f43f2b84f26d,0xb84f33e0f370f1e3,0x6f9b0e343f0e32b2,0x3f2b80f9bb1f6d21,0xe343f80f2b53f9b4,0x221e39b00f2e32b4,0x4fe3f552b312f02f,0xa8f2b26f9b94f2b7,0x21e39b9d3321fb2f,0xd65f9d551e32b6d2,0x5c9d9b5c343365f6,0xbb4f75fcbececf]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w36,w0,w1,w44,w3,w11],[w21,w36,w0,w1,w3,w11],[w36,w0,w1,w2,w18,w6,w11],[w36,w0,w1,w2,w3,w43,w11],[w36,w0,w1,w2,w3,w43],[w93,w36,w0,w1,w2,w3],[w0,w22,w2,w3,w6,w11,w31],[w21,w0,w40,w2,w3,w11,w31],[w21,w0,w40,w3,w11,w31],[w0,w40,w2,w18,w6,w11,w31],[w0,w40,w2,w3,w43,w31],[w93,w0,w40,w2,w3,w31],[w173,w0,w2,w3,w11,w31],[w0,w41,w2,w3,w6,w11,w31],[w87,w0,w44,w3,w11,w31],[w87,w0,w2,w18,w6,w11,w31],[w87,w0,w2,w3,w43,w31],[w93,w87,w0,w2,w3,w11,w31],[w93,w87,w0,w2,w3,w31],[w0,w1,w42,w3,w6,w11,w31],[w34,w0,w1,w3,w6,w11,w31],[w32,w0,w1,w2,w3,w11,w31],[w0,w25,w1,w2,w18,w6,w31],[w25,w30,w2,w3,w6,w11,w31],[w80,w25,w2,w3,w6,w11,w31],[w0,w25,w42,w3,w6,w11,w31],[w34,w0,w25,w3,w6,w11,w31],[w0,w25,w2,w3,w109,w11,w31],[w32,w0,w25,w2,w3,w11,w31],[w32,w0,w2,w3,w6,w11,w31],[w32,w0,w2,w3,w11,w31],[w0,w25,w44,w3,w6,w11,w31],[w21,w0,w25,w3,w6,w11,w31],[w0,w25,w2,w3,w6,w88,w31],[w89,w0,w25,w2,w3,w6,w31],[w0,w25,w2,w18,w3,w6,w31],[w0,w25,w2,w18,w6,w11,w31],[w0,w25,w2,w18,w6,w31],[w79,w0,w25,w2,w3,w6,w31],[w90,w0,w25,w2,w6,w11,w31],[w0,w25,w2,w3,w43,w6,w31],[w0,w25,w2,w3,w43,w31],[w93,w0,w25,w2,w3,w6,w31],[w0,w25,w2,w3,w6,w11,w31],[w0,w1,w2,w96,w6,w11,w31],[w97,w0,w1,w2,w18,w6,w31],[w0,w174,w2,w3,w11,w31],[w16,w0,w44,w3,w11,w31],[w16,w0,w2,w18,w6,w11,w31],[w90,w16,w0,w2,w6,w11,w31],[w16,w0,w2,w3,w43,w31],[w98,w0,w1,w2,w3,w11,w31],[w21,w0,w1,w44,w3,w11,w31],[w0,w1,w44,w2,w3,w43,w31],[w0,w1,w44,w18,w6,w11,w31],[w0,w1,w44,w3,w43,w11,w31],[w0,w1,w44,w3,w43,w31],[w93,w0,w1,w44,w3,w31],[w0,w1,w44,w18,w3,w11,w31],[w21,w0,w1,w2,w3,w43,w31],[w21,w0,w1,w18,w6,w11,w31],[w21,w0,w1,w3,w43,w11,w31],[w21,w0,w1,w3,w43,w31],[w0,w1,w99,w2,w18,w6,w31],[w0,w100,w2,w3,w6,w11,w31],[w0,w1,w2,w45,w6,w11,w31],[w0,w1,w2,w3,w43,w88,w31],[w0,w1,w2,w3,w110,w11,w31],[w0,w56,w2,w3,w6,w11,w31],[w0,w1,w2,w101,w6,w11,w31],[w0,w1,w2,w3,w57,w11,w31],[w102,w0,w1,w2,w18,w6,w31],[w102,w0,w1,w2,w3,w43,w31],[w0,w1,w3,w6,w48,w11,w31],[w49,w0,w1,w3,w6,w11,w31],[w23,w0,w1,w2,w3,w11,w31],[w0,w1,w18,w6,w48,w11,w31],[w49,w0,w1,w18,w6,w11,w31],[w23,w0,w1,w2,w18,w11,w31],[w23,w0,w1,w2,w6,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 476 [0xbcb3e39bec32b1e3,0x5c0bcb75f6d2bcb9,0xb9b36f1e39bb4f4,0x3fc4fabdb0f3e31e,0x3dd333b320ffb5b6,0x3f51f3bd4f9bc4f3,0xb5b5b33fb46fd4f6,0x9b77333b3fb3bfbf,0x66f2c56fbd7b3f9b,0x66f3356f76f85f5b,0xd335b5b86fdcf42f,0x95f86f85f9b3b1bb,0xa2c730f3386f3b9b,0x2c740f3a0df685b9,0xdf9b09601b85b96f,0xcf85a0df96fed5a0,0xc8f78a0df5bb8f7f,0x5ba6f8ad8f750f5b,0x8f761ffcfca0dfa8,0x1bc6f8abd85bb6fe,0xdf9be8fd8f01b8a0,0xb0df1b0df52f70b0,0xb0df95f73f3b0df2,0xd1b95f1b9b6b0df5,0x8f8b0df7b0dfecf8,0xcb0dfbb0dfab0dff,0xdf81b0dfac3f09f,0xc4f62fa0dfb0dfeb,0x81c0df0c0df2b0df,0x2c0df8a7b0dfa71f,0xdfac0f0d803c0df,0x9ff8f5b72f7b8a8b,0xb0df82f5c0df8fc1,0xfad7b7bc8fb8f08a,0x6fa6f75f65fa1f41,0xb0df0b0dfc6f63fb,0x7c0df6c0dfbb0df3,0xdf80c0df88eb0df,0xdfcd0b0b9c0df8c,0x80dcb0dffbd3fbc,0x3f5ba2f0809ffdcd,0x5b0cd1c0dffb0df7,0x1b1b0e5bb4f10f5b,0xffbb1f5bcd00885b,0x5bcd8abd79d80d95,0xc4c8d1fcd087c1f0,0xafbfb7fb7fb9b9b4,0xb00860fcdfb9b9ba,0x99b9b5b775b8d0ff,0xd8eb0df5dc2ff3f,0xdf339bfb0df76fa,0xfc330d3b0d0d9bcc,0xfdcfd4fe1f70f67d,0x2cc4fd2f8d6f0c0d,0x3b33bd6f89b1c0df,0x6f9bec0df33e0f33,0x9a2c701f88f0f3bd,0x5ba092c0df04f05b,0xe2f3b63c0df1b71d,0x4f05bfc0df8676f7,0x91b724f0dc867ba1,0x1f29ffc0df3b29f0,0xc5b54fdc3b5b1d8f,0xaf2f8685b97d19f2,0x5c0df03f09685b7b,0xdf64f0e86c0df25f,0x5f8c0df78f0887c0,0x1d0df9c0df46f3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w2,w18,w43,w6,w31],[w93,w0,w1,w2,w18,w6,w31],[w0,w104,w2,w3,w6,w11,w31],[w0,w1,w2,w18,w6,w11,w31],[w0,w1,w2,w3,w53,w11,w31],[w93,w0,w1,w2,w3,w43,w31],[w0,w22,w2,w3,w43,w6,w31],[w0,w22,w2,w3,w43,w31],[w175,w0,w2,w3,w43,w31],[w0,w1,w2,w3,w43,w111,w31],[w176,w0,w1,w2,w3,w43,w31],[w0,w58,w2,w3,w6,w11,w31],[w93,w0,w58,w2,w3,w6,w31],[w0,w1,w2,w3,w43,w31],[w0,w25,w2,w3,w177,w31],[w0,w25,w2,w3,w11,w65],[w172,w0,w1,w2,w3,w11,w65],[w0,w1,w2,w3,w11,w88,w65],[w89,w0,w1,w2,w3,w11,w65],[w0,w1,w2,w18,w3,w11,w65],[w79,w0,w1,w2,w3,w11,w65],[w0,w170,w1,w2,w3,w66,w11],[w0,w25,w1,w2,w3,w66,w11],[w0,w25,w2,w3,w66,w11],[w16,w0,w2,w3,w66,w11],[w0,w1,w2,w18,w3,w66,w11],[w69,w25,w2,w3,w11,w31,w19],[w1,w2,w3,w68,w11,w19],[w69,w170,w1,w2,w3,w11,w19],[w69,w25,w1,w2,w3,w11,w19],[w69,w25,w2,w3,w11,w19],[w97,w69,w1,w2,w3,w11,w19],[w69,w16,w2,w3,w11,w19],[w69,w172,w1,w2,w3,w11,w19],[w69,w1,w2,w3,w11,w88,w19],[w69,w89,w1,w2,w3,w11,w19],[w69,w1,w46,w3,w11,w19],[w69,w47,w1,w2,w3,w11,w19],[w69,w47,w1,w3,w11,w19],[w69,w1,w2,w18,w3,w11,w19],[w79,w69,w1,w2,w3,w11,w19],[w69,w1,w2,w91,w3,w11,w19],[w69,w1,w2,w3,w94,w11,w19],[w95,w69,w1,w2,w3,w11,w19],[w0,w1,w112,w2,w3,w11,w31],[w69,w1,w30,w2,w3,w11,w31],[w69,w0,w1,w42,w3,w11,w31],[w0,w25,w112,w2,w3,w11,w31],[w69,w25,w30,w2,w3,w11,w31],[w69,w0,w25,w42,w3,w11,w31],[w69,w34,w0,w25,w3,w11,w31],[w69,w0,w25,w2,w3,w88,w31],[w69,w89,w0,w25,w2,w3,w31],[w69,w0,w25,w2,w18,w3,w31],[w79,w69,w0,w25,w2,w3,w31],[w0,w1,w2,w3,w113,w11,w31],[w69,w178,w1,w2,w3,w11,w31],[w69,w0,w100,w2,w3,w11,w31],[w0,w1,w2,w3,w179,w11,w31],[w69,w0,w1,w3,w48,w11,w31],[w69,w0,w104,w2,w3,w11,w31],[w0,w1,w2,w3,w180,w11,w31],[w69,w0,w181,w2,w3,w11,w31],[w69,w0,w1,w2,w182,w11,w31],[w8,w0,w25,w2,w3,w11,w19],[w8,w0,w1,w2,w18,w11,w19],[w8,w36,w0,w25,w2,w3,w11],[w8,w36,w0,w1,w2,w18,w11],[w8,w0,w25,w2,w18,w31],[w0,w25,w2,w3,w11,w183],[w184,w0,w25,w2,w3,w11],[w16,w184,w0,w2,w3,w11],[w0,w185,w2,w3,w11,w19],[w0,w1,w2,w186,w3,w11,w19],[w36,w0,w185,w2,w3,w11],[w36,w0,w1,w2,w186,w3,w11],[w0,w187,w2,w18,w3,w31],[w0,w1,w2,w18,w188,w31],[w0,w1,w189,w3,w11,w19],[w36,w0,w1,w189,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 411 [0xf01d0dfd6f63f84f,0xf80d86ffb80f2d0d,0x8cd6d05b8a7b713,0xb1d3bbc0df1b723f,0x3fa4f09bfb43f3b5,0xfb63fec0dfcc0df7,0xdf3e5b36f32f5b5b,0xb9b5b5bfb5b5b3d0,0x3b5b1d1d5b3d0df9,0xb2d0df8abd716fdc,0x5ffb53f5b2d0df05,0x7cdc7c1e5b3380d9,0x5b85b81b1b5b5b7c,0xabab448b8b0b4008,0x39fab48bab49f39f,0xb2349f8b46b6d0df,0xe0b47c7d0dfeb6bd,0xebeb0b0b8d0dfcb0,0x40b0eeb0be6fcb0b,0x2f0b6bdbe6f4ebeb,0xf2d6b22f07ff6f2,0xf9b222b2b552d6b9,0x7f0e7c9d7c4c6b59,0x69f4c4cfd0dfa5f0,0xdf3e0df2e0df79f,0xb4c7c99f83f89f4e,0x2f9c7c0e4c22f4c9,0x379f4ca9f69ff3f2,0xb9c2e0df90f2d6b3,0x336b9e0df4c2d0e6,0xbae0df22f2d530df,0x6d23f22f3e0df6b6,0xc03f6bbe0df4e0df,0xb9f4c3589fce0df4,0xe0df4cee0df2b83f,0xdf59fdb8b3099ff,0x8c9f7d0df5b1b00f,0x870f0dfa5fcb8b5b,0xd0dfc9f8d0df8b5b,0x69f0bab2f0df08af,0xdbc0df79fcbab80d,0xf17f4e0dfe6f39fc,0xf0df89f0b49f5c0d,0xdf52da9f0b8b392,0xb8b17fbe0dfdb6d,0xb12d0b1512dce0df,0xb5fd9f226dd9f9d0,0x887bbccd7bb5f2,0xacb5fd9f7b7b0b7b,0xb448b8b0b47b7bbc,0x5b0e0b0e4dc5b5ba,0xeb0b5b5b0bebeb1e,0x2e344337c3440b0e,0x1e2b40b9b3340e32,0x82b2b0b0b00885b8,0x9b6c33f20df3003c,0xcbdbdb3db5e39bbb,0x9b]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w190,w0,w1,w3,w11,w19],[w36,w190,w0,w1,w3,w11],[w16,w190,w0,w3,w11,w31],[w191,w0,w1,w2,w3,w11,w19],[w36,w191,w0,w1,w2,w3,w11],[w12,w0,w25,w2,w3,w11,w19],[w12,w36,w0,w25,w2,w3,w11],[w0,w25,w2,w3,w114,w11,w31],[w0,w1,w2,w18,w114,w11,w31],[w36,w0,w25,w2,w3,w11],[w36,w0,w1,w2,w18,w3,w11],[w0,w25,w115,w2,w3,w11,w31],[w116,w25,w30,w2,w3,w11,w31],[w34,w116,w0,w25,w3,w11,w31],[w116,w0,w25,w2,w18,w3,w31],[w192,w0,w2,w3,w11,w19],[w193,w0,w1,w2,w3,w11,w19],[w194,w0,w1,w2,w3,w11,w19],[w36,w0,w25,w2,w3,w11,w19],[w36,w0,w1,w46,w3,w11],[w47,w36,w0,w1,w3,w11],[w36,w0,w1,w2,w91,w3,w11],[w36,w0,w1,w2,w3,w94,w11],[w1,w2,w3,w118,w11,w19],[w36,w25,w2,w3,w11,w19],[w36,w1,w2,w18,w3,w11,w19],[w0,w25,w2,w18,w3,w31,w19],[w79,w0,w25,w2,w3,w31,w19],[w0,w25,w2,w120,w3,w11,w19],[w37,w0,w25,w2,w3,w11,w19],[w92,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w3,w195,w11,w19],[w0,w25,w2,w3,w94,w31],[w0,w1,w2,w3,w127,w31,w19],[w128,w0,w1,w2,w3,w31,w19],[w0,w1,w2,w3,w196,w11,w31],[w0,w1,w2,w197,w3,w11,w31],[w0,w1,w2,w3,w11,w198,w31],[w199,w0,w1,w2,w3,w11,w19],[w200,w0,w1,w2,w3,w11,w19],[w0,w201,w2,w3,w11,w19],[w0,w1,w46,w18,w3,w11,w31],[w90,w0,w1,w46,w3,w11,w31],[w0,w1,w3,w48,w11,w31,w19],[w51,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w18,w120,w11,w19],[w37,w0,w1,w2,w18,w11,w19],[w92,w0,w1,w2,w18,w11,w31],[w0,w1,w2,w3,w11,w74,w31],[w90,w0,w1,w2,w120,w11,w19],[w202,w0,w2,w3,w11,w19],[w203,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w122,w3,w11,w19],[w204,w0,w1,w2,w3,w11,w19],[w0,w205,w2,w3,w11,w19],[w0,w1,w2,w206,w3,w11,w19],[w1,w207,w2,w3,w11,w19],[w208,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w3,w209,w11,w19],[w0,w1,w42,w3,w11,w19],[w34,w0,w1,w3,w11,w19],[w72,w0,w1,w2,w3,w11,w19],[w0,w25,w1,w2,w18,w3,w19],[w79,w0,w25,w1,w2,w3,w19],[w0,w25,w30,w2,w3,w11,w19],[w0,w25,w42,w3,w11,w19],[w34,w0,w25,w3,w11,w19],[w0,w25,w2,w3,w123,w11,w19],[w72,w0,w25,w2,w3,w11,w19],[w0,w25,w2,w3,w88,w19],[w89,w0,w25,w2,w3,w19],[w0,w25,w46,w3,w11,w19],[w47,w0,w25,w3,w11,w19],[w0,w25,w2,w18,w3,w11,w19],[w0,w25,w2,w18,w3,w19],[w79,w0,w25,w2,w3,w19],[w90,w0,w25,w2,w3,w11,w19],[w0,w25,w2,w91,w3,w11,w19],[w92,w0,w25,w2,w3,w11,w19],[w0,w25,w2,w3,w94,w11,w19]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 517 [0xe39bab336b0e36b3,0x8b4239b9baa9bec1,0x5b27feccbabbb5c4,0xcb5c5c0b0b4427f0,0xa0f0ba0fcb0b445c,0x7e9f37f5ce9f6bdb,0x4cba0f7b27f37f5c,0x550c3db3eb49b8b4,0xc8b47f248b122144,0x436b34110bc5fcbe,0x3db4ec36b36b6b34,0x4524cb3411db4db3,0xb2b22fd5fc5f525c,0x22b2d0b0b552d2dd,0xb8b40b0bd5f0b0b2,0xbe4f44cb0b8b0e48,0xabdbe4f0b5f9f440,0xdf7b8fc0afe4f41f,0x301df7b67f57f001,0x7c00f80d0b401df0,0xafbb0b57f8b501df,0xf40301df45b067f1,0xb888b41b1b8b8bc5,0x90d0b9fc0c5b47b7,0xb0c2311ab0b1e10c,0xc44520df8b550c3a,0x1df0afdb6701dff,0x57f02f001df19698,0x401df301df67f0b1,0x550c3520df8b12f1,0xc30c231af348b44,0x2b9b8b0e3231e455,0x41e35522339b8b2b,0xb8bdb59f30f8b48b,0xb0e6b8b8bbb8bab8,0x40f8b6b8b8b1e6b8,0x8b9c8b9c8b8b6b6b,0x8b23a01df901df8b,0xf4630df44901dfed,0x5f50fb01df5ca01d,0xbabbb8bab8b8bcba,0xab8b8bbb2af8b8ba,0x1df8b8b1eab8b0e,0xb8b5cfd0df61f8bb,0xf4af8b8b9c8b3af8,0xdfbb4011df8b8b77,0xab5af3afbb47c111,0xabab0b0b69f71fbb,0xababbbababbb9c9c,0xbbb44ababbb311df,0x79fc0fabab6afbba,0x2e0df81f1eabcbcb,0xaf40eab448b8b4ec,0x11df8bab44611df7,0xdf91f40eab8b8b7,0x44bb811df0e4cb3e,0x7fbbabbb82f7c8af,0xe0dfa1f72fad97f8,0x4af2afe4fa0fd9f4,0xfa7fbb5af011df44,0x11df7af0ebb9afb7,0xaaf021dfc7fbbbb8,0xebb321df0ebbbaf,0x89fd3f521dfbb31f,0xbb611df77fbb0b0b,0x21df4d7c00ffd31f,0xb0b7caafbbc7f8b6,0xbbbaf92f721dfb]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w25,w2,w3,w94,w19],[w95,w0,w25,w2,w3,w19],[w0,w25,w2,w3,w11,w19],[w0,w1,w2,w96,w3,w11,w19],[w97,w0,w1,w2,w18,w3,w19],[w16,w0,w2,w18,w3,w11,w19],[w90,w16,w0,w2,w3,w11,w19],[w1,w2,w210,w3,w11,w19],[w211,w0,w1,w2,w3,w11,w19],[w0,w212,w2,w3,w11,w19],[w0,w1,w46,w3,w213,w11,w19],[w0,w1,w2,w3,w127,w19],[w128,w0,w1,w2,w3,w19],[w0,w1,w2,w3,w196,w11,w19],[w0,w1,w2,w3,w214,w11,w19],[w215,w0,w1,w3,w11,w88,w19],[w216,w1,w2,w3,w11,w19],[w0,w1,w2,w197,w3,w11,w19],[w172,w0,w1,w46,w3,w11,w19],[w0,w1,w99,w2,w18,w3,w19],[w0,w100,w2,w3,w11,w19],[w0,w1,w46,w3,w11,w88,w19],[w0,w1,w2,w45,w3,w11,w19],[w0,w1,w2,w3,w11,w198,w19],[w217,w1,w2,w3,w11,w19],[w0,w56,w2,w3,w11,w19],[w0,w1,w2,w218,w11,w19],[w0,w1,w2,w101,w3,w11,w19],[w0,w1,w2,w101,w11,w19],[w102,w0,w1,w2,w18,w3,w19],[w0,w1,w124,w2,w3,w11,w19],[w0,w1,w2,w219,w3,w11,w19],[w89,w0,w1,w46,w3,w11,w19],[w220,w0,w1,w2,w3,w11,w19],[w221,w0,w1,w2,w3,w11,w19],[w47,w0,w1,w46,w3,w11],[w0,w1,w46,w3,w222,w11,w19],[w220,w0,w1,w46,w3,w11,w19],[w0,w1,w46,w3,w11,w223,w19],[w221,w0,w1,w46,w3,w11,w19],[w0,w1,w46,w18,w3,w11,w19],[w0,w1,w46,w3,w11,w224,w19],[w79,w0,w1,w46,w3,w11,w19],[w90,w0,w1,w46,w3,w11,w19],[w0,w103,w2,w3,w11,w19],[w47,w0,w103,w3,w11,w19],[w47,w0,w1,w18,w3,w11,w19],[w90,w47,w0,w1,w3,w11,w19],[w1,w2,w18,w3,w75,w11,w19],[w1,w2,w3,w75,w11,w19],[w76,w1,w2,w18,w3,w11,w19],[w0,w1,w18,w3,w48,w11,w19],[w0,w1,w3,w48,w11,w19],[w49,w0,w1,w18,w3,w11,w19],[w49,w0,w1,w3,w11,w19],[w0,w1,w2,w50,w3,w11,w19],[w51,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w18,w91,w11,w19],[w92,w0,w1,w2,w18,w11,w19],[w0,w1,w2,w18,w3,w94,w19],[w95,w0,w1,w2,w18,w3,w19],[w0,w225,w2,w3,w11,w19],[w0,w1,w2,w3,w11,w226,w19],[w227,w1,w2,w3,w11,w19],[w0,w104,w2,w3,w11,w19],[w0,w1,w2,w18,w3,w11,w19],[w0,w1,w2,w3,w11,w74,w19],[w79,w0,w1,w2,w3,w94,w19],[w0,w1,w2,w3,w105,w11,w19],[w90,w0,w1,w2,w91,w11,w19],[w1,w2,w91,w3,w52,w11,w19],[w106,w0,w2,w91,w3,w11,w19],[w106,w0,w2,w3,w11,w19],[w107,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w54,w3,w11,w19],[w70,w0,w1,w2,w3,w11,w19],[w0,w59,w2,w3,w11,w19],[w0,w1,w2,w55,w3,w11,w19],[w0,w25,w2,w3,w133,w11,w31],[w0,w1,w2,w18,w133,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 465 [0xe48b8b4c5f83fe3f,0x21dfc7f44abab8b0,0x21dfbbabab0e4bb8,0xb8b40b99fb2f4bb9,0x448b8b40b7c9d448,0xf2344bb31f44abab,0xc9b31fbbd1f31fc1,0x39babd0f9cbb60f4,0x8b8b0e2bab55221e,0x21dfa21df40e8bbb,0xfbb6cbbbb0c0e2bb,0x2bbbbb2bbb6ca21d,0xcb21df0b0b2b2bbb,0x2233ab6bab6c10c6,0xc152bbbb339bbb55,0xba9f01f2bf0f6b36,0xbab8b8b448b8b0b0,0xb6c311df04f2348,0x9bab552b0e36c1ab,0x48b8b0b0b6be2f33,0xbbc21df8b8b6b6b4,0xab6b9cab0b0b2b2b,0xbbb6b6b14f232b2b,0xab0b0b6bd21df6b6,0x21df2bab6b6bbb9c,0x1ab6af236cf1f2bc,0xb433ab16b123ab6c,0xb6b4ab6b11f3311a,0xb6b3f21dfe21df48,0xaf34f6b3ab48bab6,0xb46b348b6b031df7,0xf15f611df131df18,0xbb8b0e4db9e0df58,0xdbae0df68f4ab1e4,0xf530df36cabbb8b4,0x93f87f44f811dff5,0x2339b8af336d2a3f,0xdf97f6d0e3551e32,0x25f431df93f6b431,0xbdbbe0df54f6ba7f,0xbb7fbb630df6c6cd,0x6c6c531df6c6cbbb,0xb0e6b9af64f6ba3f,0x259cabab6b6bf2fa,0xb526b6cc7f8b474f,0xf02f3021df88f6c6,0xdf194f3baf30b1aa,0x40b0b2b2b21f3631,0x53322332b2b8b8b4,0x13f33bbbb339bbb5,0x31e8b440b0bce0df,0x21df526b6c31f6d2,0xf8b433f8b3131df5,0xfcaf432b2caf9b12,0xf98f831df8b06fb9,0xf2345f48b0e45cb9,0xdf236b6c721df55,0xbfe0df26f821dfee,0xbb631df1e48b8b40,0x7f6b6c921dfa8f23,0xd7f05bd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w108,w0,w25,w2,w18,w3,w31],[w108,w79,w0,w25,w2,w3,w31],[w108,w0,w1,w3,w48,w11,w31],[w228,w0,w2,w3,w11,w31],[w0,w25,w2,w3,w118,w11,w31],[w16,w0,w2,w3,w118,w11,w31],[w0,w1,w229,w2,w3,w11,w31],[w0,w1,w117,w2,w3,w11,w31],[w34,w36,w0,w1,w3,w11,w31],[w0,w25,w117,w2,w3,w11,w31],[w0,w117,w2,w3,w11,w31],[w36,w25,w30,w2,w3,w11,w31],[w80,w36,w25,w2,w3,w11,w31],[w34,w36,w0,w25,w3,w11,w31],[w36,w0,w25,w2,w3,w11,w38],[w36,w0,w25,w2,w18,w3,w31],[w36,w0,w25,w2,w3,w11,w134],[w230,w36,w0,w25,w2,w3,w11],[w231,w0,w2,w3,w11,w31],[w0,w1,w2,w232,w3,w11,w31],[w36,w0,w1,w2,w233,w3,w11],[w0,w1,w2,w3,w119,w11,w31],[w49,w36,w0,w1,w3,w11,w31],[w36,w0,w1,w2,w3,w135,w11],[w36,w0,w181,w2,w3,w11],[w36,w0,w1,w2,w182,w3,w11],[w36,w0,w1,w2,w182,w11],[w234,w36,w0,w1,w2,w11],[w36,w0,w136,w2,w3,w11],[w36,w0,w137,w2,w18,w3,w11],[w36,w138,w0,w2,w3,w11],[w36,w228,w0,w2,w3,w11],[w36,w192,w0,w2,w18,w3,w11],[w36,w0,w1,w171,w235,w3,w11],[w36,w0,w1,w2,w236,w3,w11],[w36,w0,w25,w2,w3,w118,w11],[w16,w36,w0,w2,w3,w118,w11],[w36,w0,w1,w2,w3,w139,w11],[w36,w237,w0,w1,w2,w3,w11],[w36,w193,w0,w25,w2,w3,w11],[w16,w36,w193,w0,w2,w3,w11],[w36,w0,w140,w2,w3,w11],[w36,w0,w1,w2,w18,w3,w238],[w36,w0,w1,w2,w239,w3,w11],[w36,w0,w1,w2,w239,w11],[w240,w36,w0,w1,w2,w11],[w36,w194,w0,w1,w2,w18,w3],[w36,w241,w1,w2,w3,w11],[w36,w0,w1,w229,w2,w3,w11],[w208,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w3,w209,w11],[w36,w0,w1,w117,w2,w3,w11],[w36,w1,w30,w2,w3,w11],[w36,w0,w1,w42,w3,w11],[w34,w36,w0,w1,w3,w11],[w72,w36,w0,w1,w2,w3,w11],[w36,w0,w25,w1,w2,w18,w3],[w79,w36,w0,w25,w1,w2,w3],[w36,w0,w25,w117,w2,w3,w11],[w36,w0,w117,w2,w3,w11],[w36,w0,w25,w30,w2,w3,w11],[w36,w25,w30,w2,w3,w11],[w80,w36,w25,w2,w3,w11],[w36,w0,w25,w42,w3,w11],[w34,w36,w0,w25,w3,w11],[w36,w0,w25,w2,w3,w123,w11],[w72,w36,w0,w25,w2,w3,w11],[w36,w0,w25,w2,w3,w88],[w89,w36,w0,w25,w2,w3],[w36,w0,w25,w2,w18,w3,w11],[w36,w0,w25,w2,w18,w3],[w79,w36,w0,w25,w2,w3],[w90,w36,w0,w25,w2,w3,w11],[w36,w0,w1,w2,w96,w3,w11],[w97,w36,w0,w1,w2,w18,w3],[w36,w231,w0,w2,w3,w11],[w16,w36,w0,w2,w18,w3,w11],[w90,w16,w36,w0,w2,w3,w11],[w36,w0,w1,w2,w232,w3,w11],[w211,w36,w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 438 [0xbbe7f65f31f7bd7f,0xbd5feb9b77e7f6c,0x51b8beb22f0b05b,0xcb5c9c8b72c55c1b,0x1b1b0b47f0b5ce5f,0xeaf0bdafcb0b5c0b,0x5f08f744f7f70e0b,0x8f75c18f8bf7f7e,0xe4f0b7b5bdaf18f4,0x770bf4feaf0b0bcb,0xf9f5ab4ebeb44eb,0x440b411f4faba7b5,0xb41140b0b41140b,0x41df28f1e0b0e40b,0xb44441dfcb0b4c3,0xf5641df0b541dfcb,0x8b0b5c0b9cdb541d,0xcb0bebeb5ccb5c5c,0xeeb9beb4eb0bfaf,0x41dfd5fecdbfaf0b,0x1df22f0b941df0b8,0xb0b0b6bdb56bdb94,0xcb0b40b5c5c0b0b8,0x2bdba41df0ba41df,0xb2b0b2b2e0bbb0b,0x6b6b3311db5faf1e,0xc5c45c455c8b9bcb,0x9b5c33113350b215,0x1edb8b8b9b5c5c9b,0x5c9c8b8b3e6bcbcb,0x41df9c5c9c5c6b6b,0x4b41df2b0bc41dfb,0x1df5cc41df2b43d4,0x41dfcb5c4e41dfd4,0xb841df5c0b47f0bf,0x40be41df051df0e0,0xbf7c0b151dfcb0b,0x5c7c5c5c45cd41df,0x9b5c451df1bfec0e,0x8b2bf551dfecec9b,0xf1e5ce41df5c7c8b,0xf851dfecec4c4c3b,0xe5ccbcb8b8b951d,0xc0ecb4bf0ecb3dcb,0xbf5cf41df8b8b1ee,0xcb51df0e5c1bf5c0,0xbf451df6bf5bf9c9,0xb51df3bf0b40bcc7,0xb0eec1e0bab0b8bf,0xccb0b9ceccb0b0bc,0xb0b4cc0b9bf0bcbe,0xeccbcbabcbabfcb0,0xfe4f0beccbeccbec,0xdf0b0bfaf151df31,0xbfb5f75f851df551,0xfcb8bf7bf4cc5bf4,0xe0b0ecbdbfcbfbb,0xba0f0b0bcb561df,0xcb951df2bf1e0bbb,0xeb1e4cba0fa0f6bf,0xcab9ccba0f0beb0b,0xe]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w242,w36,w1,w2,w3,w11],[w36,w0,w212,w2,w3,w11],[w36,w0,w1,w2,w3,w127],[w128,w36,w0,w1,w2,w3],[w36,w0,w1,w2,w3,w214,w11],[w215,w36,w0,w1,w3,w11,w88],[w36,w0,w1,w99,w2,w18,w3],[w178,w36,w1,w2,w3,w11],[w36,w0,w100,w2,w3,w11],[w36,w0,w1,w2,w45,w3,w11],[w36,w0,w56,w2,w3,w11],[w36,w0,w1,w2,w218,w11],[w36,w0,w1,w2,w101,w3,w11],[w36,w0,w1,w2,w101,w11],[w102,w36,w0,w1,w2,w18,w3],[w36,w0,w1,w124,w2,w3,w11],[w36,w0,w1,w2,w3,w119,w11],[w36,w0,w1,w18,w3,w48,w11],[w36,w0,w1,w3,w48,w11],[w49,w36,w0,w1,w18,w3,w11],[w49,w36,w0,w1,w3,w11],[w36,w0,w225,w2,w3,w11],[w36,w0,w104,w2,w3,w11],[w34,w0,w1,w18,w3,w31],[w79,w34,w0,w1,w3,w31],[w37,w34,w0,w1,w3,w11,w31],[w37,w0,w25,w1,w2,w18,w31],[w0,w1,w39,w2,w3,w11,w31],[w34,w0,w30,w3,w11,w31],[w0,w30,w2,w3,w123,w11,w31],[w142,w0,w25,w2,w3,w11,w31],[w0,w25,w30,w2,w18,w3,w31],[w79,w0,w25,w30,w2,w3,w31],[w0,w25,w2,w3,w81,w11,w31],[w0,w25,w2,w3,w11,w61],[w0,w25,w143,w2,w3,w11],[w80,w72,w0,w2,w3,w11,w31],[w80,w0,w2,w3,w11,w31,w38],[w80,w0,w25,w2,w18,w3,w31],[w79,w80,w0,w25,w2,w3,w31],[w0,w25,w42,w18,w3,w31],[w34,w72,w0,w3,w11,w31],[w34,w0,w3,w11,w31,w38],[w34,w0,w25,w18,w3,w31],[w79,w34,w0,w25,w3,w31],[w37,w34,w0,w25,w3,w11,w31],[w0,w2,w3,w123,w11,w31,w38],[w0,w25,w2,w18,w123,w31],[w0,w35,w25,w2,w3,w11,w31],[w72,w0,w25,w2,w18,w31],[w144,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w18,w3,w31,w38],[w79,w0,w25,w2,w3,w31,w38],[w37,w0,w25,w2,w3,w11,w38],[w82,w0,w25,w2,w3,w11,w31],[w243,w0,w25,w2,w18,w3,w31],[w0,w25,w2,w45,w3,w31],[w0,w25,w124,w2,w3,w31],[w0,w25,w2,w3,w75,w11,w31],[w0,w25,w2,w18,w3,w75,w31],[w76,w0,w25,w2,w18,w3,w31],[w0,w25,w18,w3,w48,w31],[w0,w25,w3,w48,w31],[w49,w0,w25,w18,w3,w31],[w0,w25,w2,w18,w3,w31,w147],[w244,w0,w25,w2,w18,w3,w31],[w0,w25,w2,w18,w120,w31],[w0,w25,w2,w18,w3,w31,w134],[w37,w0,w25,w2,w18,w3,w31],[w37,w0,w25,w2,w18,w31],[w0,w25,w125,w2,w3,w31],[w0,w25,w2,w18,w3,w31],[w79,w0,w25,w2,w3,w31,w134],[w0,w25,w2,w3,w52,w11,w31],[w25,w2,w3,w52,w11,w31],[w245,w25,w2,w3,w11,w31],[w0,w2,w3,w121,w11,w31],[w246,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w3,w135,w31],[w0,w247,w25,w2,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 712 [0xb8b2bcb9bcb1e311,0xc0c2b0ccbcb0c0c2,0xb2b2e0bcbdbcbcb0,0x5e3112bec6bec1e0,0xb3ddb0b0b8b0e0b,0x9c0b0b8b0bdb9bf4,0xebf6b0b40b6b9c6b,0x6b0b2b1e0b2b0b0b,0xb6b6b1e0b6b0bcb,0xabfdb2bebf6bcb0b,0xb6bbbf0b641dff9f,0xcbcbfcb3d5edb6cd,0xbab6b6bdbf0edbcb,0xe0b2b0b9cecec9c6,0x840e0b8b0b0b2b40,0x5b1dbcfc0e5bfc5b,0xbb41df901dfbc96f,0x38fbc885b1d1d0e5,0xdcf0d0d885b1e82c,0xacfbc41dfa01dffb,0x8f38f5b872cfbdcf,0xb5bc9ffcf775ea03,0xff7f0bfb01df37f5,0xbf8b8b2c5bacac1b,0x9b3c3c451df0cff,0xf551dfb8fa61df7b,0xbfb61df7bc6f9bfb,0xf8abda61df7b0cf2,0x447c8a0df07bc61d,0xf44abab448b8b40b,0xcb0e0b0e41cfd61d,0xd0b2cfcb0bebeb5c,0x61df08f0b3cf3bfb,0xdfc8f2cfd61df7bc,0xb1cf171df3cf851,0x4bf2afaca6f951df,0x5b0e85b5b2c2c85b,0x7ac4cf3eacbac2e8,0x3af8b8b5bac2cac7,0x5bac48f5bacb51df,0x6cf5cf8b18f8b5ea,0x8bac771df8b671df,0x5bfc88772c5b8b5b,0xfbfbcfc5b5b871df,0xb5b5bf4afbcb6f5b,0xb6cf48fac1e5b2c5,0xfb880d971dfbc885,0x7ffb0cf0d0d885b8,0xffb671dfacfb6bf7,0x1df771df5b87a71d,0xf011dfbcc6f0b497,0x885b5b7b7b5b5b7b,0xabd111df0b0bfbfb,0xb7b05f05f4cf05b8,0x3cf5b0b7b00885b7,0xb48fac0e5b8bf5af,0xf46cf5cf40b0b1e7,0xdfe71df7b7cfc71d,0x7b07cf771df5b671,0x8fc0bcb0b7be71df,0x89bf311df7b2c0df,0x87b0e87bbc7bbcbc,0xbf6af0b7b0087b0e,0x8af1e8000d87bbca,0x71df5b87f7b5b4c7,0x81df0cd0cd081dff,0x7b8cf97f7b281df1,0xb6c0df7b8cf081df,0xb2c5b2c7bbbfa7f7,0xb88481df85b887b5,0xb88cb7b581df7b87,0xb171dfb61df5bcb7,0xcb1e87b17f19f7b5,0x7bcbfcbe7fb7f0af,0xb8830df3e87b5bbc,0xf7b1e8cb5bc71df5,0x85b5b1e8cb7b681d,0xbf9af7b7c0df7b1e,0x9cf7b887b5b7b5bd,0xbcb0b00b07b581df,0xf7b7b981df7bacf7,0x882e7bbcbcac0b57,0xb0b681df0b0e7b00,0xbb81df7bcba81df0,0xbd81df0b880bbcf0,0xf971dfcb0b67f7b7,0xdf321df9cfcb0b7c,0x1b887bfbfb800561,0xb5b8a0f31f7bcd1b,0xe87b0e87b5b1b1,0xa0b00fa81df0b7b0,0xebebbcac405bacf8,0xf0b7bac0bace81df,0xbdc0b3c0b7b981d,0xbebbcac0b7c0b00f,0xb501df7b7bac0be,0xb3c0b7b0b7bac0b,0xb8b8bf4f440b1b1b,0xdf70e400888b41b1,0xbf81]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w149,w25,w2,w3,w11,w31],[w0,w25,w39,w2,w3,w11,w31],[w0,w25,w2,w122,w3,w31],[w0,w25,w2,w3,w11,w248,w31],[w16,w0,w2,w3,w249,w11,w31],[w49,w16,w0,w3,w11,w31],[w0,w2,w3,w250,w11,w31],[w16,w2,w3,w52,w11,w31],[w245,w16,w2,w3,w11,w31],[w251,w0,w1,w3,w11,w31],[w0,w1,w2,w252,w3,w11,w31],[w0,w1,w2,w3,w11,w253,w31],[w0,w56,w2,w18,w3,w31],[w0,w1,w2,w18,w218,w31],[w0,w1,w2,w101,w129,w11,w31],[w0,w1,w2,w18,w249,w11,w31],[w0,w1,w2,w3,w254,w11,w31],[w0,w1,w3,w75,w48,w11,w31],[w49,w0,w1,w3,w75,w11,w31],[w0,w1,w2,w18,w3,w11,w83],[w0,w1,w2,w18,w3,w146,w11],[w76,w0,w1,w3,w48,w11,w31],[w0,w1,w3,w48,w11,w31,w147],[w0,w1,w3,w48,w11,w31,w134],[w49,w244,w0,w1,w3,w11,w31],[w49,w37,w0,w1,w18,w11,w31],[w49,w37,w0,w1,w3,w11,w31],[w0,w225,w2,w18,w3,w31],[w255,w0,w1,w2,w3,w31],[w0,w1,w2,w18,w52,w11,w31],[w1,w2,w18,w52,w11,w31],[w0,w1,w2,w3,w11,w148,w31],[w0,w149,w1,w2,w18,w11,w31],[w0,w1,w2,w18,w11,w148,w31],[w90,w0,w1,w2,w52,w11,w31],[w90,w1,w2,w52,w11,w31],[w1,w85,w2,w3,w52,w11,w31],[w1,w85,w3,w52,w11,w31],[w256,w1,w3,w52,w11,w31],[w1,w2,w3,w52,w11,w134],[w0,w2,w3,w257,w11,w31],[w258,w0,w1,w2,w3,w11],[w259,w0,w1,w2,w182,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 346) (nx := stop_x_5) (decHints stop_P 199 [0x1b0a71dfb81df40b,0x1b1b5b5b0b1afbcf,0xc1ea440b00880b5b,0xbeb77fbfbeb49c9,0xeb9beb7b0b7bac9b,0xab8a2b2b0bebeb4c,0x8ebfc21df3cfc0df,0xb0b000e85b0e85b,0xbad21df001c82b2b,0xb93f9fc6fc0dc867,0x7baa3f5b081df2c5,0xdf6b091df181df5b,0xdb091df4b6bdb281,0xf4b581df8cf431df,0x7b82b2b9cf681d,0x8acf0b02fdc2b2b,0xb4b7b7b981df0b7b,0x4b0b4b0e1c191df4,0xa81df0b02f0bdc4b,0xb12fd81dfb81df0b,0xc291df0b0b4b4b80,0xe81df1c58c0b12fa,0x1df191df38c31c9b,0xc31c30e1c0e38c29,0x7b3c0e31cac1caca,0x7eb520df33551c8c,0x2d0b143c337]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((((((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3) ++ stop_d_6_4) ++ stop_d_6_5) ++ stop_d_6_6) ++ stop_d_6_7)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3) stop_l_6_4) stop_l_6_5) stop_l_6_6) stop_l_6_7)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 603 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w2,w3,w260,w11,w31],[w261,w0,w1,w2,w3,w11,w31],[w262,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w263],[w264,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w265,w11,w31],[w0,w266,w1,w2,w3,w11,w31],[w0,w267,w1,w2,w3,w11,w31],[w268,w0,w1,w2,w3,w11,w19],[w268,w36,w0,w1,w2,w3,w11],[w0,w1,w2,w3,w152,w11,w31],[w269,w0,w1,w2,w3,w11,w31],[w270,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w154],[w155,w0,w1,w2,w3,w11],[w16,w156,w0,w2,w3,w11,w31],[w172,w156,w0,w1,w3,w11,w31],[w156,w0,w1,w3,w11,w88,w31],[w271,w156,w0,w1,w3,w11,w31],[w156,w0,w1,w2,w18,w3,w11,w31],[w156,w0,w1,w2,w120,w3,w11,w31],[w156,w0,w1,w2,w3,w195,w11,w31],[w0,w1,w2,w272,w3,w11,w19],[w36,w0,w1,w2,w272,w3,w11],[w0,w1,w2,w273,w3,w11,w31],[w274,w0,w1,w2,w3,w11,w31],[w0,w275,w2,w3,w11,w31],[w0,w1,w2,w3,w276,w11,w31],[w0,w1,w2,w277,w3,w11,w31],[w0,w1,w2,w3,w11,w278],[w0,w1,w2,w279,w3,w11],[w4,w0,w1,w171,w3,w11,w31],[w4,w0,w1,w280,w3,w11,w31],[w0,w1,w2,w3,w160,w11,w31],[w0,w161,w1,w2,w3,w11,w31],[w0,w162,w1,w2,w3,w11,w31],[w281,w0,w1,w2,w3,w11,w19],[w281,w36,w0,w1,w2,w3,w11],[w16,w281,w0,w2,w3,w11,w31],[w281,w0,w1,w2,w18,w3,w11,w31],[w90,w281,w0,w1,w2,w3,w11,w31],[w282,w0,w2,w3,w11,w31],[w8,w0,w1,w2,w3,w11,w31],[w283,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w165],[w166,w0,w1,w2,w3,w11],[w14,w1,w2,w3,w6,w11,w31],[w14,w0,w25,w2,w3,w11,w31],[w16,w14,w0,w2,w3,w11,w31],[w8,w1,w2,w3,w6,w11,w31],[w0,w1,w2,w3,w6,w11,w19],[w1,w2,w3,w6,w11,w31,w19],[w1,w2,w3,w6,w11,w19],[w108,w1,w2,w3,w6,w11,w31],[w36,w0,w1,w2,w3,w6,w11],[w0,w9,w1,w2,w3,w6,w11,w31],[w7,w0,w1,w2,w3,w6,w11,w31],[w0,w170,w1,w2,w3,w6,w11,w31],[w0,w40,w2,w3,w6,w11,w31],[w0,w40,w2,w3,w11,w31],[w87,w0,w2,w3,w6,w11,w31],[w0,w25,w1,w2,w3,w6,w11,w31],[w0,w25,w2,w3,w6,w11,w31],[w97,w0,w1,w2,w3,w6,w11,w31],[w16,w0,w2,w3,w6,w11,w31],[w0,w1,w171,w2,w3,w6,w11,w31],[w172,w0,w1,w2,w3,w6,w11,w31],[w0,w1,w44,w2,w3,w6,w11,w31],[w0,w1,w44,w3,w6,w11,w31],[w0,w1,w44,w3,w11,w31],[w21,w0,w1,w2,w3,w6,w11,w31],[w21,w0,w1,w3,w6,w11,w31],[w21,w0,w1,w3,w11,w31],[w0,w1,w99,w2,w3,w6,w11,w31],[w0,w1,w2,w3,w6,w11,w88,w31],[w102,w0,w1,w2,w3,w6,w11,w31],[w89,w0,w1,w2,w3,w6,w11,w31],[w0,w1,w2,w18,w3,w6,w11,w31],[w0,w1,w2,w18,w6,w11,w31],[w79,w0,w1,w2,w3,w6,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 2223 [0xb0e70e21b21b2272,0xcbc73b1b71b0e73,0xd5b3b3b5b7796967,0x221b51153b003b07,0x4b77699671b1b71b,0x7b0e71e251152b00,0xfb1b771b001b2b4b,0xb3b3b4b699671b1b,0x71d71e2725115774,0x52e19e22e71dfb1e,0xb5b1e15ea1e14ae7,0x770e51555e12bfbf,0xae79e21e79e50e75,0x33b2bfbfb5b5eacc,0x71b0e72b2b1b21b2,0xb005b7796964c71b,0xb37b71b21b251153,0x60e71b1b4b74c4c4,0x751155b004b77699,0x71b01b07b0e74b7a,0xbfb1b774c4c3fb1d,0x4b3b3b4b699671b1,0xbfb2e71da7511577,0x2b36b34c30e24fb5,0x24241154c34c34c3,0x48b2b448b4223232,0x6b3db30e2451352e,0x33244c30b34c32b3,0x4c5c2b2b6b6b2242,0xb73b73ba0e292922,0x3b0e68da1b3b1b71,0xb3b10f0e6ad3b3e6,0x1153b003b032f5b3,0x4b3e671b1b792295,0xbaa4b1e251152b00,0x1b1b790092b4b667,0x4b3b3b4b0e600867,0x68681ea1e2511566,0x2e15e21e61e22b86,0xe61e11e4a2e41e65,0x5e12b0d2b41f3e15,0x61e25e51e66e5155,0xe6b0f6ea1e65e21e,0x1b2c1b2b0b0b20f5,0xa7ba8d0ea81ea8a,0xea8b0feba0e4aa80,0x693698aa88a4c4c0,0x2b2b0e63b9639986,0x6866ad6a960e80ea,0xaf20dff20df39669,0x936993669dd9981e,0x360e1690e698ab1e,0xb4b10f4b651f68a3,0x6fc869fc20f41f02,0x96a2c242f5156b3f,0x30e23269515630f6,0xbbb4348b32322332,0x6b36b32b36b33229,0xe235151e32351133,0xb229bcb4346b3230,0x6292b30b36b32b36,0x81b71b76b6b4b362,0x51158004b2e96968,0x99699671b1b72662,0x2b2b33b51158003b,0x1e9be21e91e79988,0xb1c1e89e91e786e7,0xe2626221e82b1c2,0x3b60e93b881b71b7,0x3b0083b89981e969,0x1b71b72e26265115,0x1158004b2e969688,0x2e15e21e91e284b5,0xe91e11e482e41e95,0x1e91e25e11e83e15,0xc1e51e95e20e5155,0x61e85e59e93e81e2,0x2b2b630e93b60e96,0x1960e9663668968a,0x96681c68a336390e,0xb73ba2b2b929233b,0xb3bed5e640fa1b71,0x29251153b005b0c3,0x1b761f50f4b31c69,0x51155b004b3e671b,0x4b8c3c4b667baa4b,0xb1b7c3f52f389090,0x664b3b3b4b600671,0x8c885b6681ea5115,0x50f32b3228b44323,0x32232311552f3bb3,0x3235135339bab322,0xb361f32b3229b44,0x30e23222e323c3f3,0x81ea1b2c1b9bec32,0x44a800a7ba40f0ea,0xb662f69b9ba8aaeb,0xb3c669fc5b04bed4,0x21e771fee73c3b63,0xb4b5ea4baa4b00fe,0xb5b2b4b2b4b2b4bf,0x9671b1b723bfb8bf,0xb251152b004b2269,0x20022b4b7b3c1e23,0x99671b1b5b1b775b,0x3e25115224b004b6,0xf7e24b4b1c1c5b5b,0x444b1e452e14e2c0,0x1c4b1e11e481f44b,0xb1e11c6b1c6b4b1c,0xfe51555e12b4b2b4,0xb4beb1ceb6bde201,0xeb0beb91fbc4b7be,0xb1c6b4b1c1c4b72f,0x3b0e22b4b0b4b1c0,0x3b22c0f0c282f3b2,0x3b3b223b3b7b3c3b,0x3c3ca1fbc3c77c3c,0x5b005b3c3ca88a77,0x91f0b3c481f43c0b,0x7bbcac7c7c0e3c7c,0x7bfb1b7b7bac3c7b,0xc0e7bfb1b7b1bd3f,0xb000e7ba88a4c7b3,0xc72feb7b0e47beb5,0xb31b1e24c4c0e7b4,0xb223b3b7b3c3b3b4,0x2e2323232320e3b4,0x34fd38b323232323,0xc3392f36b9b4d434,0xe32bb1f2233a2f36,0x33b2fbb33e3f00f0,0xe38c8c39b9d33511,0x30cc1f220e38c8c1,0xe351e34b34b30c2b,0x238c8c354b553550,0x2bd0f9b60f9bd1f2,0xc2f9b33f3f9b9b2b,0xbd2f9be1f9b70f5d,0xff0f2b2be0f9b339,0x24f14fe2f3304f01,0x358f15f34f11ff1f,0x54f44f0e2f5f68f3,0x64f25f03f2bf2f2b,0x8f374f35f78f2b33,0x2f50e380f3384f8,0x321f32324b294f33,0x332b6d22339b13f3,0xe235151e321f2355,0xcc343423f39b3230,0x3db3312f36b9b33f,0x5f45f32b06f2298f,0x63b6d1f343f0b335,0x93b92385b961b72c,0xf85b961b760f76f,0x3b3fb5b2ca1b74cd,0x3b9b33f3f333b30e,0xf3b3ba3ba9ba4f1b,0x3b26f3b3b53f3b16,0x65ffb3b3ba8f5b3b,0x2b1ea1e73b33b33b,0xfd0e3fbfb2b33b3b,0xba1e7ecfae723f33,0xb33bfb3b5b6ea3b3,0x3b9bfb8bfb33b8b3,0x333b30e3b375f9b7,0xb3bb4f3b76f33c2f,0x3b36f3b3b2c3b2c3,0x63fc4f3b3bbd1d3b,0xd4f5d233b43beb3b,0x1b71b756f73b746f,0x86f85f05b66f8a9b,0xf9d4d0e3c7c3c7c,0x73a0df95f33f13f7,0xfcf5a0df796f7a4f,0xa8a8a0dfa9b9bb8f,0xf7c7ca6fd8f8c8f8,0xdfc6fb6fe8fca0d,0xf02b0df5b1b0df0b,0x3f0b440b5b003b0d,0x1f1d03b05b0df3b7,0x1b05b6b0df8a1b7e,0xb0df9bfb1bfb1b9b,0xe7b4c7b4c73f9b7,0xdf9ba9b9bd2f9b9b,0xf8f4c4c89b8a88b0,0xb0bb0df5b9bab0df,0xcae0feb44eb5b009,0xf0f6b8dc96cb0df2,0x976fa01f8dc962ca,0x3b30deb0df09f63b,0xa3ba3304f333b30e,0xa0dfb4f3b76f3b3b,0xdf3b3b93b09f9b8,0x1c0df0c0df3b3bfb,0x3b33b2c0df0d3b3b,0x33b3b2b1e61ea3b3,0x12f3392f0e32b32b,0x8b0df3ea3b3ba1e6,0xb0d3b3c0df9e61ea,0xf638c8c33b0c3b33,0x19f3b909f2c16fe2,0x33b30e3b363b09f8,0xb3b53f3b9b3314f3,0x3b3b9bc8f2c3b2c3,0xdf6c0df3b3b5c0df,0xb33b33b883b3b7c0,0x3b3b1c1e2c02fe93,0x2c98f33a2f331e83,0xb881e2c3e82c3b3b,0xf1e83b1c3b383b83,0xc0df96863b62ca24,0xfd8f2caf1f3205b8,0xc0df3bcd969b9c0d,0xd6f9b3b00cc0df0b,0xfc0df03b0ec0df3b,0x1d0df29f962ca11f,0xa6f2ca34f0d93b90,0xdf7b5b44f4b05b96,0xdf3d0df2d0dfca0,0xb4b2205b3b39f83c,0x6d54fc1fb1f2b2b4,0xfe8f66f36f26f06f,0xdf49ff8f6b0dfb6,0xf85c0df88fb0df6d,0xd0df7d0df29f8c0d,0xb00f6f0e6f3b3b8,0xf2f59f90f07f9b0b,0xdc80dc6f7bfb]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w90,w0,w1,w2,w6,w11,w31],[w0,w1,w2,w3,w43,w6,w11,w31],[w0,w1,w2,w3,w43,w6,w31],[w0,w1,w2,w3,w43,w11,w31],[w0,w1,w2,w3,w43,w31],[w93,w0,w1,w2,w3,w6,w11,w31],[w93,w0,w1,w2,w3,w6,w31],[w93,w0,w1,w2,w3,w31],[w284,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w6,w11,w31],[w0,w1,w2,w3,w177,w11,w31],[w0,w1,w2,w3,w11,w65],[w0,w1,w2,w3,w66,w11],[w69,w8,w1,w2,w3,w11,w31],[w69,w1,w2,w3,w11,w31,w19],[w69,w1,w2,w3,w11,w19],[w69,w0,w170,w1,w2,w3,w11,w31],[w69,w0,w25,w1,w2,w3,w11,w31],[w69,w0,w25,w2,w3,w11,w31],[w97,w69,w0,w1,w2,w3,w11,w31],[w69,w16,w0,w2,w3,w11,w31],[w285,w69,w0,w1,w2,w3,w11,w31],[w69,w172,w0,w1,w2,w3,w11,w31],[w69,w0,w1,w2,w3,w11,w88,w31],[w69,w89,w0,w1,w2,w3,w11,w31],[w69,w0,w1,w2,w3,w11,w31,w286],[w69,w0,w1,w2,w18,w3,w11,w31],[w79,w69,w0,w1,w2,w3,w11,w31],[w69,w0,w1,w2,w3,w11,w31,w287],[w288,w69,w0,w1,w2,w3,w11,w31],[w289,w0,w1,w2,w3,w11,w31],[w0,w290,w1,w2,w3,w11,w31],[w8,w0,w1,w2,w3,w11,w19],[w8,w36,w0,w1,w2,w3,w11],[w8,w0,w25,w2,w3,w11,w31],[w16,w8,w0,w2,w3,w11,w31],[w8,w0,w1,w2,w18,w11,w31],[w90,w8,w0,w1,w2,w11,w31],[w0,w1,w2,w3,w291,w11,w31],[w292,w0,w1,w2,w3,w11,w31],[w12,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w183],[w184,w0,w1,w2,w3,w11],[w293,w0,w25,w2,w3,w11,w31],[w16,w293,w0,w2,w3,w11,w31],[w293,w0,w1,w2,w18,w3,w31],[w79,w293,w0,w1,w2,w3,w31],[w0,w1,w2,w3,w11,w294,w19],[w36,w0,w1,w2,w3,w11,w294],[w0,w185,w2,w3,w11,w31],[w0,w1,w2,w186,w3,w11,w31],[w295,w0,w1,w2,w3,w11,w31],[w0,w187,w2,w3,w11,w31],[w0,w1,w2,w3,w188,w11,w31],[w0,w1,w2,w188,w11,w31],[w0,w1,w2,w296,w3,w11,w31],[w0,w1,w2,w296,w11,w31],[w0,w1,w2,w3,w11,w297],[w0,w1,w2,w3,w11,w298],[w15,w0,w1,w2,w18,w3,w31],[w12,w0,w1,w189,w3,w11,w31],[w0,w1,w189,w3,w11,w31],[w12,w190,w0,w1,w2,w3,w11,w31],[w12,w190,w0,w1,w3,w11,w31],[w190,w0,w1,w3,w11,w31],[w0,w1,w2,w3,w299,w11,w31],[w191,w0,w1,w2,w3,w11,w31],[w12,w0,w1,w2,w3,w11,w19],[w12,w36,w0,w1,w2,w3,w11],[w12,w0,w25,w2,w3,w11,w31],[w16,w12,w0,w2,w3,w11,w31],[w215,w12,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w114,w11,w31],[w300,w0,w1,w2,w3,w11,w31],[w301,w0,w1,w2,w3,w11,w31],[w36,w0,w1,w2,w3,w11],[w116,w0,w170,w1,w2,w3,w11,w31],[w116,w0,w25,w1,w2,w3,w11,w31],[w116,w0,w25,w2,w3,w11,w31],[w16,w116,w0,w2,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 2237 [0x90f3b0200223b3b2,0xb2b2b03f0c2b3b2b,0xb3bab0df0b0df3b3,0xf3b0b03b03b83b83,0x1b0df1d5b9ba4f35,0x290f6c0df0c0df9b,0x3b33ba5f3b03be6f,0xd0df3374f333b30e,0x1d3b3ba8f3b5b9bf,0x1c0df3beb0dfbd3b,0x6f7c0df3b19f3b3b,0xb33b303ba5f0e3be,0xf00f32b32b4b0303,0xb1b5b1b71b75b745,0xb0df1e5b2b0df5b5,0xd0dfbc0df5b9696b,0xe3bdc3b5b20205b1,0x2b32b38c8c351150,0x2b33b3b2b32b32b3,0x5b55f33e3f0e32b3,0x5b1d3b3b5b1d5b1d,0x38c8c379f0e5b69f,0xf2e0df5bdc3b3bdc,0x3b5b38c8c35b3e0d,0x8c8c33b0c3b33bdc,0x8f5b90f24e0df9b3,0x80d9b3b0dfc4ffb8,0x89f9b3b0a5f3bf6f,0x3b383f3ba5ff6f3b,0x3bfb3384f333b30e,0xd63f3b9b3b3b65f,0xb83b83b3b2c0df3b,0xfb06fe03b33b33b3,0xe33b3b2b1e8fb2b3,0x3bfb1e843f33b2f0,0x3b3b83fb8cfb3c3b,0x3b733b3b0c3b32e8,0x3b0e93b6773b0e1b,0x3511583f5b0e3b66,0xf323b23b0e25b5b3,0xb3b1b71b73b72221,0x93b96963b69b73f1,0xb083f5b3b3b90f22,0x20200e251153b003,0xb99f5b5b1b71b71e,0xb6b965b695b965b5,0x25115220e3b03b06,0xf443b3b2e452e1de,0xdf3b3b6b1e11e4a9,0xe0df6bae0df6b9e0,0x3bb9f3bce0df1e1b,0xb1e22e51559e25e1,0x3b3bee0dfebdbeb6,0xb0f0dffe0df3e5eb,0xdb3b3b6bc9feb0be,0xdf1e5db0b0b6b1e5,0xf4b21e53b0b3b2f0,0x7b3c4b2b1e23b282,0xf17f2d2550e25232,0x6b2d0c0c2d4c0c22,0x4b2b0c2b0c2d2d0c,0x21f9e20c2d2d0c4b,0x5f6b9c4c6bd9f3e2,0xf4ca0f27f4c2b2bb,0x4c2d4c22f37f4ce9,0x6bc5f6b47f2b2b6b,0xff9f6b2de4f6bd5f,0x7f2b57f2b001df0a,0x2d2d301df2b2d2b6,0xee0df41b79b401df,0x1b1b772501df7b5f,0x7f21affe0df45b07,0xf73c3c4c6b701df2,0x73f7ca88a77c801d,0xb99f5b7c0e07c5b,0xf0df0b7c4a9f47c,0xc3c7c7c3c7c901df,0xa01df7c7ca0f17f7,0xf3af2af4c4cb01df,0x45b07c201d077f4a,0xb7b1bfbfb1be9f0b,0xb5b005b9b4ca88a7,0xe4cc9feb4c0e44ce,0x22f4c7b4c4c7b7c0,0x11b721eb14c4c37f,0xb9e0df96cb0df2d5,0xdf011df0029647fd,0xafc5f111df20bae0,0xbe0df920d94c5af2,0x1df112513afd5fdb,0xdf03b90f59f2d31,0xf4af001df2f0dfce,0xf03b7af4c39f6b6a,0xf1125177f57f0bb9,0x1df4c711df2d611d,0x34b2d51210b13b81,0x664b0e94b671b1b7,0xb5b1e351152b0e4b,0xb1b72b2b333b0307,0x154b4b2002699671,0x321f234b4b5b5b51,0x32b3222b32b32b44,0xb8af30e23231152b,0x235135332b87f339,0xb3222b32b32b443,0x7f2232321e3232b3,0xbc773f3c2ba7f9b9,0xb005b3c3ca88a73c,0xf3c7c3c3c0b440b5,0xc3c7b7bbcac97f8a,0xfb1b3c7bb7f3c7ba,0xa88a9b7b3c7bfb1b,0x7beb44eb5b000e7b,0x4b3c7b9b9b7b4c7b,0xb004b20e024b890f,0xf2b2b4b24b20b4b4,0x7b7bb7f3c7ba7f87,0x220e2b4b1c1c4b4b,0xb0b00883b3b4b4b,0xe2020223c3c2b2b,0xcdc1b3b1b71b73b7,0xb0e3b5b3b229696d,0x2051153b03b083f5,0x4b22699671b1b702,0xb7b3c1e251152b00,0xe98671b1b7002b4,0x115024b3b3b4b663,0x52e1de200220e025,0x2b6b1e11e49af6e4,0xb1e15b6bbb6bdc2b,0xfe51555e12bdc2b5,0xb5bebdbeb6bde203,0xeb0bebc7f5beb2be,0xb6bdb2b2b6b021df,0x7002b0b0b5bdb0b0,0xc5bdc5ba88a71b1b,0xb5b49af45b0b05b3,0xc7c5b0e05b5bc7f0,0xb05b05b8005b5b87,0xa0e05bfbfb71bfb1,0xeb05b7b5bdc7ba88,0xe0021dfeb5b0e45b,0x5b2b0e05b4c4c5b0,0x2b33b83f5b2bfc2b,0x2b32b5b30e2b3b3b,0xb02bdc00885b5b1e,0xb88fbfb002b1e032,0x323231e231e2b3b3,0xb43434aaf38b9bbb,0x222b33baf336c336,0x335151e3235110e3,0x1df39b0b0b3231e2,0x1fdb336bcc343432,0x33c1ea1e7222b333,0x1df33aaf331e037c,0x1e71b0e01b05e732,0xb8b31e01ea1e01ea,0x2b4b34b2321e038,0x96001b71b731fbaf,0x4b0051153e04b896,0x699671b1b723b323,0x2b2b33b51153e0,0xe05e21e73b30083b,0x71b0e01b05e73e21,0x21df01ea1e01ea1e,0x21e00b8b2b0b1e05,0x1b71b74c3b3bfb7e,0x3b00969683b3b800,0xb0c3b0b1e0621df0,0x1e09e251153e03b3,0xe04c3b3bfb1e83e2,0x83b3b80bfb4cfb3,0xb1e0621df01e81e,0x71b77e21e03b0c3b,0x9696004bfb7b4b1b,0x1e051153e04b884b,0xe21e09e20b4b2b4b,0xb3e04bfb7b4b1e83,0x1e04b884b7bfb7bf,0xe00b4b2b4b1e01e8,0xe05e452e11e09e21,0x1e01e11e01e81e13,0x80e51551e09e25e1,0x1e53e0ebfbebfb1e,0x1e51e01e51e01e8,0x80521df5b0e02b2e,0x331e0621df3b03c0,0x80b0b00883c81e2b,0xc3dc36835b2c2c38,0x2c1e8330e82e3831,0xe83f20df31c1e91e,0x9821df33721df331,0x9e91e2c3e81e2c3e,0xe8691e831c8c31e8,0xdc3dc3a376fa8891,0x65b5b338382e36b3,0x86b36b36b1ea02fe,0xa21df33921df0e38,0xb885b1eab21df6ea,0x233b88c8338c8c35,0xb71b73b5b2b2b020,0xb5b3b3b9696dcdc1,0x2511520020c3b3,0x6996774b0e1b4b72,0xb4b3511520024b4b,0xb4bd21dfc21df2b2,0x3234b8c5b4b7b3c7,0xb33721df6c338b44,0x2c21df32b3921df6,0xf30e232232331152,0x32351351e39be21d,0xb33821dfdb339b44,0x2d21df32b3a21df6,0x21df2232321e3232,0xb1e8a71b1b7009bf,0xb05b3c5bdc5baa5,0xe21df0e00e5b0b44,0x5b8005b5b8f21df,0xe05bfbfb71bfb1b,0xdc7bb21dfa5b1e8a,0x5beb44eb05b7b5b,0x12269361c69b9b0e,0x1df1b71b70e52212,0xb131df5596969b03,0x22151153b005b553,0x4b55699671b1b71,0xb7b3c50e251152b0,0x671b1b71001552b4,0x110e54b3b3b4b699,0xe50e1550b0b50e25,0xb4cc4db46bde200f,0xb6bcc40b493fcc42,0xa3fdb0b0b6bdb2b2,0x8c7cc758c72b0b0b,0x6bdb23cc71b1b775,0xa88a70b431df70e4,0xb000b3c0b031df0b,0x47c7c531df93f0e0,0xcb0b44631dfcb0b4,0x440b441b41b0bcaf,0xeb7beb9beba88a,0xeb0e4cc4eb0b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w116,w0,w1,w2,w18,w3,w11,w31],[w36,w0,w1,w2,w3,w11,w19],[w36,w1,w2,w3,w11,w19],[w0,w25,w2,w3,w11,w31,w19],[w0,w1,w2,w3,w213,w11,w31,w19],[w172,w0,w1,w2,w3,w11,w31,w19],[w0,w1,w2,w3,w11,w88,w31,w19],[w89,w0,w1,w2,w3,w11,w31,w19],[w0,w1,w280,w2,w3,w11,w19],[w271,w0,w1,w2,w3,w11,w19],[w0,w1,w46,w3,w11,w31],[w47,w0,w1,w3,w11,w31],[w0,w1,w2,w18,w3,w11,w31,w19],[w0,w1,w2,w3,w11,w224,w31,w19],[w79,w0,w1,w2,w3,w11,w31,w19],[w90,w0,w1,w2,w3,w11,w31,w19],[w0,w1,w2,w120,w3,w11,w19],[w37,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w91,w3,w11,w31],[w92,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w195,w11,w19],[w302,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w3,w94,w11,w31],[w0,w9,w1,w2,w3,w11,w19],[w7,w0,w1,w2,w3,w11,w19],[w0,w170,w1,w2,w3,w11,w19],[w13,w0,w1,w2,w3,w11,w19],[w0,w25,w1,w2,w3,w11,w19],[w0,w25,w2,w3,w11,w19],[w97,w0,w1,w2,w3,w11,w19],[w16,w0,w2,w3,w11,w19],[w0,w1,w171,w2,w3,w11,w19],[w0,w1,w2,w3,w213,w11,w19],[w215,w0,w1,w2,w3,w11,w19],[w172,w0,w1,w2,w3,w11,w19],[w0,w1,w99,w2,w3,w11,w19],[w0,w1,w2,w3,w11,w88,w19],[w102,w0,w1,w2,w3,w11,w19],[w89,w0,w1,w2,w3,w11,w19],[w0,w1,w46,w2,w3,w11,w19],[w0,w1,w46,w3,w11,w19],[w47,w0,w1,w2,w3,w11,w19],[w47,w0,w1,w3,w11,w19],[w0,w1,w2,w18,w3,w11,w19],[w0,w1,w2,w3,w11,w224,w19],[w79,w0,w1,w2,w3,w11,w19],[w90,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w91,w3,w11,w19],[w92,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w3,w94,w11,w19],[w95,w0,w1,w2,w3,w11,w19],[w0,w1,w2,w3,w133,w11,w31],[w0,w1,w2,w303,w3,w11,w31],[w0,w1,w2,w3,w304,w11,w31],[w0,w1,w2,w3,w11,w19],[w108,w0,w25,w2,w3,w11,w31],[w108,w172,w0,w1,w2,w3,w11,w31],[w108,w0,w1,w2,w3,w11,w88,w31],[w108,w89,w0,w1,w2,w3,w11,w31],[w108,w0,w1,w2,w18,w3,w11,w31],[w108,w79,w0,w1,w2,w3,w11,w31],[w192,w0,w2,w3,w11,w31],[w0,w1,w2,w3,w118,w11,w31],[w193,w0,w1,w2,w3,w11,w31],[w194,w0,w1,w2,w3,w11,w31],[w36,w0,w170,w1,w2,w3,w11,w31],[w36,w0,w25,w1,w2,w3,w11,w31],[w36,w0,w25,w2,w3,w11,w31],[w16,w36,w0,w2,w3,w11,w31],[w285,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w171,w2,w3,w11,w31],[w36,w0,w1,w2,w3,w11,w286],[w305,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w18,w3,w11,w31],[w36,w0,w1,w2,w3,w11,w134],[w230,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w3,w11,w287],[w288,w36,w0,w1,w2,w3,w11],[w36,w0,w137,w2,w3,w11],[w36,w192,w0,w1,w2,w3,w11]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 2611 [0xa3f4b131df4b58c5,0xdf45544556bdbcaf,0xd7f52b56b56c5831,0x232324242e7f5bb5,0xb41144e5f3232323,0xf7feaf1db11daf16,0x8f9e50b1108f2b11,0x1e4f4f6e41514e51,0xb0bcbdb0c0cab1e1,0x10c0b0b28f3e1db0,0xf4e5f447c17f9d5e,0xb448b448b8b40bf4,0x4aab440eab8b7478,0x441df341df84844a,0x443c641df44541df,0xf45bbb44841dffaf,0x48b0c4404040941d,0x5115b41dfa41df96,0x19511523911c41df,0x8bab0b96dbd41df1,0x5011e41df5115964,0x3596abdb0d119511,0x4ab5445150c0e352,0xf5bb5f41df52b511,0x525359190e15051d,0x2b511151df455445,0xc0e315ab5ab5ab5,0x1e61e4116164ab15,0xf2e136b36b36b36b,0x61e11e4a2e41e6da,0x1bf0d0d0bf62e15e,0xc1e492e100fe95e1,0xaf2e11e83530df31,0xe11e81e11e482e4e,0xdf341df28fc1f235,0x14b511580bfab451,0xdf4b3bf2bf551df1,0x1580d48b0b05b851,0x51158b423011dc51,0xd441df0b951df110,0xc3c113b51150dc80,0x3b3c2b4bf81bf0c0,0x5150c3525280f535,0x541df5b51df54454,0xbf5bb51e156b6c54,0x53553b14bf2bf155,0x5116b56c5454520e,0x1df152b3156bf5bb,0xb5214b2b3bf11464,0x7f7f10e4b354b254,0xc44b1b74b71b4b1b,0xe15b004b11969643,0x5524b0e13c4b14b2,0x3b11699671b1b72,0x42b133b13b2e15b0,0x13b3b851df4faf3b,0xf54451552350c30e,0x2b51156b6c54841d,0x55253501151157bf,0xb56b56c58bf45544,0xbb150c315119bf52,0x8f133505015b114,0x44941df5b41b71b7,0xdc5b3b4b3b4b9696,0xb432325b1e15b4e1,0x8b0e48b46b6bd1f8,0xf8bbb8b630df2b2b,0x48b48b0e4114630d,0x8b0e48b23322e48b,0x149c8b9c8b9c2b2b,0xb0e48b4db9c60f41,0x328b2abf8b320e48,0xb42b4ccb5fd0f42b,0xf8bbb8b446b8bab8,0x8b42b0e48b4114bb,0x2b23321e4abab0e4,0xbbb2b446b2bab2b4,0x2b41e2b44114cbf2,0x21e4ab2b0e48b0e4,0xcc27f5d8b448b323,0xb8bdbfab8b8b48b4,0xbf2b2b8b561df6b8,0x48b48b48b4110e4e,0x44abab4e48b0e48b,0xb7c0cf8b44fbf38f,0x70f4d7cabbbbbab8,0xdfbbbb7c8afa0f7c,0xab8bf4f93fe5fe21,0x8bb61dfab8ba61df,0xb0e4d61df8bc61df,0xbabbbabbbab8b448,0x3cfab2cfbbab1cfb,0xb48f4cf171dfab44,0x44671df6cf5cfbbb,0x4971df871df771df,0xf48b2332a71dfbb4,0x2b2b8b6b8bab8b05,0x9fe1f4110e4c71df,0xf44abab0e48b40be,0xb4c1e405fde4bb7c,0x7f4cd2f9b4c9b4c9,0xc4cc49b4c9b4c9b3,0x4bb9cbb9cbb9cbb9,0xf71dfbbbbe71df3e,0x26b2081df6b325e4,0x8bab6b6be0f2b2b3,0x6c6b2b2b9cab48b4,0xb116b181df6bbb6b,0xb2bab6b6b2b2b6ba,0xb8b2bab0c2b32322,0xbbb42b42b4281df2,0xfbb6c2b6c0e2b6bb,0xbb2b2bbb2b2b6c8c,0x581dfbb2b2b481df,0xb23322b11681df2b,0xbbb0e2b6b2b8b442,0xc0e2bab112b9cf2,0xbacf2b6b2b2b9cab,0xc3981df36c2ab6b6,0xb6b2b2b8b448b226,0x1df116cbb6cbb6c6,0xdbdb47ff0f2b2ba8,0x2b6b2b6bbbbbabab,0xf3232bbbb6cb81df,0xab48b48bcb6b6b24,0x6c6bbb2b2b0e6b9c,0xab0e6bbb6bab116b,0xff1f6cf20dfbbbcf,0x30df6c0b0b3232c5,0x6c8bbbab1cfbbab6,0xcf6c46c48b4d81df,0xe81df0e6c6bbb6ba,0xb6b2b6c2bf81df6c,0xdf36b26c11091df6,0xb0e46b8b226b3191,0xdf2b1e6b291df8b6,0x91df491df6b2b391,0xf6b6bab116b6c6b5,0x9cab6b9c0b0b6b11,0x91dfab6bbb1e6bbb,0xe6c8b448b2332bb6,0x6c6b6b791df2b2b0,0xbdbd5f34f891df11,0x6c6bbbab2cfbbabd,0xb52326c991dfbb6b,0x5e416b6b15f36b36,0xa91df2b2b6b114ab,0x6b16bb91df6bbb6b,0x81df6bb81df6b8cf,0xdf16b0e1991df6be,0xf36b36b36b1e4c91,0xf136b36b3e4f6b58,0xb1e11e43cf6e41da,0xf6be91df6bd91df6,0x91df10a1df6bf91d,0xa1df2a1df1a1df1c,0x2e425325e14a1df3,0x2b2b6c115a1df4ab,0x3ab16bab6cab6cab,0xb1e41dbf9f68f36c,0xab6cab6cab6cab4a,0x36c0e1c91df16b6c,0xcab6c6a1df2e4ab3,0x91df1ab6cab6cab6,0xdff5f3530df1e41c,0x3bb3530df30af530,0x1e4171df2e41eaf1,0xa1dfbbbb7a1df1e1,0xaa1df9a1df325e18,0x4f44fb1f32ba1df2,0xa3f2b2b87f001df5,0xf4cf38f48b48b28f,0xdf6c6be71df7cf48,0xfea1df6bda1dfca1,0x1dfbcfbbbb6cfa1d,0xbbbb7a1df1a1df69,0x1b1df110b1df2b2b,0x1df2b1df2bbbbb2b,0x2b2b5b1df4b1df3b,0x2b8bbbbb0b0b3232,0x2b6b42b42b46b1df,0xbbb2bbb2a1df6c2b,0x2b117b1df2bbb1e2,0x8b22bb38b1df3bb2,0x6b9b1df8bbb0e4bb,0xb2b2bccfbb6b6c6c,0x2b57ff2fbb1df11b,0xbb5cfbbfbf0b0b2b,0xb2b2bbbbb3a1df1e,0x442b2332bbcb1dfb,0xcf0e2b6b2b6c2b8b,0x3f2b2bdb1df112bc,0xbf71df6cf0c0e2b0,0xe2b8a1df4a1dfbb2,0xb1df322beb1dfbb0,0x4f25f35267f280ff,0xc1df2e41f7f367f6,0xb4671df0e41c1df0,0xb0b1df1e16c6b6c6,0x2b1df12b2c1dfbbb,0xb3222b2b0e1eb1df,0x16b2b6c2b1e42552,0x312b3c1df2bbb2b1,0x1df4412b32b78f2b,0xe12b2b3b1df11477,0xf335232301df02f0,0x971df871df2e4108,0xb1df116c6b6c6b44,0xf4b1df2b4c1df2b0,0x532bb1e1bb11cb1d,0x6c6b5c1df4bb2e42,0x16c1df2b2bbb6b6c,0xb33401df94f1bb1,0x1df1144a71dfbb41,0x12525220e1bbbb5b,0x69647c1df1b71b72,0x5b113b8c1df119,0x4b225254b251e13b,0x69643c1b71b72122,0x2b4b1e12b004b119,0x1b71b72122050511,0x13b4b3b4b969645b,0xe41514e221f7e25e,0x2b2b6b1e11e405f6,0xccf3e16c6b6c6b6c,0x48b70b45e12bbb2b,0x43c47c1df4a4847,0xc447c13f05f445b0,0xc1dfabab448b8b47,0x1236c9131ac1df9,0xb6c913148bab6c31,0xccf4b8c1df4b131a,0x6bbc1df9c1df6d23,0xac1df8b423bb0131,0xbc1ea3e7cc1dfee7,0x1df553fbfb5b30c3,0xbfb5b1e55ea0e583,0x52b121233b5e50cf,0xdc1df1b71b75518f,0xb559696db3bec1df,0xe53b005b53b550b3,0x71b1b72112513b10,0x14b50c004b556996,0xc7b3c5d7f4b30e51,0x110554b54b0b4b1,0x99671b1b0b1b770b,0x110b0e54b3b3b4b6,0xbdb0e0b5e7f330e5,0x75fc1df7550b50b5,0x750d1df75115471b,0x1d1dfdb42371b1b7,0x7440b5ccc0b45115,0xb0b3d1df2d1df0b,0xc0bdc1df0ba88a77,0xdf4d1df0e0b000b3,0xb47cf4f4e5f0b5d1,0xc7d1df0b446d1dfc,0xf0bcbcb0bcb0b0b5,0x1df9d1df0b0b8d1d,0xbd1dfeb41b2e0bad,0xa88a3e40b441b41b,0xb00eb7bebec1dfeb,0xbeb44eb2e4eb4eb0,0xeb151eb44ebeb44e,0xeb1eb1eb1eb15121,0x8c50e1b511eb1eb1,0xdf6a2c45c0c443d4,0x5115115ab6965cd1,0x41144cb311215665,0xb11cb2b11dd1df15,0x2b15141412131510,0xb995511db10b1db1,0xb4b5ed1df55b7b4c,0xdb8d1df28f5b00b4,0x5110b0b5115fd1df,0x49d1df3112154b0e,0xe1df15db116b4114,0x141412131510b110,0x5110c10b1510c10c,0xb0e5114ad1df53b5,0xe1df1440b3112150,0x1dfdb116bcc14111,0x1df12b113e1df12e,0xb14141213151154e,0x5511510b10b10b10,0xc9e5cc5545540b00,0x30c34c3db34c3444,0xc4cc4db49c30b34c,0xccc40b45e1dfcc40,0xfdb0b0b9cdb0c0c9,0x5545450c0b0b6e1d,0xeb6b5521eb255cc4,0xeb5ceb2beb5cebdb,0xbeb3d3ebeb9beb0b,0xbeb5ceb0ceb5cebd,0xeb0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w36,w192,w0,w2,w3,w11],[w36,w0,w1,w2,w235,w3,w11],[w36,w306,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w3,w118,w11],[w36,w193,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w3,w11,w238],[w36,w194,w0,w1,w2,w3,w11],[w36,w0,w9,w1,w2,w3,w11],[w7,w36,w0,w1,w2,w3,w11],[w36,w0,w170,w1,w2,w3,w11],[w13,w36,w0,w1,w2,w3,w11],[w36,w0,w25,w1,w2,w3,w11],[w36,w0,w25,w2,w3,w11],[w97,w36,w0,w1,w2,w3,w11],[w16,w36,w0,w2,w3,w11],[w36,w0,w1,w171,w2,w3,w11],[w36,w0,w1,w2,w3,w213,w11],[w215,w36,w0,w1,w2,w3,w11],[w172,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w99,w2,w3,w11],[w36,w0,w1,w2,w3,w11,w88],[w102,w36,w0,w1,w2,w3,w11],[w89,w36,w0,w1,w2,w3,w11],[w36,w0,w1,w2,w18,w3,w11],[w36,w0,w1,w2,w3,w11,w224],[w79,w36,w0,w1,w2,w3,w11],[w90,w36,w0,w1,w2,w3,w11],[w0,w241,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w307,w11,w31],[w0,w1,w2,w308,w3,w11,w31],[w0,w1,w207,w2,w3,w11,w31],[w208,w0,w1,w2,w3,w11,w31],[w37,w0,w170,w1,w2,w3,w11,w31],[w0,w309,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w209,w11,w31],[w0,w1,w30,w2,w3,w11,w31],[w0,w1,w42,w3,w11,w31],[w34,w0,w1,w3,w11,w31],[w0,w1,w2,w3,w123,w11,w31],[w72,w0,w1,w2,w3,w11,w31],[w0,w25,w1,w2,w18,w3,w31],[w79,w0,w25,w1,w2,w3,w31],[w37,w0,w25,w1,w2,w3,w11,w31],[w0,w25,w30,w2,w3,w11,w31],[w80,w0,w25,w2,w3,w11,w31],[w0,w25,w42,w3,w11,w31],[w34,w0,w25,w3,w11,w31],[w0,w25,w2,w3,w123,w11,w31],[w72,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w3,w11,w31,w38],[w243,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w3,w88,w31],[w89,w0,w25,w2,w3,w31],[w0,w25,w2,w18,w3,w11,w31],[w0,w25,w2,w18,w3,w31],[w79,w0,w25,w2,w3,w31],[w90,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w120,w3,w11,w31],[w0,w25,w2,w3,w11,w31,w134],[w230,w0,w25,w2,w3,w11,w31],[w37,w0,w25,w2,w3,w11,w31],[w0,w25,w2,w3,w195,w11,w31],[w288,w0,w25,w2,w3,w11,w31],[w0,w310,w1,w2,w3,w11,w31],[w0,w25,w2,w3,w11,w31],[w0,w1,w2,w3,w311,w11,w31],[w0,w1,w2,w96,w3,w11,w31],[w97,w0,w1,w2,w18,w3,w31],[w16,w0,w171,w2,w3,w11,w31],[w215,w16,w0,w2,w3,w11,w31],[w16,w0,w280,w2,w3,w11,w31],[w16,w0,w2,w18,w3,w11,w31],[w90,w16,w0,w2,w3,w11,w31],[w16,w0,w2,w120,w3,w11,w31],[w37,w16,w0,w2,w3,w11,w31],[w16,w0,w2,w3,w195,w11,w31],[w0,w312,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w313,w11,w31],[w0,w1,w2,w314,w3,w11,w31],[w0,w1,w2,w3,w315,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 3035 [0x9b9e5831df55cc55,0xb5cebdbeb3deb3eb,0xbeb7e1df5ceb0ce,0xdf3db3ec8e1dfeb,0xc30b3730df30c373,0xfdb0b0bcbdb0c0ce,0x2e56c50c0b0b9e1d,0xdb43d3212336b56b,0xbdbae1df55cbcb4,0xbcbdb2b2bbe1df0b,0x6b0e56b56b5db0b0,0x6b55db446b213255,0x33db0b0b6bdb2b2b,0xf2b50b0bdb6b9ccb,0x3212332b52b2e518,0xde1dfce1df42b45c,0xb55db2b2b6bdb2b,0x2b52b0b0bee1df0b,0xc2132552b0e5d7f5,0xf550cdb0c6b0c445,0xf1df330c0b0bfe1d,0xb50b0bdb0c1f1df0,0xb3212330b50b2e5b,0x40b42f1df0b5c0b0,0xdb0b0b6bdb0bcc0b,0xdf0b4f1df0b3f1df,0x6f1df0b2b0b0b5f1,0x550b0e5e7f50b0e5,0xb47e1df5c0b2132,0x1df0bdb0b6b0bcc4,0xe0b33550b2b0bfe,0xb53d5440b7f1dfdb,0x4db0e6b32323d9c6,0xd0b0b6b3d2b2b6b4,0x59c5c9c5c46b6b43,0xb38f1df3db25dbdb,0xc2b2bdb446b6b22d,0xbdbdb449c0b0bdb9,0xf1df5449ccb6b446,0x1e2b32325ccc5c59,0xb0b5c446bdbdb6b,0xc42b2b4cc5caf1df,0x33252b0c53d3dcc5,0xb446b2bdb2bcc2b2,0xc0c44bf1df0b0b2,0x3d2bcc5c2b440e2b,0xbcc0b5c5cf1df544,0x25c2df1df5c325c0,0xc6b0b0b5ccccc5c3,0xdf6b5cdbef1dfdb5,0x44002df2b2b5cff1,0xcc5ccc5ccccbcb5c,0xdf3d3dcccc40b0b4,0x5ff4fe5f202df102,0xc0b402df302df0b0,0xbcb0bcb0b7e1df5,0x1e0b0f1df0bce1df,0xdf7c602df502df5c,0xf7ceccbcbec5c702,0x1df0b0b7c97f7c33,0xfeccb802dfcb5cf2,0x2df5ca02df5c902d,0xcbcbeccbec0eccb0,0xd02dfcb0bc02df0b,0xdf0b0bf02dfe02df,0x3250b0b5112df012,0xb0bdb0b93fcc0b23,0xb1e4212df0b2b0b6,0x312dfcb0b0b440e0,0x4ebcc4412dfeb40b,0xc4cc49c49c44c44c,0xcebcbeb0e493f0ec,0xb1f1dfebde1dfeb9,0xc9b4c9b4c0beb0be,0xc9b0b0b4c9b4c9b4,0xfcb0b0b9ccb9ccb9,0xbab612df0b0b512d,0xdf6b5712df5ec9c6,0x46b2b2b32326bae1,0xbdb6b2b2b9cec49c,0x2b2b6b812df0b0b6,0xb50c2b0c0c2b0c6b,0x2df2b32322b20c52,0x4a12df2b3d2b3d91,0xe2b6bcbcbcc2b42b,0xbcb2b2bcbdb2bdb0,0xb2b0bb12dfcb2b2,0x33252b0c52bc12df,0xb0e2b6b2b9c442b2,0xc0c2b0cd12df0b0,0x12df2b6b2b2b9cec,0x4db23325dbdb56be,0xb0bdb6b6b2b2b3d4,0xd2b2b3edb6cdbcb0,0xb2b6b2b6bcbcb3d3,0x26b5cb5cb9c6b0ec,0xb0b9ccb49c46b323,0xb6bdb6bcb2b2b6b0,0x6c0bcbf12df6b0b0,0xbf20df0b50b53e0b,0xb022df0b32320b2d,0xb0bc02df0b3d3dd,0xc0b40b4122df0b3d,0xdb0e0b6be12dfdbc,0xb0b2b0b0b222df0b,0x40b0b233250b0b50,0x6b0b322df9c0b4cc,0xf0b0b422df2b0b0b,0xb6b0e0b622df522d,0xb0b0b6b9c6b6b1e0,0x722df0b6b0b0b6bc,0x44db23325dbdb50b,0x22df2b2bdb0b0b3d,0xb3d1edb6cdb6b6b8,0x6b0b6bcbcbd02dfc,0x1df6e1dfccf28f0b,0xbfe1df5922df59e,0x32327f1df3f1df0b,0x45c45c2b2ba7f06f,0xff02dfe02df102df,0x2dfdb6b512df312d,0xdfc22df6bb22dfa2,0xdff12dfcbcbdbd22,0xb0b0b0e2b0b0b722,0x20b50b51e0b2b0b2,0xe22df0b5c0b0b323,0xdb0b0b6bcc0b40b4,0xb0b50e0b2b0e0b2b,0xb4cc40b0b233250,0xb6b0bdb0bf22df5c,0x2b3e0bbb0e0ba3f0,0xb012df0b202df0b,0xb0c50b2b0e0bcb0b,0xdb2b5c442b233252,0xb0ca3f2b0b0b6b2b,0x2df2b2b0b0b0c0c2,0xb0b2bcb2b612df11,0xf1e39c39977990b2,0x61b1b661b1b68f1d,0x511580084b3b3b4b,0x6772b2b323b28799,0x91b61b699871b61b,0xc4b23251153b0089,0x680e71b61b6999c9,0x1158004b1e91b61b,0xbfb4b4baa0e73775,0x1b71b0e733abf33f,0x21b69969b772ba73,0x3fb251153005b1b2,0x699671b1bfb1b772,0xf1d75115771b001b,0xfb2e71da7af1dfbb,0x333b3b1e744b4baa,0x21b1b2699671b1b7,0x277b7b751153002b,0xbf1dfcbffb2b32fb,0xe71bfb1b71b777b7,0xb0aa9696aa77bfb1,0x775115773b3b1b01,0x1df2e35b1af30e73,0x79ba731b01b070df,0xb4b3b3b4b69969b7,0xc1e91e751151b001,0xdb1e81c701dfd4f1,0xe9ef1dfdb8bdbf8b,0x1c1e89e91e786e73,0x7708fe61e8db1c8b,0xc6b46f6b0e7830df,0x561df8b6b5b886bb,0xf2e7ff1df1d1df8b,0xdf77830df2e7830d,0xf88032df5b0e7830,0x32df8b8bbc5b132d,0xb323b272b88b85b2,0x1b01b0703b0e72b2,0x3b77969670cbc73b,0x1b03b01b1b0e3b5b,0x1b1b4b024b325115,0x51b001b776996007,0xa7002dfebf7b7511,0x2b2b5b4b7b0e74b7,0x38f7b66f5b7b7b5b,0xdfdcf0e5b00102df,0xb5b1b3b1b7b1b032,0xb1b7b7b885b7b3b3,0xb5b1e7b1b7b1b7b7,0xe87b2c7b87b5b7,0xb1b00fb0332df7b0,0xfb2bfb7b00801b01,0x202dffbffb7b7b,0xe83b3b132df8fb88,0xbfb7bfb7bfb7bfb1,0x71b1b775432df77,0x32df451232dfdb5b,0x901df85f0e77c773,0x2df0cf531df5b5b,0xe77c7602df4d1df5,0x9b77632df532dfa0,0xb3c732df96f3c1ea,0x2dfaa0b440b1b001,0xc1ea77c77932df83,0x1b001b3c7ca32df3,0xf0b7c4b32df47c0b,0x5b7c86f777c7c32d,0x702df5d1df0e7c5b,0xe32df4c7d32df0e7,0x1e7042dff32dfaa7,0x8aca01df95fac1ea,0xfcb8ba61df8bcb1e,0xea1e783e7a77802d,0x8b8bac1e8142df8b,0x77dea7a71ea1e8cb,0xf3a0dfbc0e7532df,0x31df5b885bbcb01d,0xf6d1df8bb61df8b6,0xdf77242df2e7902d,0xf5b0e7342df77830,0xbbc5b542df88442d,0xdf88b85b642df8b8,0x1dfbc7c96fbc7632,0x73c73c2e7a02dfc6,0xbbc773ea7742dfbc,0x1b1bbc5bbc842df5,0xf3c0b440b1b00bc0,0x771ea73c7c3c942d,0x40b1b007b01b1b7b,0xdfd61dfd32df70b4,0x73c7242dfa0e7b02,0xba42df5b7baa7b0e,0xc7d1df4e32df75b7,0x42dfa0e7b42df447,0xa4740e7477742df3,0x4d42dfc42dfa440e,0x5bf42df443ce42df,0xb0b8b0b7701b01b4,0x1b8b0b8b0b1ea748,0x4740e70b8b771b00,0xe0b8b0b052dfaa77,0x3c2afd8f3ca85ea0,0xdf0bab1cfab0b1e0,0xea83ea0a07eac02,0xb1e0152df01ea0a0,0xbaa1e81e00b3cab0,0x252df2e80e0a1ba1,0xac3afa6fac5ea1e8,0xd02dfcbab2cfabcb,0xf5bcbacabac04fea,0x5b3ce8f5b7c352d,0xb75b8e02df4cf5b0,0xa0e8a07b5b5b1b71,0xb05b008001e8a5b,0x5b0b0b5b2e00b44,0xbf32df832df5b05b,0xdf452df7bfc88fc5,0xfb6fca0df7b7b552,0xf341dfcafb7f7b4a,0x2df8d1df9c1df48,0x42dffc8142df85bf,0xc7b1b7b5b1b5b7b4,0xba42df7b5b842dfb,0x87b052df5bc42df5,0x2dfac752df652df8,0xc8fc88ac887b8885,0xdf7b952df7b0e08f,0xbc52dfb52df7ba52,0xdf3e0e52dfd52df7,0xe0062df2e0800f52,0x8fb042df932dffb1,0xdf0b7b77fc6f7b1e,0x2df0bac1df5cf441,0xfbbcfb542df2e801,0x5e80bfbd42dffb7b,0xb3c5b0b7b162df7b,0xb00a88a71b1b73c5,0xdf0b440b062df05,0xe5b8112df6cf3c0b,0xf0e0b0e05b808801,0xf0b7c362df0b262d,0xcac0b541df0b462d,0xb70b7562df0bbc7b,0xb44ac0b8a8a440,0x7bb52df0b7b0e0b0,0x7c9d1df40b443c0b,0x8b0e48b8b662df44,0x2df844aabab8b747,0xb40b0e43c162dfc5,0xf0e404040762df45,0xa484748b77c4862d,0xad1df0e45b0040b4,0x447b7bac3c448b8b,0xf77c0b962df0b43c,0xb0b44a88a70ba62d,0xb0bb62df0b0b0e00,0x4642dfcb0b641df0,0x52dfcb0b0be42df4,0x43c40e0be52df0bd,0xdf05b0b7cc62df0b,0x41b71b75b80b841,0x3cdc0b808a8a0b5b,0xb40b4042e0405b0b,0xb40b4a48471b1b70,0xb4048b80b40e040,0x73300772e0405b80,0xb3b3b4b699671b1b,0x1e700511501b1b04,0xb1e03c7c73f3c1ea,0x1b7e793f0b405f40,0xa44aa2e01ea1e70e,0xb440b1e0062df0,0x72b2b323b22b3b1e,0x9696a3b001b71b0e,0x1b03b3b0b0e03b00,0xf4b232511501b1b0,0x212dfc71df4b5b0d,0xba969600771b71b7,0xb00511501b1b0e04,0x80062df7b02b00b4,0x7cf7b6b0df03b7b0,0xe87b0e81b1b312df,0x1ea1b2c1b0b7b000,0xa80ea9c9c8aa4c9b,0x2c1baa8aeb44a800,0xa80ea4caaca1ba,0xea9c9c0ea8eb44a8,0xc9baa441b41ba880,0xad62dfa44eb48aa4,0xbfb1ba1e4a800a7b,0x7b062df07bfbfb71,0xdf05b7bf8f7b4c9b,0xf7ba0e8a512dfe71,0x4eb07b0e01e8e62d,0xfb1b0b7b7b0e0eb4,0xa88a4c5b3c5b1b7,0x5bfbfbeb44eb07b0,0x2dff71df3cab0df0,0x41b0b0b0e07b8861,0xb441b41bf62dfeb,0xfeb4c072dfeb9beb,0xb448a8aeb4eb172d,0xb0e40b7b4eb0b00e,0xa4ceb9beb1b441be,0xb44eb0b00eb44a88,0x41b0e4eb0b0beb40,0x4eb4c9beb440471b,0x4eb7bdceb8a8aeb,0xfbfbaa747711042e,0x9671b41b0e7eb1e1,0xeb005b4b3b3b4b69,0x47744751eb1b1b11,0x71b0e7eb1323b271,0x113b5b119696471b,0x324711b1b13b005b,0xe74b1b747eb14b2,0xb11969640e74b71b,0x15b4b11b1b15b004,0x7447eb1eb2fb2471,0x1141e71b41b71b0e,0xb0e13b4b3b4b9696,0xe11b1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w1,w2,w210,w3,w11,w31],[w211,w0,w1,w2,w3,w11,w31],[w0,w1,w171,w3,w213,w11,w31],[w37,w0,w1,w171,w2,w3,w11,w31],[w242,w0,w1,w2,w3,w11,w31],[w0,w212,w2,w3,w11,w31],[w0,w1,w2,w3,w127,w31],[w128,w0,w1,w2,w3,w31],[w0,w316,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w214,w11,w31],[w215,w172,w0,w1,w3,w11,w31],[w215,w0,w1,w3,w11,w88,w31],[w0,w216,w1,w2,w3,w11,w31],[w172,w0,w1,w2,w3,w11,w31,w134],[w0,w1,w99,w2,w18,w3,w31],[w178,w0,w1,w2,w3,w11,w31],[w0,w100,w2,w3,w11,w31],[w0,w1,w2,w45,w3,w11,w31],[w317,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w88,w31,w134],[w0,w217,w1,w2,w3,w11,w31],[w0,w56,w2,w3,w11,w31],[w0,w1,w2,w3,w218,w11,w31],[w0,w1,w2,w218,w11,w31],[w0,w1,w2,w101,w3,w11,w31],[w0,w1,w2,w101,w11,w31],[w102,w0,w1,w2,w18,w3,w31],[w0,w318,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w319,w11,w31],[w0,w1,w124,w2,w3,w11,w31],[w89,w0,w1,w2,w3,w11,w31,w134],[w0,w1,w2,w320,w3,w11,w31],[w0,w1,w2,w3,w249,w11,w31],[w199,w0,w1,w2,w3,w11,w31],[w200,w0,w1,w2,w3,w11,w31],[w0,w1,w280,w2,w18,w3,w11,w31],[w321,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w233,w3,w11,w31],[w322,w0,w1,w2,w3,w11,w31],[w0,w323,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w324,w11,w31],[w0,w1,w2,w325,w3,w11,w31],[w0,w1,w2,w3,w326,w11,w31],[w305,w0,w1,w2,w18,w3,w11,w31],[w305,w90,w0,w1,w2,w3,w11,w31],[w0,w327,w1,w2,w3,w11,w31],[w0,w201,w2,w3,w11,w31],[w0,w1,w2,w3,w328,w11,w31],[w0,w1,w329,w2,w3,w11,w31],[w0,w1,w2,w18,w3,w75,w11,w31],[w0,w1,w2,w3,w75,w11,w31],[w76,w0,w1,w2,w18,w3,w11,w31],[w0,w1,w18,w3,w48,w11,w31],[w0,w1,w3,w48,w11,w31],[w49,w0,w1,w18,w3,w11,w31],[w49,w0,w1,w3,w11,w31],[w90,w0,w1,w2,w18,w3,w31],[w90,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w18,w3,w11,w31,w147],[w244,w0,w1,w2,w18,w3,w11,w31],[w0,w1,w2,w18,w3,w224,w31],[w0,w1,w2,w18,w120,w11,w31],[w0,w1,w2,w18,w3,w11,w31,w134],[w37,w0,w1,w2,w18,w3,w11,w31],[w37,w0,w1,w2,w18,w11,w31],[w330,w0,w1,w2,w3,w11,w31],[w0,w225,w2,w3,w11,w31],[w0,w227,w1,w2,w3,w11,w31],[w0,w104,w2,w3,w11,w31],[w0,w1,w2,w18,w3,w11,w31],[w79,w90,w0,w1,w2,w3,w31],[w79,w0,w1,w2,w3,w11,w31,w134],[w0,w331,w1,w2,w3,w11,w31],[w90,w0,w1,w2,w120,w11,w31],[w90,w37,w0,w1,w2,w11,w31],[w0,w1,w2,w3,w52,w11,w31],[w1,w2,w3,w52,w11,w31],[w245,w1,w2,w3,w11,w31],[w202,w0,w2,w3,w11,w31],[w203,w0,w1,w2,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 2341 [0x81df334b4b0e6366,0x33e69ba1b71b7330,0x33251153006b9229,0x69009600671b1b72,0x2df181df5b851156,0x5b84b4b1e681ea81,0xf96968a992b2b92b,0x9372df990e68272d,0x82662699671b1b79,0x1e33b3b995115800,0x1c1e91e71e8912df,0x1df8b2b1e81c3b3b,0xe71e9a12df0c2b28,0x1c3b83b89e91e786,0x1e91e2c1e83b1c3b,0x1df2b1e81c3b3b1c,0xb12df0c2b481dfa4,0x2c3e82c3b3b2c1e9,0xc3b83b82e985e91e,0xc06fe01e83b1c3b1,0xb1c3b3b1c1e91e2,0xdf0b2b581dfb41df,0x2e2c3b3b2c1e9c12,0x3b1e63b1c3b1c5e9,0x9921e671b1b7333b,0x232aca51153002b2,0x71b7d12df9cf82b3,0x600e6800e681ea1b,0x115663b3b9090668,0x866961c6272df965,0x86966a1c68a2b2b9,0x9981eae12dfacf96,0xb0e932c2c996694b,0xb733981df33884b4,0x8622661e96371b1,0x2b372df1e8511580,0xf12dfbcf1c8c0df8,0x3b3b893b9890085b,0xcb1c008891c898,0x3b4b631e9671b1b7,0x30e9351151e04b3b,0x22df1e300111df,0xaf9c0df1c1e91e70,0xbd81df8b0b1e01c5,0xb02e72e9122df0b8,0x91e01e91e71b0e01,0x1e00b1c8b1c1e01e,0x81df4bcd4b2329dd,0xf02c1b71b7222dff,0xe94b60e9600152d,0xb4b0051154e0994b,0x699671b1b723b320,0x2b2b1c3b51153e0,0x1548bab3b1c00990,0x68660e011472df,0x671b1b733191df33,0x1e04b3b3b4b6681e,0x6f6b1e61e7005115,0x91df8b0b1e03c6bd,0xe6766322df0b8b2,0xe61e71b0e01b01e7,0x1e0572df02e62e01,0xb3b2b1e00b8b8b0b,0xb3ba2b2b323b22b3,0xb005e6001b71b7a3,0xc3b0b1e0672df03,0xe61ea51153e03b3b,0xab0b1e02b3b3b2b1,0xe6422df0b2b391df,0x1e61ea3e0a3b3ba1,0xb1e0672df01e61e0,0xb232861e03b0c3b0,0x91df4b6bec0df4b4,0xaa4b1b71b7522df4,0xe684b3e64b66004b,0xbab4b1e051153e00,0x2df4b681e61ea0b4,0x1dfab0b1e04b6b77,0x4b1e6622df0b6b59,0xe68661ea3e04baa,0xb4bab4b1e01e61e0,0x572df5b0e02b2e00,0xc00672df3b01c080,0x22df691df1c29f8f,0x81c8891c9891d87,0xb1b733881e90b1c0,0x64b3b3b4b600671,0xb2b323b288511560,0x9060699881b71b72,0x32511560063b8998,0x1b7822df791df4b2,0x688252df82c1b7,0x4b1e951156006996,0xe6366aaab0d1198,0xb71b70e53536b0c3,0xb4b6636161619ba1,0x50e1393006b4b3b3,0x3ba52b323b23b2b9,0x6166d62dfa1b71b7,0x5b553b872df0e61,0xb1b724b3291193b0,0x190c004b66166171,0xb5f41df0c4b1c691,0x332550c4b667baa4,0xb3b4b100171b1b72,0x51df86b9119664b3,0x6fc550c86681ea50,0x94b872df4b6972df,0xb4b699671b1b7116,0x41e151380084b3b3,0x194831e18831c994,0xb71b7dd1df14b232,0x8004b110e9696481,0x1b723b321184b1e1,0xe18003b11699671b,0x1661e13b899482b2,0x3b4b1e671b1b731e,0xa5131e13006b4b3b,0xb73b42b1323b2614,0x13bcb113e64a1b71,0x14b2321e13b005b1,0x3e64a44b1b71b7db,0x13c4b1e15b004b11,0xa41b71b7db132321,0xb4b3b4b66060644a,0x9fc4bcb4b1db6e13,0xe93993c3b3b1db16,0x371b1b70e5350c30,0x84b3b3b4b611916,0x1e79988650e13680,0xdf551e830c31c1e9,0x1e786e71e90e5151,0x2b323b25e51e89e9,0x9161699881b71b75,0xb23261163b008559,0x6881b71b75ab9ab4,0x9961168004b99611,0xb5b9a1df5b0e4b55,0xb72dfa72df452df7,0x31e4b7b305b090f2,0xb73733aa1df1e35b,0x969b352df1b31b71,0xb03083f5b3202096,0x2df03b090f351153,0xdf2b4b4b2d72dfc7,0xb6be72df552dfba1,0x49f4be72dfa72df4,0xba22dfca1df85b4b,0x52df87b884b7b2c4,0xdf4b84b680e4b886,0xe4b84b4b8db4bf72,0x2d0df4b1e2c88cb0,0x1dfdb1e81e94b6af,0xdfdbbc1dfda1df45,0xc83e94b2c2c4bb22,0xe91e2c2e8752df82,0x4b082df4b84b84b1,0x1c4b894b2e87e9db,0xdf4b6bb72df4b1c,0x2dfea1df3c5b4b6d,0x2df5b7b4ba7b4bc2,0xab4b5b0e4b7b7b85,0xdf0e4b84b182df4b,0xdf4b1ea04fe6282,0xab6b5b886b4b6b3d,0x22dffd1df6bfa1df,0xae62df2ea4baa4bd,0xf4bab4b5b4b84b1e,0x3b2b3b85b85b382d,0x4b3b001b001c3b7b,0x4b004b3b4b4b2b2b,0x99671b1b723b323b,0xe2b3b511503b006,0xdf3b0b0e03b83b00,0x4b514babf72df952,0xdfdba52df0b010b0,0xb2b2b02b4b4b5182,0xe084b4b00482df07,0x82df03b582df04b0,0xbdc4b4b782df4b6,0x2df0b7b4b4b0b2bf,0xc1c4b84b4b7b7bb5,0x4b114b0b4b00e101,0xfc52df0b4b4b004b,0xf882df0b0bab082d,0xf4b3b382dfdbd52d,0xa82df0b880b982d,0xdf0b3bf0b2b4b4b0,0xcb0b0be52df0b332,0x113b3b0bcb282df,0x3b3b2699671b1b70,0x33003b3b51151e02,0xb3b3b2b1ea1e71e0,0xb2b6b1df8b0b1e02,0xb0e01b05e7e22df0,0x1ea1e0a3b3ba1e71,0xb8b3b0b1e0482df0,0x330e034b4b883e03,0x66371b1b7338b1df,0x53e034b224b69989,0x7f4b1ea1e71e0511,0x1df8b0b1e04b7af0,0xb05e7f22df0b8b9b,0x4baa4b1e71b0e01,0xb4b8b4b1e01ea1e,0x2b4b90f4b2321e0,0xf07b1b71b7a3fccf,0x964b694b9600062d,0xe0511503b0e084b8,0x582df3b00b4b3b0,0x83bfb3b2b3b3b0e,0x2df882df8b42b2b0,0x1b1b70e32b1e3b16,0x54b002b200269967,0x14b4b0b0c3c3c511,0xb0bc82df0bb82df1,0x3b3b00882e0b4bf0,0xb3b113b0b3b00e10,0xb3b3b003b3b83b2,0x42f3ebebbc0e0b2b,0x3dc554b0c34b31c3,0x71b71e580f53530b,0x39696369b262df1b,0xbb82df682df21219,0xbc550e1353005b52,0xbc4b7beb4beb1ceb,0xbeb362dfbceb3eb,0x1c1c4b1e5072dfeb,0x1c33e82dfd82df4b,0x1e51c0b1cacf82df,0xb782df4b0c4b34b,0x92df55c82df0c4b,0xe580f5530b3dc0e5,0x1ceb6b0e5255de24,0x62dfbc4b7beb4beb,0xb1e5172dfeb0beb4,0x51c0b1c6b4b1c1c4,0xee75e52b4b0b4b1e,0xc34b1ea1e7192df,0xb51df553fbfb5b4b,0xb1e51ea4baa4b0e5,0xb23325e50c4bfb4,0x1699671b1b0b1b77,0xb0b55bf5110e5100,0x554b4b1c1c0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w0,w1,w2,w120,w3,w11,w134],[w246,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w135,w11,w31],[w0,w247,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w332,w11,w31],[w230,w37,w0,w1,w2,w3,w11],[w0,w149,w1,w2,w3,w11,w31],[w0,w1,w2,w122,w3,w11,w31],[w0,w1,w2,w3,w11,w248,w31],[w0,w1,w2,w3,w11,w333,w31],[w204,w0,w1,w2,w3,w11,w31],[w334,w0,w1,w2,w3,w11,w31],[w0,w181,w2,w3,w11,w31],[w0,w1,w2,w182,w3,w11,w31],[w0,w1,w2,w182,w11,w31],[w234,w0,w1,w2,w3,w11,w31],[w234,w0,w1,w2,w11,w31],[w0,w335,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w336,w11,w31],[w0,w1,w2,w337,w3,w11,w31],[w0,w338,w1,w2,w3,w11,w31],[w0,w205,w2,w3,w11,w31],[w0,w1,w2,w3,w339,w11,w31],[w0,w1,w2,w206,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 603) (nx := stop_x_6) (decHints stop_P 767 [0x3c553155092df52b,0xb70e15292df15114,0xb0032552699671b1,0xe13b3b32b1e15132,0x2b3232134662df31,0xb41b71b70e1df12b,0xab5b969644762df5,0x14b4b9e13b3b5050,0x9671b1b41b77331e,0x131e13005b522569,0xc13232314862df5,0x505969645b1b71b7,0x13292df58e14b4b0,0x3b3b5543c1152b51,0x2699671b1b70e535,0xf550e1353002b211,0x2b52b982df9b962d,0x71b756bf0b2b3232,0x60b0bb62df0b5b1b,0x110e501100b5b969,0xe535b0c3553b3b5,0xb71b79bc62df0e53,0x1013b4b3b4b96961,0x23b2b050e13058c0,0xb71b7dcdc52b323b,0x1011e53b5b96961,0x671b1b724b320110,0xc4b0110100155699,0x1550c4b7b3c57bf0,0xb3b4b699671b1b71,0x881e15131e04b3,0x3c1ea1e710e031e1,0xf2e11e08c711df8c,0x11b0e01b05e71e1d,0xe11e01e11e01ea1e,0xb811df8c4b4b2325,0x44b1b71b72e1df14,0x14b884b9696004b4,0x1e41e11e01e11e01,0xe04b392df8c4b1e8,0x444b1e43e1df2e11,0xe04b884b1e13e04b,0x723b325e11e01e11,0xe11e011699671b1b,0xb3b42b12b3b3b2b1,0x1e11e083b3b80043,0x3b43b43b2b3b2b3b,0x1e81e41e11e083b8,0xe01e44e1df2e11e0,0x130b447e11e01e13,0x9671b1b41b77331e,0xe150054b3b3b4b69,0xb1323b23140b5131,0x11969640b1b71b70,0x2321e15005113b0b,0x74b71b4b1b70b14b,0x1500511969640b1b,0xc38800110b4b1e,0x966371b1b70e5350,0x1104b3b3b4b6998,0x1ea1e71e0550e135,0xe58bf551e030c33c,0xa1e71b0e01b05e70,0xe01e51e01e51e01e,0x71b752b323b233b1,0x551e0969683b001b,0x4b34b23251150110,0x9696001b71b759bf,0x50051150110e04b8,0x5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 424 = stop_d_7.length := by decide +kernel
def stop_d_8 : List (List Nat) := [[w340,w0,w1,w2,w3,w11,w31],[w268,w0,w1,w2,w3,w11,w31],[w156,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w272,w3,w11,w31],[w4,w0,w1,w2,w3,w11,w31],[w281,w0,w1,w2,w3,w11,w31],[w14,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w6,w11,w31],[w69,w0,w1,w2,w3,w11,w31],[w8,w0,w1,w2,w3,w11,w31],[w293,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w294,w31],[w15,w0,w1,w2,w3,w11,w31],[w12,w0,w1,w2,w3,w11,w31],[w116,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w31,w19],[w0,w1,w2,w3,w11,w19],[w108,w0,w1,w2,w3,w11,w31],[w36,w0,w1,w2,w3,w11,w31],[w36,w0,w1,w2,w3,w11],[w0,w9,w1,w2,w3,w11,w31],[w7,w0,w1,w2,w3,w11,w31],[w0,w170,w1,w2,w3,w11,w31],[w13,w0,w1,w2,w3,w11,w31],[w0,w25,w1,w2,w3,w11,w31],[w0,w25,w2,w3,w11,w31],[w97,w0,w1,w2,w3,w11,w31],[w16,w0,w2,w3,w11,w31],[w0,w341,w1,w2,w3,w11,w31],[w285,w0,w1,w2,w3,w11,w31],[w0,w1,w171,w2,w3,w11,w31],[w0,w1,w2,w3,w213,w11,w31],[w215,w0,w1,w2,w3,w11,w31],[w172,w0,w1,w2,w3,w11,w31],[w0,w1,w99,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w88,w31],[w102,w0,w1,w2,w3,w11,w31],[w89,w0,w1,w2,w3,w11,w31],[w0,w1,w280,w2,w3,w11,w31],[w0,w1,w2,w3,w11,w31,w286],[w305,w0,w1,w2,w3,w11,w31],[w271,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w18,w3,w11,w31],[w0,w1,w2,w3,w11,w224,w31],[w79,w0,w1,w2,w3,w11,w31],[w90,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w120,w3,w11,w31],[w0,w1,w2,w3,w11,w31,w134],[w230,w0,w1,w2,w3,w11,w31],[w37,w0,w1,w2,w3,w11,w31],[w0,w1,w2,w3,w195,w11,w31],[w0,w1,w2,w3,w11,w31,w287],[w288,w0,w1,w2,w3,w11,w31],[w302,w0,w1,w2,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 424) (nx := stop_x_7) (decHints stop_P 4546 [0x7679797671b71e1b,0x70700e78d0e77d0e,0x2f5771710f11e7ad,0x72e1b00fe273e1b3,0x46ea1b75e1b72e1b,0x2b44bc2bfbfb5ba4,0x7671b71e1bfb445b,0xf0e741f0e767979,0x710e720f70700e7b,0x32a2a22e1b71b571,0x51f32dd4232fb232,0xe1b71b1b75e1b71b,0x35bfbfb5ba446ea5,0x1b0e6966fb443344,0x2f0e6b3f3e6761b6,0xf11e630f60600e64,0xe6261e2ed5661640,0x1ea50f6ea1e6be22,0x3f5e652f6661f2e6,0xbab2b71f2b8862fc,0x626a22c28ab8c0f2,0xf32828232322e699,0x1b979699691f3281,0x8a88a2ca2ca1b0e9,0x9696960e92ca2ca8,0x82f0e972f9969696,0x191950e9090980e9,0xe61e831c8c31e899,0x1f7991b91b1b1e90,0xe9fd0e9d3f3e9a,0xf599194d11e98909,0x6be262699661e292,0xa88a88a2ca2ca699,0x9969969a2f62ca2c,0x1c1e89969b1f6986,0xb0e69661e82b1c2b,0xf0e600f3e6761b61,0x10e6b2f60600e6e3,0x232622e6a2a25616,0xe6c1f329d3232823,0x60f9e61ead1f6ea1,0x88c8338c8c3d0f88,0x7221b21b1b2271e2,0xc2f2262929262f3f,0xf122525d20200e2,0x2d2f7e2e1f522127,0x7b7b4b7b1c1c6bbe,0xf0f7b3c7be0fbc4b,0x4b1c1c4b7bbc7bbc,0x1c6b1c6b1c6b1c6b,0x2b4b2b4b2b4b2b4b,0x323232323cdc3cdc,0xfc2f301f322d2f22,0x4fe2f04f32323201,0x4f9b11ff1f324f21,0xf79b9b3b3b15f9b3,0x1b9b73b1b3b68f58,0xf2f9b54f44f1bf5f,0x3b25f38c8c303f9b,0xb74f35f678f64f3b,0xf80f84f988f63b93,0x8c8c313f21f94f02,0x3b33f3b23f6d0e23,0x6f98f3b0c3b312f,0xa4f43f03b55f45f,0xb1313b5353f3b16f,0x21b271e238c8c353,0x6f2262929262721b,0x12252a8f20200e22,0x5fbe2ecf5221265f,0xc6b1e236fb4f4e27,0xc4f4c3b3bbd6b9c4,0xc0c46f4cd4f4c63f,0xb66f3b3b6b0c56f4,0x6b95f0c86f6b85f6,0xc3b96f3b3a0df0c,0xfcf5a0df0c3b0c3b,0x1b7b74b26f01f30c,0x94b91c64b77b1b4b,0x4b02bb8f4b0e261c,0x14b1354b8a0df2b0,0x1f3223232323253,0x32c8f32323275f22,0xb7b4b7b1c1cbcd8f,0xdf7b3c7ba6fbc4b7,0xb1c1c4b38c7b3ca0,0xb38c1c31c3c1cac4,0xb4bb6f2b4b2be8f4,0x2720e038c8c334b2,0x262929262721b21b,0xf220b0df0e2c6f0e,0x122b0df122521b0d,0xe0209e23b0df522,0xd2b2b5b6b886b5e2,0xb5b0df5b0073f5b1,0x882b86b1d5b1d5,0x6b0df5b86b86b8,0xb2bdc2bdc2b7b0df,0x328282fb23205b05,0xf3201b0df3e02032,0xbcfb1e8f8f328b0d,0xb0ab0df074e03cfb,0x3fb8cfb1b01b0e01,0xe01e892e062e01e8,0xc3cb0df2e0bb0df2,0x21e0101055e038c8,0x9f7001b01b1b1e0,0xeb0df1e060e090e0,0xdf0c0df1e0fb0df,0x500102c0df14e01c,0x3e2022e09e23c0df,0xfb3e04cfb2bfb1e8,0x1e81e01e80bfb4c,0xe00b3c2b0b1e019f,0x86375b1b31b5b734,0xdf986c0df95c0df,0x8f39c0df68c0df7c,0xbc0dfdc53f3cddcb,0x23232531313530e2,0x32020e0223232328,0x1d885bd6f32cc0df,0xec0df5b1d5b1d5b,0xdc38c8c3fc0df5b0,0x5b88c838008829f8,0x108c0338c8c35b00,0x9565751b51b5750e,0xf0e51d0df0e56595,0x3d0df50500e52d0d,0x550e121de239f0e5,0xdf42b449f4db46b,0x8d0df40b47d0df6d,0xb6bdb2b2b6b5115,0xb0b0be6f5115db0b,0x2324242511551152,0x132323b4f2e2f323,0xe415107f1f6f1e12,0x17142e1411e490f6,0x5fab59fab1b0e11b,0x9f169fabfd0dfaba,0xe0df1612e0df2e17,0x3f89f4e0df192e13,0x2e19e0df1a9f99f8,0xdf2e1be0df1ae0df,0x1ee0df2e1b9f1ce0,0xd2420e102e1fe0df,0x214f04f29d281f2d,0xdf28b0df2c8f36f,0xf0df07f39ff6fcc,0xf417f42f0df4c9f4,0x114a0f427f4b5fd9,0xd5fc5f47f37fe9f4,0x7f001df0aff9fe4f,0x401df301df67f115,0x1df701df1af501df,0x11a01df901df1180,0x1b11b0e1511b01df,0x2af0e160e190e171,0x4af0e100e13af0e1,0x14e224f7e277f0e1,0x11e4011df6e4122e,0xf6b111df2b2b6b1e,0xb6af1e1311df6b5a,0xb1b55758e12b7af2,0x9565611df7551b51,0xf0e5711df0e56595,0xe58af50500e5811d,0x2323232323232420,0x3d12107f1f6f1553,0x7f97f40c487f4db4,0xaf1cc155b7f40b4a,0xbcbdb0c0cc7f559,0xaaf1021df155db0b,0xdf1550c0b0bbaf55,0x521df11e531f1321,0x7f07ff6f55621df1,0xf821df5721dfcc57,0xb21df5a21df5921d,0x1df5d21df5c21df5,0x251f2cc2f21df5e2,0x2d8f2f1f2c1f291f,0xdfcc031dfd6f2f8f,0xfcca3fcc93fcc131,0x631dfcc531df431d,0xe7fd7f831dfcafcc,0xf08ff7feafdafe5f,0xe6341df28ff4f18,0x6b1e672e1b66262c,0x46b5b886bbc6b11f,0x61b031df3d40f0df,0xe62c0e62c0e61e1b,0xb561610e62c60600,0x1b72e1b70e1b61e1,0xbc5b885b9e61b75e,0x41df0e98445b3d44,0xf0e91e1b61b20e94,0xe9641df0e9541d,0x1e1b591910e98909,0x1e81c9c34f1c6996,0x1b131dfdb4c9f4db,0x9696965e1b77e1b6,0x8db441c1e8969696,0x71b7727faf0e7844,0x4bbd15f4b1ea1e1b,0xf0df449f5bfbfb5b,0x7671b71b93f87f42,0x70700e70e1b67979,0x71b571710e7841df,0x4b5e1b70e1b75e1b,0xbfb4ba443ea4b0ea,0x45b941df4b44b5b4,0xb20e7a41df0e7fb4,0xe1b679797671b71,0x10e7b41df70700e7,0x3b7b1ea72e1b5717,0xf42b5bfbfb2b7b3b,0xe1b72e1ba3f0c417,0xa3ba3ba1b75e1b73,0xb7b3bfb3b7ba444e,0x1df0e7fb440c3b43,0xea72e1b71b7727c4,0xb005bbcc4f44fbc1,0xdf97f4d9f46d0df5,0x1df977671b01b431,0xf0e7e41df67797d4,0xe1b051df0e7f41d,0x70e1b71b571710e7,0xb03e1b70e1b70e1b,0x2ea1b1b70e1b72e1,0x151df5ba440ea0a0,0x5b1bf44bc5b0bf00,0xa7551df451df7040,0xfa6f63f54fe0fa88,0xf7d0dfec0df0073,0x31dfa7f011dfb5f9,0x51df73bfa72bfa75,0x74bf70e1b951df78,0x805bf0a8a8ab51df,0xf008bf7bf8a8a6bf,0xdfdbfcbfbbfabf9b,0xfbf1e038f0ebf561,0x90e00cf1b01b20e0,0xf0e0a61df0e060e0,0x501010e00e1bb61d,0xcd4ff2f3c1ea1e1b,0x1df0b427f40b1e03,0xe01ea6e1b06e1b63,0xb1e0c61df0a44aa2,0xb0cfbe1b1e00b440,0x3ff0fd1f8850f1e1,0x5b0dfca0df46f0,0xf4a0f48d0dffc0df,0x881cf8d61dfcafb7,0xdf003cf8442cf800,0x405cf48f444cf171,0x1ea1e1b772740e70,0x4153fbfb5b30c3bc,0x679797671b11b551,0x470700e740e740e7,0xea1b1b15e1b79e1b,0x1150cfbfb5b51155,0xb20e16cf0e151155,0xf0e160e190e11b11,0xe1771df0e1671d,0xe1b71e1b871df0e1,0xb5b8c56f8cbc1ea1,0x1b71b9af2e18cfbf,0xe1b12e1b71b1b75e,0x15bfbfb5b1e15ea2,0x626971df0e61ea5e,0xb4b6b25f4b6a2f3e,0x7f6be9fab6bdc886,0x1b6761b0e6831dfc,0x61df2ea4baa4b1e6,0xf60600e692e61ead,0x5f66561610e6a71d,0xbab4b3c4b84b9e60,0xc2ca8ab8dcc71df4,0x291c3b3b1c6996a2,0x7f59f2b1e87cf2e9,0x3baa6996d7f0c2b3,0x1b9e71df9792ca3b,0xca88a88a1b91b0e9,0x962e96605f662ca2,0x83b880e696969869,0xdf8993b1c3b1c83b,0xe9081df09909f71,0x1df0e61e89919195,0x761b61b0e620e618,0x281df60600e692e6,0x1c1e61ea561610e6,0xb2b29f882b1c3b3b,0xba1e6e7f0c2b47fa,0xf3e61ea1cf3ea3b3,0x3b1c4e6481df668c,0xab80c3b1c3b1c3b8,0xe920e9581df0e98,0xe90e60e9791b91b,0x2ca591910e989090,0x64f4b60e961f6a2c,0xc5fa5fdb1e84b66f,0x4b6996e5fdb111df,0x2ca88a88a4baa2ca,0x96968cf6699662ca,0xdf4b884b884b9696,0xe61ea1e8db4b681,0x8ac6b02f6b3e6268,0xafcb6bd5fab6b800,0xea1e61b6761b0e6d,0x680e60e01ea8a003,0xe6561610e696680e,0x8009cf83e60e0601,0x2ca0808cbacabac8,0x94f1c60e952f6a2c,0xbacf2e022e01c85f,0xaf0b5afe4ffd0df0,0xa02ca2ca2c60e96e,0xb0981df073e05bf0,0x62ca2ca1b01b0e01,0x93e0609481df699,0xf2e0a81df2e09696,0x5e00b1cbcf1cb81d,0xe0d81df2e010105,0xdf7001b01b1b1e02,0xdff81df1e0600e81,0x291df191df1e0091,0x681e61ea501013e0,0xab0b1e03c6b21f6b,0xe6a66f7f0b6bf9f,0xe68661ea3e01ea,0x1e0391df01e6062e,0xdf0e91e00b3cab0b,0x91b91b0e920e9491,0xf0e9591df0e90e07,0xa591910e90e6691d,0x6f13f1c6996a2c2c,0xf0af69fdb80081c8,0x2ca699608fdb311d,0xca88a006bf8aa2ca,0x6060e06696962ca2,0x1c791df1c8008969,0x1df0e6a44a0808db,0xc36b6b1f3e62689,0xe655179f153886b3,0xa4a4a1e61b6761b0,0xe60e151152cf4a4a,0xe6a91df0e6991df0,0x5e6966b91df60600,0xc88c91df660e161,0xc69961e451155115,0xdf2e11e81c95f8c1,0x996d91df2e121021,0x11b172e11e482e46,0xe161969696961b0e,0xe1e91df2e11e8193,0xe102e182e1f91df2,0x11b0e120e10a1df3,0x11a1df0e1611711b,0xdf0e100e12a1df0e,0x8c6b1e61e40e13a1,0xaaf2e18c886b8c6b,0x5e61e11e4a2e41e6,0xa1df884a1df162e1,0x20e96a1df0e95e15,0x1df7991b91b1b1e9,0xe98a1df0e90e17a,0xe6890900e99a1df,0xc31c60e9c3f6a44a,0x65512e0df151e830,0x11584a48a4a4a699,0x160e166969696965,0xb7b5b511551151e8,0xdf24b60f8862f5b7,0x4b2ca1dfba1dfaa1,0xb3a0df23f6d4bb8f,0x19f006b0df5be8f4,0x6af401df89fe6f5b,0xb74b7b885b18fbaf,0x7b7b4b1b4b77b1b7,0x8bf7bf151df5b4b,0xb7b5b3cf7bc61df0,0x1dfda1df9864b7b5,0xb0b1dffa1df61cea,0x9cf884b1c884b94,0x1df8c91df8391df0,0x1df1b1df5b0e084a,0xdf14b13b1df54b2b,0xf5b0e05b1df054b1,0x7b1df6b1df4b1b1d,0xb05b9b1df8b1df4b,0x1e8fb2b920dffb05,0xf2e022e02b3b3b2b,0xb2b501df83f0bcc,0xe03c3b3bfb1e8f4f,0x1b0e01b0bb1df074,0xb80bfb920dffb1b0,0x1e892e062e083b3,0xb02b1df3e05b1df,0xe0101055e03b0c3b,0xb1b1e020e0cb1df2,0x90e0db1df7001b01,0x13e0eb1df0060e0,0x4b1e8fb7b7bfb501,0xe07b0df04b96f33f,0x8f0b7af1af99f0b1,0xbf04bfb7b4b1e82,0xb7bfb7bfb2e09bf0,0x2e01e81e0804b884,0xb4b0c1df4b0fb1df,0x3b1c1df2b23b1e00,0xb3b1b5b73b22b53f,0x63c93b9863b75b1,0x3beb1df1b1df5b0e,0x2b1d2b50c13b10c5,0x12f3b2bd0f882b5b,0xf2b5b002bb6f2b3b,0x341df0c2b701dfa9,0x5b1d3b3b5b1d885b,0x1d0c171df5b00abf,0xe83b83b3c0c5b,0xb1df5b85a1df80c8,0xc1df0c0fb1df0e01,0xb00c3c1df3b0c3b2,0xe531c371f344bc05,0xf5255c1df54c1df0,0x3dc4b0c34b556c1d,0x4bc5519e0df1530b,0xdf5751b51b57541c,0xfbc4b7b44b1b57c1,0x56551154cf40b4bb,0xcac4b1c1c4b95659,0xe50e151151c0b1,0x1df4b0e58c1df505,0xdf12c1df0c4b0b6b,0xb1e45110e50e19c1,0xb2b3b3b2b8c2b8c2,0x1321df2e18c2b8c2,0x3b3b2e4ac1df2e12,0x11b172e11e4cbf44,0xb681df3b3bab1b0e,0x162e1791dfabbcfa,0xb0c1df3b7b1df92e,0xdf3e153e19c1df13,0x1cc1df3e102e1bc1,0xe1711b11b0e120e,0xf0e100e151160e19,0x1c1cab1e40e1dc1d,0x3c8cdc4b0c0c4b8c,0xb444b1e431f2e18c,0xc1c4b1e11e4dbf44,0x4b1e11c3c1cac4b1,0xe1ec1df2e10c4b0c,0x57520e5fc1df0e52,0x165959565751b51b,0xe50d1df50500e50e,0x3b2b32b32b3442b0,0xae0df1530b32b33b,0x3b941df4db43d551,0xf40b4561df1bf43b,0xb3b3bc71df511548,0x1df5115db0b0bcbd,0x1df3b0b3b9b1df8b,0x1151ec1df0e1553c,0xc3dc388c0f3445b5,0x5b55251d1df0e530,0x4845b551b9f15300,0x1b5751b57540c45b,0xc51155cf400ebf5b,0x89565956580c8d,0x1df52d1df1e51158,0xe151150c005b553d,0xe81e4000e1010e00,0x11e08c5a0df8c3c1,0xd1df2e121521df2e,0xd1df172e13e05e44,0x1e81b11b0e11b15,0x2e11e092e162e11e,0xdf2e17d1df16d1df,0x103e1019d1df18d1,0x1b0e120e1ad1df4e,0xe160e190e1711b1,0x511cd1df0e1bd1df,0x8cdc8c88ab1e40e1,0xdf2e18c005b8cfcf,0x1e1440038f6e4621,0x5b1e180088ab8ab,0xdd1df0e0106e15b0,0x1b01b1b1e020e0,0xe060e090e0ed1df7,0xe10e1df0e0fd1df0,0x33c1e8fb44fb5000,0x551ee0df151e030c,0x1153e04fb4fb4848,0x151e051151e01e85,0x100e10051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 54 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w3,w11,w31]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 54) (nx := stop_x_8) (decHints stop_P 64 [0x32f10fad8d1b1b7d,0x3f51fdd20fb0f41f,0xf50fed40f30f42fb,0x1b71f62fc3f52f61,0xf1b91f1b81f1bc0f,0xdd3f1ba1f1b82f72,0xb1fa2f92f1b4d1bf,0x1fc1f9db2fe3f00f,0xf5dc2ff3fd0f60fd,0x1ff0fe0fd2fe1f70,0x24f14fe2f04f0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 0xff75f0f5ee20a0a0
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [13, 0]⟩, ⟨.and, [15, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 32) (p1 := 33) (p2 := 37) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128715__k12

theorem PEqualNP.Outside.V_meta_128715__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407883990999539872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18407883990999539872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128715__k12.upper, PEqualNP.Outside.V_meta_128715__k12.lower⟩

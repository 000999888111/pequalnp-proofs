import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128068__k13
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
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xffff0000ffff0000
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xaaaaaaaa00000000
def w6 : Nat := 0xffffffff00000000
def w7 : Nat := 0x2222222222222222
def w8 : Nat := 0xf000f000f000f000
def w9 : Nat := 0xcccc0000cccc0000
def w10 : Nat := 0xeeeeeeeecccccccc
def w11 : Nat := 0xdddd0000dddd0000
def w12 : Nat := 0x55550000ffff0000
def w13 : Nat := 0x5555000055550000
def w14 : Nat := 0xaaaa0000aaaa0000
def w15 : Nat := 0xeeeeeeeeeeeeeeee
def w16 : Nat := 0x44444444cccccccc
def w17 : Nat := 0x3333000033330000
def w18 : Nat := 0xffff2222ffff2222
def w19 : Nat := 0xaaaa0000aaaa
def w20 : Nat := 0xffaaffaaffaaffaa
def w21 : Nat := 0x4444444444444444
def w22 : Nat := 0x3322332233223322
def w23 : Nat := 0x8888888888888888
def w24 : Nat := 0xf000f000f000f00
def w25 : Nat := 0xdddd0000ffff0000
def w26 : Nat := 0xcccc0000cccc
def w27 : Nat := 0x2200ff002200ff00
def w28 : Nat := 0xfcccf000fcccf000
def w29 : Nat := 0xaa00aa00aa00aa
def w30 : Nat := 0xaaaa000000000000
def w31 : Nat := 0xcc00cc00cc00cc00
def w32 : Nat := 0xffffaaaaffffaaaa
def w33 : Nat := 0x8888888800000000
def w34 : Nat := 0x2222aaaa2222aaaa
def w35 : Nat := 0xcccceeeecccceeee
def w36 : Nat := 0x3300330033003300
def w37 : Nat := 0xaa00ff00aa00ff00
def w38 : Nat := 0x2020f0f02020f0f0
def w39 : Nat := 0xffaa0000ffaa
def w40 : Nat := 0xaa00aa00aa00aa00
def w41 : Nat := 0x3300ff003300ff00
def w42 : Nat := 0x2222222200000000
def w43 : Nat := 0xaaaa2222aaaa2222
def w44 : Nat := 0x5500550055005500
def w45 : Nat := 0xfcf0fcf0fcf0fcf0
def w46 : Nat := 0xff000000ff00
def w47 : Nat := 0x5500ff005500ff00
def w48 : Nat := 0x4444cccc4444cccc
def w49 : Nat := 0x3333222233332222
def w50 : Nat := 0x77772222ffff2222
def w51 : Nat := 0xffffccccffffcccc
def w52 : Nat := 0x8888cccc0000cccc
def w53 : Nat := 0xbbbb000033330000
def w54 : Nat := 0xcccc4444cccc4444
def w55 : Nat := 0x8888aaaa8888aaaa
def w56 : Nat := 0xeeee0000cccc0000
def w57 : Nat := 0x3030f0f03030f0f0
def w58 : Nat := 0xaa00ff000000ff00
def w59 : Nat := 0xeeeecccceeeecccc
def w60 : Nat := 0xffccff00ffccff00
def w61 : Nat := 0xa0a0f0f0a0a0f0f0
def w62 : Nat := 0xffddff00ffddff00
def w63 : Nat := 0x3322ffaa3322ffaa
def w64 : Nat := 0xa0a0f0f00000f0f0
def w65 : Nat := 0x55550000ffff2222
def w66 : Nat := 0x7777000077770000
def w67 : Nat := 0x8888cccc8888cccc
def w68 : Nat := 0xeeee0000eeee
def w69 : Nat := 0xf555f000fffff000
def w70 : Nat := 0xff55ff00ff55ff00
def w71 : Nat := 0x2222eeee2222eeee
def w72 : Nat := 0xffff00aaffff00aa
def w73 : Nat := 0x77770000ffff0000
def w74 : Nat := 0xbbbb0000bbbb0000
def w75 : Nat := 0xbbbbaaaa33330000
def w76 : Nat := 0x4444cccccccccccc
def w77 : Nat := 0xccdd0000ccdd0000
def w78 : Nat := 0xffff3322ffff3322
def w79 : Nat := 0xeee0eee0ccc0ccc
def w80 : Nat := 0xdd00dd00dd00dd00
def w81 : Nat := 0xeeeeaaaaeeeeaaaa
def w82 : Nat := 0xeeee0000eeee0000
def w83 : Nat := 0x3333cccc3333cccc
def w84 : Nat := 0x6666666666666666
def w85 : Nat := 0xffffaaaaffff0000
def w86 : Nat := 0x2200ff000000ff00
def w87 : Nat := 0xccff0000ccff0000
def w88 : Nat := 0xddddccccddddcccc
def w89 : Nat := 0xaaaaaaaa
def w90 : Nat := 0xf5f0fff0f5f0fff0
def w91 : Nat := 0xffffff00ffffff00
def w92 : Nat := 0xaaaaeeee0000cccc
def w93 : Nat := 0xe0e0e0e0c0c0c0c0
def w94 : Nat := 0x5555aaaaffffaaaa
def w95 : Nat := 0x66666666eeeeeeee
def w96 : Nat := 0xff000000ff000000
def w97 : Nat := 0x2222000022220000
def w98 : Nat := 0xcceecceecceeccee
def w99 : Nat := 0xbbbbaaaabbbbaaaa
def w100 : Nat := 0xaaaaeeeeaaaaeeee
def w101 : Nat := 0xf5f5f0f0f5f5f0f0
def w102 : Nat := 0x3333aaaa3333aaaa
def w103 : Nat := 0xaaaa222200000000
def w104 : Nat := 0xeeeeaaaacccc0000
def w105 : Nat := 0x4444eeeecccceeee
def w106 : Nat := 0x22aa22aa22aa22aa
def w107 : Nat := 0xeecceecceecceecc
def w108 : Nat := 0xaaaaffaaaaaaffaa
def w109 : Nat := 0xffff3300ffff3300
def w110 : Nat := 0xfdfdf0f0fdfdf0f0
def w111 : Nat := 0xfdddf000fdddf000
def w112 : Nat := 0xaaaaffff00000000
def w113 : Nat := 0x44440000cccc0000
def w114 : Nat := 0xff55ff00ffffff00
def w115 : Nat := 0xf5f5f0f0fffff0f0
def w116 : Nat := 0xddddccccffffcccc
def w117 : Nat := 0xe0e0e0e0c0c0c0c
def w118 : Nat := 0xffccffccffccffcc
def w119 : Nat := 0x8888000088880000
def w120 : Nat := 0xfcfcf0f0fcfcf0f0
def w121 : Nat := 0x4444000044440000
def w122 : Nat := 0xe0e0e0e0e0e0e0e0
def w123 : Nat := 0xeee0eee0eee0eee
def w124 : Nat := 0xf100f100f100f100
def w125 : Nat := 0xdd00ff00dd00ff00
def w126 : Nat := 0xffff333300000000
def w127 : Nat := 0x222200002222
def w128 : Nat := 0xfdddf000fffff000
def w129 : Nat := 0xfdf0fdf0fdf0fdf0
def w130 : Nat := 0xe0e0e0e0e0e0e0e
def w131 : Nat := 0x7777222277772222
def w132 : Nat := 0x3333330033333300
def w133 : Nat := 0xbbaabbaa33223322
def w134 : Nat := 0xddccddccddccddcc
def w135 : Nat := 0xbbbbbbbb00000000
def w136 : Nat := 0xcc88ffaacc88ffaa
def w137 : Nat := 0xccccffeeccccffee
def w138 : Nat := 0x2020f0f00000f0f0
def w139 : Nat := 0xf100f100f300f300
def w140 : Nat := 0x88aa88aa88aa88aa
def w141 : Nat := 0xff22ff22ff22ff22
def w142 : Nat := 0x1111000011110000
def w143 : Nat := 0xeeaaeeaaeeaaeeaa
def w144 : Nat := 0x5555aaaa5555aaaa
def w145 : Nat := 0xeeeeeeee00000000
def w146 : Nat := 0xffff222200000000
def w147 : Nat := 0xfaaafaaaf000f000
def w148 : Nat := 0x2222ffaa0000ffaa
def w149 : Nat := 0xaaaaaaaa22222222
def w150 : Nat := 0x3030303030303030
def w151 : Nat := 0x44cc44cc44cc44cc
def w152 : Nat := 0x7700770077007700
def w153 : Nat := 0xff000000ff0000
def w154 : Nat := 0xcc00cc00cc00cc
def w155 : Nat := 0xccffccccccffcccc
def w156 : Nat := 0xaa000000aa000000
def w157 : Nat := 0xcc00ff00cc00ff00
def w158 : Nat := 0x33ff000033ff0000
def w159 : Nat := 0xfcf0fff0fcf0fff0
def w160 : Nat := 0xbbaa3300bbaa3300
def w161 : Nat := 0xaaaa00aaaaaa00aa
def w162 : Nat := 0xbb003300bb003300
def w163 : Nat := 0xfdf0fff0fdf0fff0
def w164 : Nat := 0xccccffccccccffcc
def w165 : Nat := 0xbbaabbaabbaabbaa
def w166 : Nat := 0x7777444477774444
def w167 : Nat := 0xffcc0000ffcc
def w168 : Nat := 0xcccc4444cccccccc
def w169 : Nat := 0xcccceeeecccccccc
def w170 : Nat := 0xeeee0000cccc
def w171 : Nat := 0xaaa0aaa0aaa0aaa
def w172 : Nat := 0xf888f888f000f000
def w173 : Nat := 0x2222eeee0000cccc
def w174 : Nat := 0xaaaaffaa0000ffaa
def w175 : Nat := 0xdd88dd88ffaaffaa
def w176 : Nat := 0xdddd2222dddd2222
def w177 : Nat := 0x3220faa03220faa
def w178 : Nat := 0x2000f0000000f000
def w179 : Nat := 0xfcddf000fcddf000
def w180 : Nat := 0x77773322ffff3322
def w181 : Nat := 0xa0a0a0a0a0a0a0a0
def w182 : Nat := 0xc0c0c0c0c0c0c0c0
def w183 : Nat := 0x2200220022002200
def w184 : Nat := 0x8800880088008800
def w185 : Nat := 0xd0d0d0d0d0d0d0d0
def w186 : Nat := 0xbb00bb00bb00bb00
def w187 : Nat := 0xcc00cccccc00cccc
def w188 : Nat := 0xeeaacc00eeaacc00
def w189 : Nat := 0xee00cc00ee00cc00
def w190 : Nat := 0xaaaa8888aaaa8888
def w191 : Nat := 0xcccc8888cccc8888
def w192 : Nat := 0xaaff0000aaff0000
def w193 : Nat := 0xffff8888ffff8888
def w194 : Nat := 0xf555f000f555f000
def w195 : Nat := 0x5555cccc5555cccc
def w196 : Nat := 0x4444eeee4444eeee
def w197 : Nat := 0x7755ff007755ff00
def w198 : Nat := 0xffffaaaa00000000
def w199 : Nat := 0xffaaffaa00000000
def w200 : Nat := 0x3333ff003333ff00
def w201 : Nat := 0x55554444ffffcccc
def w202 : Nat := 0xeeeecccccccccccc
def w203 : Nat := 0x3333002233330022
def w204 : Nat := 0x5555ccccffffcccc
def w205 : Nat := 0xa0a0e0e00000c0c0
def w206 : Nat := 0xbbbbaaaa33332222
def w207 : Nat := 0x8888ff880000ff00
def w208 : Nat := 0xf444f000fcccf000
def w209 : Nat := 0xbbbb222233332222

def s0_T : Nat := 6655295901103053916
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := s0_t.mts.map (Nat.pow 2)
def s0_QM : List Nat := s0_t.xts.map (Nat.pow 2)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 6183536641660966352
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[4,6,7,8,10,12,14],[0,1,2,3,5,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := s1_t.mts.map (Nat.pow 2)
def s1_QM : List Nat := s1_t.xts.map (Nat.pow 2)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 16348879061405328098
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := s2_t.mts.map (Nat.pow 2)
def s2_QM : List Nat := s2_t.xts.map (Nat.pow 2)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := s3_t.mts.map (Nat.pow 2)
def s3_QM : List Nat := s3_t.xts.map (Nat.pow 2)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 (Nat.pow 2 2 - 1) 2 2 (Nat.pow 2 2) (mkRep 2 2) (Nat.pow 2 4 - 1) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 8825501086245354106
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s4_s_0
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,4,5,6],[0,2,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := s4_t.mts.map (Nat.pow 2)
def s4_QM : List Nat := s4_t.xts.map (Nat.pow 2)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0x1e0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 1880844493789993498
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s5_s_0
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := s5_t.mts.map (Nat.pow 2)
def s5_QM : List Nat := s5_t.xts.map (Nat.pow 2)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [0x1e0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1414714819782775714
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,0,1)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,5,7,8,9,12],[0,2,3,4,6,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := s6_t.mts.map (Nat.pow 2)
def s6_QM : List Nat := s6_t.xts.map (Nat.pow 2)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,4,2,5,0,3,6]]
def s6_d_3 : List (List Nat) := [[w29,w181,w0,w1],[w181,w4,0xecececececececec,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w29,w4,w0,w2,w1],[w181,w4,w0,w1],[w40,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [0x120e53001]) s6_cfg (s6_l_3) s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 14 [0x5e421261e0301e4,0x1e]) s6_cfg (s6_l_4) s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 1531129496051100202
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s7_s_0
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,9,11,13,15,16,17,18,19,20,21,24,26,28],[0,2,4,6,7,8,10,12,14,22,23,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := s7_t.mts.map (Nat.pow 2)
def s7_QM : List Nat := s7_t.xts.map (Nat.pow 2)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_6 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [0x1dfe0]) s7_cfg (LevelN_nil true s7_T 5) rfl rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 1 = s7_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 5642533481369980494
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := s8_t.mts.map (Nat.pow 2)
def s8_QM : List Nat := s8_t.xts.map (Nat.pow 2)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 6124425994594833662
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s9_s_0
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,10,12,14],[0,8,9,11,13,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := s9_t.mts.map (Nat.pow 2)
def s9_QM : List Nat := s9_t.xts.map (Nat.pow 2)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 (Nat.pow 2 6 - 1) 10 6 (Nat.pow 2 6) (mkRep 6 10) (Nat.pow 2 60 - 1) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0x0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 15924408319616146686
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,10,11,12,14,15],[0,8,9,13])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := s10_t.mts.map (Nat.pow 2)
def s10_QM : List Nat := s10_t.xts.map (Nat.pow 2)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 (Nat.pow 2 4 - 1) 12 4 (Nat.pow 2 4) (mkRep 4 12) (Nat.pow 2 48 - 1) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 15058578079733174522
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,12,14,15],[0,2,8,9,10,11,13])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := s11_t.mts.map (Nat.pow 2)
def s11_QM : List Nat := s11_t.xts.map (Nat.pow 2)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 15407049418151613904
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,6,7,8,10,12,14,15],[0,1,2,3,5,9,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := s12_t.mts.map (Nat.pow 2)
def s12_QM : List Nat := s12_t.xts.map (Nat.pow 2)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 15407095778028617722
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(217020518514230019,3,[0,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,20,22,23,24,26,28,30,31],[0,2,16,17,18,19,21,25,27,29])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := s13_t.mts.map (Nat.pow 2)
def s13_QM : List Nat := s13_t.xts.map (Nat.pow 2)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 5 5 (Nat.pow 2 10 - 1) 22 10 (Nat.pow 2 10) (mkRep 10 22) (Nat.pow 2 220 - 1) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[5,1,0,2,3,6,4]]
def s13_d_3 : List (List Nat) := [[w14,w0,w2,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w14,w4,w0,w2,w1],[w4,w0,w2,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 2 [0x0]) s13_cfg (s13_l_3) s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 11 [0x2210e2106543]) s13_cfg (s13_l_4) s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 12442509728149187756
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := s14_t.mts.map (Nat.pow 2)
def s14_QM : List Nat := s14_t.xts.map (Nat.pow 2)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_2 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 1 = s14_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 3 := lowSearch s14_B s14_l_2 (by decide +kernel)

def s15_T : Nat := 7812738666512280684
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s15_s_0
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6],[0,1,4,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := s15_t.mts.map (Nat.pow 2)
def s15_QM : List Nat := s15_t.xts.map (Nat.pow 2)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 (Nat.pow 2 4 - 1) 4 4 (Nat.pow 2 4) (mkRep 4 4) (Nat.pow 2 16 - 1) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x2e0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 10416984888683040912
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s16_s_0
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,7],[0,1,2,3,5,6])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := s16_t.mts.map (Nat.pow 2)
def s16_QM : List Nat := s16_t.xts.map (Nat.pow 2)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 (Nat.pow 2 6 - 1) 2 6 (Nat.pow 2 6) (mkRep 6 2) (Nat.pow 2 12 - 1) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0x1e0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 10390525837139152946
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (11574427654092267680,3,[1,3],true) := mkSlice (w := 5) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (17294086455919964160,3,[0,1],true) := mkSlice (w := 12) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(11574427654092267680,3,[1,3],true),(17294086455919964160,3,[0,1],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,4,5,12,15],[0,2,3,6,7,8,9,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := s17_t.mts.map (Nat.pow 2)
def s17_QM : List Nat := s17_t.xts.map (Nat.pow 2)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,3,2,1,4,5,7,9,6,10,8,12,11,14,13,15],[17,18,16,19]]
def s17_d_2 : List (List Nat) := [[w7,w40,0xb030b030b030b030]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 1 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w7,w151,w40,w2],[w7,w40,w0,w185],[w7,w40,w107,w2],[w106,w40,w0,w2],[w184,w4,w107,w2],[w140,w40,w0,w2],[w40,w4,0xb030b030b030b030,w0],[w40,w4,w0,0xd0f0d0f0d0f0d0f0],[w4,w31,w107,w2],[w4,w0,0xd050d050d050d050,w1],[w4,w0,0xd0f0d0f0d0f0d0f0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 1) (nx := s17_x_2) (decHints s17_P 4 [0x4004]) s17_cfg (s17_l_2) s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 11 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w183,w40,w4,w0,w2],[w183,w4,w0,w2,w1],[w7,w40,w0,w2],[w7,w40,w0,w2,w1],[w7,w4,w0,w185,w1],[w106,w4,w0,w2,w1],[w36,w40,w4,w0,w2],[w151,w40,w4,w0,w2],[w152,w4,w0,w2,w1],[w184,w40,w4,w0,w2],[w140,w4,w0,w2,w1],[w40,w4,w31,w0,w2],[w40,w4,w0,w107,w2],[w4,w0,w185,w1],[w4,w0,w80,w2,w1],[w4,w0,w107,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 11) (nx := s17_x_3) (decHints s17_P 46 [0x4853e0222b01b07,0x3070603b05010e30,0x208a600b070a6493,0xb00]) s17_cfg (s17_l_3) s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 16 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w29,w4,w0,w2],[w7,w4,w0,w2,w1],[w150,w4,w0,w2,w1],[w36,w4,w0,w2,w1],[w23,w4,w0,w2,w1],[w40,w4,w0,w2],[w40,w4,w0,w2,w1],[w4,w182,w0,w2,w1],[w4,w31,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 16) (nx := s17_x_4) (decHints s17_P 108 [0xa4e011be07e2022,0x7e0863e016b2255b,0xb0054e313e01e311,0x4e012e3129113e32,0xb0e21e011000b221,0x1228e085e01b47b3,0x4b0222e064e0158b,0x7013315e31de0922,0x11e214e34b0]) s17_cfg (s17_l_4) s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 9 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 9) (nx := s17_x_5) (decHints s17_P 21 [0x1b0420792e050a,0x1e36220b8]) s17_cfg (s17_l_5) s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 1 = s17_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 7957419012188434030
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s18_s_0
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := s18_t.mts.map (Nat.pow 2)
def s18_QM : List Nat := s18_t.xts.map (Nat.pow 2)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 (Nat.pow 2 3 - 1) 5 3 (Nat.pow 2 3) (mkRep 3 5) (Nat.pow 2 15 - 1) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x1e0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 1167013060648505394
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,4,5,12],[0,2,3,6,7,8,9,10,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := s19_t.mts.map (Nat.pow 2)
def s19_QM : List Nat := s19_t.xts.map (Nat.pow 2)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 (Nat.pow 2 12 - 1) 4 12 (Nat.pow 2 12) (mkRep 12 4) (Nat.pow 2 48 - 1) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 11029483783996872976
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (1080880403494997760,3,[0,1],true) := mkSlice (w := 8) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3],true),(1080880403494997760,3,[0,1],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,8,11,12,15],[0,1,2,3,5,6,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := s20_t.mts.map (Nat.pow 2)
def s20_QM : List Nat := s20_t.xts.map (Nat.pow 2)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 (Nat.pow 2 11 - 1) 5 11 (Nat.pow 2 11) (mkRep 11 5) (Nat.pow 2 55 - 1) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,0,2,4,3,5]]
def s20_d_3 : List (List Nat) := [[w23,w15,w2,w1],[w4,w186,w0,w2],[w4,w0,w80,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 3 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w7,w4,w0,w2,w1],[w21,w4,w0,w2,w1],[w23,w4,w0,w2,w1],[w4,w0,w15,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 3) (nx := s20_x_3) (decHints s20_P 14 [0x10221041103110]) s20_cfg (s20_l_3) s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 12 [0x8e10e04e12e04253]) s20_cfg (s20_l_4) s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 11029371779839701810
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s21_s_0
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,4,5,8,9,12,13,20,24,27,28,31],[0,2,3,6,7,10,11,14,15,16,17,18,19,21,22,23,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := s21_t.mts.map (Nat.pow 2)
def s21_QM : List Nat := s21_t.xts.map (Nat.pow 2)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 (Nat.pow 2 20 - 1) 12 20 (Nat.pow 2 20) (mkRep 20 12) (Nat.pow 2 240 - 1) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x1efe0]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 1 = s21_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 5063812098665367110
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s22_s_0
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := s22_t.mts.map (Nat.pow 2)
def s22_QM : List Nat := s22_t.xts.map (Nat.pow 2)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 (Nat.pow 2 5 - 1) 3 5 (Nat.pow 2 5) (mkRep 5 3) (Nat.pow 2 15 - 1) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [0x1e0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 3743111355644916722
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,4,5,6,7,8,9,12,13],[0,2,3,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := s23_t.mts.map (Nat.pow 2)
def s23_QM : List Nat := s23_t.xts.map (Nat.pow 2)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 13398413334990076400
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s24_B s22_B s22_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact s24_s_0
  · exact s24_s_1
  · exact s24_s_2
  · exact s24_s_3
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,6,7,8,11,12,13,15],[0,1,2,3,9,10,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := s24_t.mts.map (Nat.pow 2)
def s24_QM : List Nat := s24_t.xts.map (Nat.pow 2)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 4 4 (Nat.pow 2 7 - 1) 9 7 (Nat.pow 2 7) (mkRep 7 9) (Nat.pow 2 63 - 1) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[2,1,0,3,4]]
def s24_d_4 : List (List Nat) := [[w21,w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0x0]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 12 [0x7e21e13e21e14330]) s24_cfg (s24_l_4) s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 13398266009021854706
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,6,[1,2,3,4],true) := mkSlice (w := 1) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s25_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s25_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (12249977906276641280,4,[1,2,4],true) := mkSlice (w := 9) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (1080880403494997760,4,[0,1,4],true) := mkSlice (w := 8) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (18374686483949813760,4,[0,1,2],true) := mkSlice (w := 24) s25_B s22_B s22_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(12297829382473034410,6,[1,2,3,4],true),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,7,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(9838263505978427528,3,[2,3,4],false),(12249977906276641280,4,[1,2,4],true),(93823560602965,3,[1,2,3],false),(6148820867675914240,3,[1,2,3],false),(217020518514230019,3,[0,3,4],false),(14757170082422194176,3,[0,2,3],false),(1080880403494997760,4,[0,1,4],true),(18374686483949813760,4,[0,1,2],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
  · exact s25_s_4
  · exact s25_s_5
  · exact s25_s_6
  · exact s25_s_7
  · exact s25_s_8
  · exact s25_s_9
  · exact s25_s_10
  · exact s25_s_11
  · exact s25_s_12
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(12,[]),(5,[]),(8,[]),(7,[]),(9,[]),(0,[]),(1,[]),(10,[]),(11,[(0,0,2)]),(4,[]),(2,[]),(1,[(0,0,2)]),(3,[(0,0,3)]),(6,[(1,0,1)]),(3,[(0,1,2)]),(3,[(2,0,1),(2,2,4)]),(3,[(2,2,1)]),(3,[(2,3,1)]),(3,[(0,2,3)]),(1,[(0,0,3)]),(3,[(0,0,3),(2,0,1)]),(1,[(2,0,3)]),(3,[(0,1,3)]),(3,[(0,0,2)]),(3,[(2,0,1)]),(3,[(0,0,1)]),(3,[(0,0,3),(2,2,4)]),(1,[(0,0,2),(1,1,4)]),(3,[]),(3,[(0,0,3),(2,1,4)]),(4,[(0,1,3),(1,2,4)]),(3,[(2,1,2)]),(3,[(2,3,2),(1,1,4)]),(4,[(2,1,0)]),(3,[(2,0,3),(0,1,2)]),(3,[(0,0,3),(1,1,4)]),(3,[(0,1,2),(0,0,3)]),(3,[(2,3,2)]),(3,[(2,0,2)]),(3,[(2,0,3)]),(3,[(0,1,3),(0,0,3)]),(3,[(1,1,2)]),(3,[(0,2,3),(0,0,3)]),(3,[(0,0,2),(0,3,4)]),(3,[(2,0,1),(1,2,4)]),(3,[(2,3,1),(2,2,4)]),(3,[(0,0,3),(2,4,1)]),(3,[(0,0,3),(2,2,1)]),(3,[(0,0,3),(2,0,1),(1,2,5)]),(4,[(2,3,0),(1,2,4)]),(1,[(2,2,3),(1,1,4)]),(3,[(2,0,3),(2,2,1)]),(3,[(0,1,2),(2,0,1)]),(3,[(0,1,2),(0,0,3),(2,0,1)]),(3,[(0,1,3),(2,2,4)]),(3,[(0,1,2),(2,3,4)]),(12,[(1,1,2)]),(3,[(0,1,2),(2,0,4)]),(3,[(0,0,2),(2,0,3)]),(3,[(2,0,2),(1,1,4)]),(3,[(0,0,1),(2,2,4)]),(3,[(0,0,3),(2,1,4),(2,0,1)]),(3,[(2,3,2),(2,0,4)]),(3,[(0,2,3),(2,4,1)]),(3,[(0,0,3),(2,3,1)]),(3,[(0,1,3),(2,0,4)]),(3,[(2,2,1),(0,0,1)]),(3,[(0,0,2),(2,4,1)]),(3,[(0,0,1),(2,3,4)]),(3,[(0,0,3),(0,1,2),(2,0,5)]),(3,[(2,0,1),(2,2,4),(0,0,3)]),(3,[(0,2,3),(2,3,1)]),(3,[(2,2,1),(2,0,1)]),(3,[(0,0,1),(2,0,1)]),(3,[(0,0,2),(2,0,1)]),(3,[(0,0,3),(0,1,3),(2,0,5)]),(3,[(0,0,3),(2,2,1),(2,0,1)]),(3,[(0,0,3),(1,1,4),(2,0,1)]),(6,[(2,2,1)]),(4,[(0,1,3),(1,2,4),(2,3,0)]),(3,[(0,1,2),(1,1,3)]),(1,[(0,0,2),(2,0,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,4,5,6,7,8,9,12,13,20,21,22,23,24,27,28,29,31],[0,2,3,10,11,14,15,16,17,18,19,25,26,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := s25_t.mts.map (Nat.pow 2)
def s25_QM : List Nat := s25_t.xts.map (Nat.pow 2)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 83 83 (Nat.pow 2 14 - 1) 18 14 (Nat.pow 2 14) (mkRep 14 18) (Nat.pow 2 252 - 1) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,2,1,3,6,4,5,11,8,14,7,10,12,13,9,28],[16,83,84,109,20,92,31,88,27,15,85,91,90,97,94,114],[22,93,96,95,104,115,111,17,30,35,108,105,89,100,98,99],[102,112,86,126,34,87,21,18,107,106,101,110,50,121,51,120],[118,122,37,142,36,103,113,49,117,116,124,135,136,128,129,133],[138,143,24,123,54,119,125,155,156,53,141,48,144,137,130,127],[44,153,159,154,41,43,46,33,25,26,23,19,29,80,62,71],[70,79,52,47,146,145,74,45,58,67,158,55,56,140,157,151],[152,131,61,149,132,134,150,139,148,147,168,60,40,39,32,38],[42,81,77,78,76,82,59,68,164,165,73,75,66,161,64,65],[72,169,69,170,63,167,171,160,172,162,173,163,166,57]]
def s25_d_3 : List (List Nat) := [[w7,w14,w31,w90],[w47,w4,w59,w45],[0x7722ff227722ff22,w14,w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0x0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 3 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w29,w47,w14,w0,w90],[0x20a020a020a020a,w14,w0,w45,w1],[0xa0a000a0a0a000a,w14,w0,w90,w1],[0x20f000f020f000f0,w14,w4,w0,w125],[0x20f000f020f000f0,w4,w0,w125,w3],[w7,0x4400cc004400cc00,w14,w2,w1],[w7,w47,w14,w31,w2],[w7,w47,w31,w2,w3],[w7,w47,w59,w2,w1],[w7,w14,w162,w2,w1],[w7,w14,w160,w2,w1],[w7,w14,w31,w45,w1],[w7,w14,w0,w80,w129],[w7,w14,w0,w90,w1],[w7,w14,w0,w45,w1],[w7,w14,w0,w129,w1],[w7,w14,w189,w2,w1],[w7,w14,w188,w2,w1],[w7,w162,w2,w1,w3],[w106,w14,w0,w45,w1],[w48,0x6666eeee6666eeee,w14,w2,w1],[w48,w14,w4,w45,w1],[w48,w14,w0,w2,w141],[w48,w14,w98,w2,w1],[0x44eeccee44eeccee,w14,w0,w2,w1],[w47,0x55aaffaa55aaffaa,w14,w0,w2],[w47,w55,w0,w2,w1],[w47,w14,w4,w0,w45],[w47,w4,w31,w59,w2],[w47,w4,w0,w45,w3],[0x7722ff227722ff22,w14,w0,w2,w1],[w14,w161,w0,w90,w1],[w14,w4,w31,w0,w90],[w14,w4,w0,w125,w163],[w14,w4,w0,0xf4f0fcf0f4f0fcf0,w1],[w14,w4,w0,w159,w1],[w14,w4,w0,w163,w1],[w14,w4,w59,w45,w1],[w4,w31,w0,w90,w3],[w4,w0,w125,w163,w3],[w4,w0,w45,0xfd00fd00fd00fd00,w3],[w4,w0,0xfdf0f5f0fdf0f5f0,w1,w3],[w4,w0,w163,w1,w3],[w4,w59,w45,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 3) (nx := s25_x_3) (decHints s25_P 25 [0x96b3b4b9926b2fb9,0x3f7b27b23f3b14b9,0x7b6bfb0e02]) s25_cfg (s25_l_3) s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4 : 44 = s25_d_4.length := by decide +kernel
def s25_d_5 : List (List Nat) := [[w19,w4,w31,w0,w45,w1],[w19,w4,w0,w45,w1],[w29,w48,w14,w0,w2,w1],[w29,w47,w14,w0,w2],[w29,w14,w0,w59,w2,w1],[0x20a020a020a020a,w4,w0,w45,w1,w3],[0x300030003000300,w4,w0,w45,w1,w3],[0x30f0000030f0000,w4,w0,w45,w1,w3],[w97,w47,w4,w0,w2,w1],[w7,w36,w14,w2,w1],[w7,w48,w14,w0,w2,w1],[w7,w48,w14,w2,w1],[w7,w48,w2,w1,w3],[w7,w47,w14,w0,w2,w1],[w7,w47,w0,w2,w1,w3],[w7,w14,w31,w0,w2,w1],[w7,w14,w31,w2,w1],[w7,w14,w31,w2,w1,w3],[w7,w14,w0,w80,w2],[w7,w14,w0,w80,w2,w1],[w7,w14,w0,w2,w141],[w7,w14,w59,w2,w1],[w7,w4,w31,w45,w1,w3],[w7,w4,w0,w80,w129,w3],[w7,w4,w0,w45,w1,w3],[w7,w4,w0,w129,w1,w3],[w34,w14,w0,w2,w1],[w106,w14,w31,w0,w2,w1],[w106,w14,w0,w2,w1],[w106,w4,w0,w45,w1,w3],[w36,w48,w14,w4,w2,w1],[w36,w48,w4,w2,w1,w3],[w36,w4,w0,w45,w1,w3],[w41,w14,w4,w0,w2,w1],[w17,w47,w4,w0,w2,w1],[w17,w4,w0,w45,w1,w3],[w17,w4,w0,w159,w1,w3],[0x33cc33cc33cc33cc,w4,w0,w2,w3],[w158,w4,w0,w45,w1,w3],[0x4400cc004400cc00,w14,w4,w0,w2,w1],[w48,w14,w43,w0,w2,w1],[w48,w14,w4,w31,w2,w1],[0x44cccccc44cccccc,w14,w4,w0,w2,w1],[w47,w14,w161,w0,w2,w1],[w47,w14,w4,w31,w0,w2],[w47,w14,w4,w0,w90,w1],[w47,w4,w31,w0,w2,w3],[w47,w4,w0,w59,w2,w1],[w47,w4,w0,w90,w1,w3],[0x7700ff007700ff00,w14,w4,w0,w2,w1],[0x7700ff007700ff00,w4,w0,w2,w1,w3],[w119,w4,w0,w2,0xfafaf0f0fafaf0f0,w1],[w55,w14,w0,w2,w1],[w140,w14,w0,w2,w1],[0x88cc00cc88cc00cc,w14,w4,w0,w2,w1],[w156,w4,w0,w59,w2,w1],[w156,w4,w0,w2,0xfafaf0f0fafaf0f0,w1],[w14,w4,w162,w0,w2,w1],[w14,w4,w160,w0,w2,w1],[w14,w4,w31,w0,w45,w1],[w14,w4,w31,w59,w2,w1],[w14,w4,w157,w0,w2,w1],[w14,w4,w0,w125,w2],[w14,w4,w0,w125,w2,w1],[w14,w4,w0,w189,w2,w1],[w14,w4,w0,w188,w2,w1],[w14,w4,w0,w2,0xf8f8f0f0f8f8f0f0,w1],[w14,w4,w0,w2,0xfaf0f0f0faf0f0f0,w1],[w14,w4,w0,w90,w1],[w14,w4,w0,w90,w1,w3],[w14,w4,w0,w45,w1],[w14,w4,w0,w45,w1,w3],[w14,w0,w98,w2,w1],[w14,w0,w2,w141],[w4,w162,w0,w2,w1,w3],[w4,w160,w0,w2,w1,w3],[w4,w31,w59,w2,w1,w3],[w4,w157,w0,w159,w1,w3],[w4,w0,0xdd005500dd005500,w2,w1,w3],[w4,w0,w80,w129,w1,w3],[w4,w0,w80,w129,w3],[w4,w0,w125,w2,w1,w3],[w4,w0,w125,w2,w3],[w4,w0,w189,w2,w1,w3],[w4,w0,w188,w2,w1,w3],[w4,w0,w59,w2,w96,w1],[w4,w0,w90,w1,w3],[w4,w0,0xf8f0f8f0f8f0f8f0,w1,w3],[w4,w0,0xfcf0f0f0fcf0f0f0,w1,w3],[w4,w0,w159,w1,w3],[w4,w0,w129,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 44) (nx := s25_x_4) (decHints s25_P 400 [0xc0ed0dd0e9bbec4b,0xf91e80e3b6b1e3bf,0xe0408b765f3b7b81,0x16c10e075f75f222,0x3f44a0f4110d9b01,0xf33fabcb114433f3,0x6677fd71e30e6333,0xcc0f7c1cb221b0f,0x1c0f2c001c07221d,0xd1b1e091f91f0022,0x91f1191f3c1d0cb2,0xf1e00e41c70e291f,0x43f8c1b1b4443f43,0x112e4c0f3d11b1e0,0x1e10e00e4010ec0f,0x14d0c410e485f85f,0x92c4b94b8c93c4b9,0x95f95f1e04b3d5b,0xf002253f5d0e0440,0x5d4b1e41e1b53f53,0xf20700228b40224,0xca5f4422411cb2bd,0x110e3b4c000e4009,0xb4c3b00f1d4bc2ac,0x26d21c20f16b10f3,0xf30f610fbc20c08,0xb0e400411e20e401,0x2e4004400411e28,0x2b4b3c5d96c20ab2,0x2b50f24040f124bc,0x407de0f4140e11e4,0x202d1204d2ba1f41,0xc30f10f10f204404,0x63fac3b30ffb30f7,0xf99c40fbbbb10f,0xbb6d978d997b92c9,0xb0d1147e3b9d1ed1,0x6f0f68d08fd06fe3,0x16b1f5b5b90e4b60,0x20f30f30f0ad60f1,0xe4bbb50f554463f,0x5b5b9]) s25_cfg (s25_l_4) s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5 : 91 = s25_d_5.length := by decide +kernel
def s25_d_6 : List (List Nat) := [[w19,w36,w4,w0,w2,w1],[w19,w40,w0,w2,w1],[w19,w4,w31,w0,w2,w1],[w29,w14,w0,w2,w1],[w154,w36,w4,w0,w2,w3],[w183,w4,w0,w2,w1,w3],[w97,w14,w4,w0,w2,w1],[w97,w4,w0,w2,w1,w3],[w7,w36,w4,w2,w1,w3],[w7,w23,w0,w2,w1,w3],[w7,w40,w0,w2,w1,w3],[w7,w14,w0,w2,w1],[w7,w14,w0,w2,w1,w3],[w7,w4,w31,w0,w2,w1,w3],[w7,w4,w31,w2,w1,w3],[w7,w4,w0,w80,w2,w1,w3],[w7,w4,w0,w80,w2,w3],[w7,w4,w0,w2,w141,w3],[w34,w4,w0,w2,w1,w3],[w106,w4,w31,w0,w2,w1,w3],[w106,w4,w0,w2,w1,w3],[0x3300000033000000,w4,w0,w2,w1,w3],[w36,w23,w4,w2,w1,w3],[w36,w14,w4,w0,w2,w1],[w36,w14,w4,w0,w2,w1,w3],[w36,w4,w31,w0,w2,w1,w3],[w36,w4,w31,w0,w2,w3],[w41,w4,w0,w2,w1,w3],[w17,w14,w4,w0,w2,w1],[w17,w4,w31,w0,w2,w1,w3],[w17,w4,w157,w0,w2,w1,w3],[w17,w4,w9,w0,w2,w1],[w17,w4,w0,w2,w96,w1],[w158,w4,w31,w0,w2,w1,w3],[w158,w4,w0,w2,w1,w3],[w48,w14,w4,w0,w2,w1],[w48,w14,w4,w0,w2,w1,w3],[w48,w4,w0,w2,w1,w3],[w47,w14,w4,w0,w2,w1],[w47,w14,w4,w0,w2,w1,w3],[w47,w4,w0,w2,w1,w3],[w152,w4,w0,w2,w1,w3],[w66,w4,w0,w2,w1,w3],[w184,w4,w0,w2,w1,w3],[w119,w14,w4,w0,w2,w1],[w119,w4,w0,w2,w1,w3],[w23,w4,w31,w2,w1,w3],[w55,w4,w0,w2,w1,w3],[w140,w4,w0,w2,w1,w3],[w156,w14,w4,w0,w2,w1],[w156,w4,w0,w2,w1,w3],[0xaa00aaaaaa00aaaa,w0,w2,w1,w3],[0xaa22aa22aa22aa22,w0,w2,w1,w3],[w14,w4,w31,w0,w2,w1],[w14,w4,w31,w0,w2,w1,w3],[w14,w4,w9,w0,w2,w1],[w14,w4,w0,w59,w2,w1],[w14,w4,w0,w59,w2,w1,w3],[w14,w4,w0,w2,w96,w1],[w4,0xcc000000cc000000,w0,w2,w1,w3],[w4,w31,w0,w2,w118,w3],[w4,w31,w0,w45,w1,w3],[w4,w187,w0,w2,w1,w3],[w4,w187,w2,w1,w3],[w4,w157,w0,w2,w1,w3],[w4,0xcc44cc44cc44cc44,w0,w2,w1,w3],[w4,w0,w98,w2,w1,w3],[w4,w0,w87,w2,w1,w3],[w4,w0,w155,w2,w1,w3],[w4,w0,w80,w2,w1,w3],[w4,w0,w80,w2,w3],[w4,w0,w11,w2,w1,w3],[w4,w0,w59,w2,w1,w3],[w4,w0,w2,w1,0xff330000ff330000],[w4,w0,w2,w141,w3],[w4,w0,w45,w1,w3],[w4,w155,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 91) (nx := s25_x_5) (decHints s25_P 1376 [0x10e73f3e10e802e2,0xfe200e173f73f2e0,0x2025e01eb5f8e002,0xbec6bec001b7e05e,0xc10e0ecec111eec7,0x2e0c1f2e00b00ece,0xd5e3b4fb4ad44e3b,0xe02e7140f109e3b7,0x1b10ec5f2e100661,0x3f11401f1e43e31b,0x4a3f93f10e0110e8,0xf2e14140e10c412e,0xe5fd5f10e0110e83,0xff5f112e03511e51,0xb81e01e11e80e0f5,0x733131e1662e088a,0xe006f06f0331e01,0x210b4400330e03e3,0x1f0a0f013ebd0e04,0x3c6c19c14fd5d00d,0xd3d1ebd7c0041ebd,0xe822331ebdab1004,0x1e323e30e23bdbd0,0xebd2e82d332c38c7,0xd3d11e71b0e03351,0xe1fe1f00771b3fd,0x2d1b1b4e07221b1e,0xe1f11e1f0d1b1b4d,0xe1b5d13030010e1f,0x1e5b002e1b3ffc10,0x1b1b33fd311314e3,0x1b010ec3f2e15bed,0x31e033a0f31e04e3,0x26f0030e16f1e80e,0xb39b9b3779b9b2e3,0xb0e71b1e05880e38,0x30e00e3d3f6d00f1,0x2e30e1b1e00ed3f,0x10e36f4e133bc33e,0xe2e3f0e102e13e52,0x441f1f100e3fe3f1,0xe02f0e111f111e0,0x2f1ab1e1b0f12201,0x3f100e102f02f000,0x22884c152255031f,0x60e10e66e0ccac00,0xe04f1e833003223e,0x4f4e82e0f0e20e50,0x1501f5e5000e5220,0x12e512f0010e46f1,0xcd50f1e250e1d0f5,0x2e527cda1f112277,0xf20e5870e80e60e2,0x22e500551e256f56,0xe23e50e714f20f4e,0x1e23e51e20e14f52,0xc440b5c81f2e5c11,0x49d9d24f0060f1ed,0xc3c6c0e5cdcdc141,0xff0fdcdcfb5cdc5,0x5c559d1e5225588b,0xd034f004e60e9d1e,0x5c0edc8c73e5c0e9,0x4e069d9d0e64c0e6,0xf2b22f1160f0b08d,0xe2441edb44fdb21,0x7c1e04dbdb0c32f,0xe2db0042f7d1e0db,0x5520e321e02b54f0,0x66fdb64f661174e2,0xdb02c4e00e51edb,0xedb2d0f2231f224e,0x20e50e74f6e11e20,0xe76fce174f0e152,0xe3511e50e10e3001,0xe3112b0e686f1e61,0xcdc48b1e41e01e61,0xe494f0042b484fd,0x49b49b49b4a4f411,0x1e61141f003e60e3,0x1000e63e070e60e3,0x6000e71e01e60022,0x1e31100313133e1,0x5113301f311331e1,0x11e30e0663133e13,0x42e23311f300330e,0xe2042b4b4f4b1f11,0x4040044c4f451f0,0x30e52f66110e3004,0xe22e052f52f31e0,0x6f3b02fe052f52f5,0x2e602fe004fe20e9,0x61f60f4d4f405fe2,0xbc00f2e042f0f0f,0xe00e1b70f04d3d1e,0xe70f62f70f80f2b1,0x70f10e070f70f111,0x1f0772f73a6f370f,0x52252b82f222d303,0xf92f5111e502e522,0xf92f8858b52e9b92,0xe0f0051e92f1e292,0x132f51f1dc0e1488,0x90f1121100e19c1e,0x90f161f90f0e1ad1,0xe51e8733100e4f1e,0xa2fa2f5f4f220220,0x22e0a2fa2f5057e0,0x220ea2f552250e02,0x882b0e6b6f1e64e5,0xf00e73e00e60e255,0xd796d976000e640,0xc72b1e66b80f4b4b,0xb7990e620fbbbb7a,0xe64e22e69e066bbb,0x1fe22e600fe04e22,0x6f62e212f0e13030,0x20e51eb2fd6fb2fc,0xe69e022b2f0e211e,0xc1f26e01e2664e22,0xe05f61e205f11e2,0x26658556e24e55e2,0x1ec2f9e02550e80e,0x1bbe07e21ec2f5e2,0x1e5bf6f5be6f6100,0x1b03351e5b5220e5,0xb5b1e81e5b0002fe,0xe5b553350e5b07f5,0x300535351e85e9b0,0xf2e872f90f8e151e,0x1e800e80017f1e90,0x1fe22e600fe08f4f,0x1ec3f2e2d1f2de00,0xe9cb969dd9706fe2,0x2e697bbb962f82f2,0xeeb50fbbbb7ac99,0xe01e27f1cbbbb61d,0x4fe21ec2f00f]) s25_cfg (s25_l_5) s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6 : 77 = s25_d_6.length := by decide +kernel
def s25_d_7 : List (List Nat) := [[w19,w4,w0,w2,w1],[w29,w4,w0,w2,w1,w3],[w154,w4,w0,w2,w1,w3],[w153,w4,w0,w2,w1,w3],[w7,w4,w0,w2,w1,w3],[w36,w4,w0,w2,w1,w3],[w17,w4,w0,w2,w1,w3],[w23,w4,w0,w2,w1,w3],[w40,w4,w0,w2,w1,w3],[w14,w4,w0,w2,w1],[w14,w4,w0,w2,w1,w3],[w4,w31,w0,w2,w1,w3],[w4,w9,w0,w2,w1,w3],[w4,w0,w2,w96,w1,w3],[w4,w0,w2,w1,w118,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 77) (nx := s25_x_6) (decHints s25_P 586 [0xea7b6ea9e0ba0b0b,0xe15f6b00fb1e15f1,0xe0d4f0e084f3e01,0xe27d2ee08e22e25f,0xa2e002fe21e25f2,0xe25e35feb0001f2e,0xe602fe0d1f2e20b5,0x2e35f6e20ad1e02,0xf44f1e0a4f2e0a6e,0x5f0e093fa3f1e072,0x1e45f00fe03e22e4,0x5ed2f1eaab105fe2,0x4d3d0034f02d0cb1,0x2f321231c162f54f,0x3c8c3ea6c7eaab38,0xc1002c7c1ed2f2ea,0xcb103355ed2f1e80,0xc5ecc00164f10e01,0x1b4f81e29c1eb8bf,0xdd1e01ecc10c110d,0x8bfc3ecc06b20ed,0x25ecc10e2880ad0e,0x22132f101011c11e,0xe4fb0f1e29c15ecd,0x2251ecd1e10b4c0b,0x26d1ecd1e0bbc0b1,0xc25ecd1e0b84c882,0xe2f1eaab10b0b22a,0x21f3f0f11e08d35e,0xeaab0ea1b1f12323,0x31f2e67eae2fe2f3,0x355ee2f13370d100,0x1f0e0cb0e08d2e03,0x3e020e041f1e04e7,0xb2ae071f71f2e06c,0x1f52251e01e71f07,0xc4f42f0e0b1e05e7,0xf0094f1e2b50f1d,0x1ea2b2b2ea3c1ea2,0x2bed0011f1e2ba7d,0x3c1f24f21f30e21e,0x1f34e2b340fa1f1c,0x1ea0e081f60f1e04,0x3ea21ea2b2b2ea8c,0xdd0022f1e2b00e0b,0x29e2bbc2e0b51f0b,0x5d008d701e0b2f1f,0xb02c7c031f700a0f,0x1f22f1b001b001ee,0x12f0eeb1e0fb21b1,0x7cc8bfc3eebf3feb,0x3eebd0fe0f1e280f,0xd1e278bfc0e061f0,0x9b9b21f71e27eeb6,0x50ef2f6688705fd5,0xf2f4e0b51f0b9b22,0x4c800f81e280f75e,0xf4c2e0b88222e60b,0x1e03f05051e27ef2,0xe2f1f22e02e241f2,0x29c2e280f21e03f1,0xfe0ae2ee03f2ac6e,0x61f055f55f13b08,0xe55f2e02b7e2cc3e,0xce22]) s25_cfg (s25_l_6) s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 15 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 15) (nx := s25_x_7) (decHints s25_P 32 [0x7ba0c1e13faada1c,0x1e13fa6b0baab6ca,0x1d0b0b8ccbfb2c3c,0x7d0b0b7c5e13f]) s25_cfg (s25_l_7) s25_n_7 rfl (by decide +kernel)
def s25_x_8 := toC16 s25_d_8
theorem s25_n_8 : 1 = s25_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 5048049259447731726
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s26_B s22_B s22_L (by decide +kernel)
def s26_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(0,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,9,10,14],[0,4,5,6,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := s26_t.mts.map (Nat.pow 2)
def s26_QM : List Nat := s26_t.xts.map (Nat.pow 2)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 (Nat.pow 2 10 - 1) 6 10 (Nat.pow 2 10) (mkRep 10 6) (Nat.pow 2 60 - 1) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,4,2,5,1,3,6]]
def s26_d_3 : List (List Nat) := [[w21,w4,w31,w2],[w4,w31,w0,w45]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w21,w4,w0,w2,w1],[w23,w4,w0,w2,w1],[w4,w31,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 8 [0xe5300121]) s26_cfg (s26_l_3) s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 14 [0x601e41e01e41223,0x5e]) s26_cfg (s26_l_4) s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 1 = s26_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 17519832831858242338
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,5,8,9,12,13,14,15],[0,2,3,4,6,7,10,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := s27_t.mts.map (Nat.pow 2)
def s27_QM : List Nat := s27_t.xts.map (Nat.pow 2)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 (Nat.pow 2 8 - 1) 8 8 (Nat.pow 2 8) (mkRep 8 8) (Nat.pow 2 64 - 1) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_3 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 17366147494538441506
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s28_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,5,8,9,12,13,14,15,24,28,29,30,31],[0,2,3,4,6,7,10,11,16,17,18,19,20,21,22,23,25,26,27])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := s28_t.mts.map (Nat.pow 2)
def s28_QM : List Nat := s28_t.xts.map (Nat.pow 2)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 3 3 (Nat.pow 2 19 - 1) 13 19 (Nat.pow 2 19) (mkRep 19 13) (Nat.pow 2 247 - 1) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0,1,3,2,4]]
def s28_d_4 : List (List Nat) := [[w19,w4,w0,w2,w1],[w24,w4,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 2 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 2) (nx := s28_x_4) (decHints s28_P 8 [0x43002100]) s28_cfg (s28_l_4) s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 5072819435361158758
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s29_B s22_B s22_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  · exact s29_s_0
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,5,6,9,10,14],[0,3,4,7,8,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := s29_t.mts.map (Nat.pow 2)
def s29_QM : List Nat := s29_t.xts.map (Nat.pow 2)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 (Nat.pow 2 9 - 1) 7 9 (Nat.pow 2 9) (mkRep 9 7) (Nat.pow 2 63 - 1) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w4,w0,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [0xae0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 3689559847960048418
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s30_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,5,8,9,12,13,14,15,16,17,20,21,24,25,28,29],[0,2,3,4,6,7,10,11,18,19,22,23,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := s30_t.mts.map (Nat.pow 2)
def s30_QM : List Nat := s30_t.xts.map (Nat.pow 2)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 3 3 (Nat.pow 2 16 - 1) 16 16 (Nat.pow 2 16) (mkRep 16 16) (Nat.pow 2 256 - 1) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[3,2,0,1,5,6,4]]
def s30_d_3 : List (List Nat) := [[w0,w8,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 1 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w4,w182,w0,w1,w3],[w4,w0,w8,w1,w3],[w0,w15,w2,w1,w3],[w0,w2,w1,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 1) (nx := s30_x_3) (decHints s30_P 2 [0x0]) s30_cfg (s30_l_3) s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 4 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 4) (nx := s30_x_4) (decHints s30_P 13 [0xe233630221514]) s30_cfg (s30_l_4) s30_n_4 rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 1 = s30_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 13373985553869566208
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s31_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (18374966859414961920,6,[0,1,2,4],true) := mkSlice (w := 8) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s31_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (1080880403494997760,4,[0,1,4],true) := mkSlice (w := 8) s31_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s31_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (17361376567555522560,4,[0,1,3],true) := mkSlice (w := 20) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (71776119077928960,3,[0,1],true) := mkSlice (w := 16) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (18374686483949813760,4,[0,1,2],true) := mkSlice (w := 24) s31_B s22_B s22_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],true),(5787213827046133840,3,[1,3,4],false),(13889313184910721216,3,[0,3,4],false),(14699973487531969536,3,[0,2,4],false),(4222189076152335,4,[0,1,4],false),(1080880403494997760,4,[0,1,4],true),(67555025218437360,4,[0,1,4],false),(17361376567555522560,4,[0,1,3],true),(71776119077928960,3,[0,1],true),(18374686483949813760,4,[0,1,2],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s31_s_0
  · exact s31_s_1
  · exact s31_s_2
  · exact s31_s_3
  · exact s31_s_4
  · exact s31_s_5
  · exact s31_s_6
  · exact s31_s_7
  · exact s31_s_8
  · exact s31_s_9
  · exact s31_s_10
  · exact s31_s_11
  · exact s31_s_12
  · exact s31_s_13
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(13,[]),(7,[]),(8,[]),(12,[]),(11,[]),(1,[]),(0,[]),(5,[]),(6,[]),(10,[]),(9,[]),(4,[(0,0,1)]),(4,[]),(4,[(2,1,0)]),(2,[(2,1,0)]),(3,[(1,0,1)]),(8,[(2,2,0)]),(8,[(0,1,2)]),(3,[]),(2,[(2,3,0)]),(2,[(1,0,1)]),(2,[(2,0,1),(2,3,4)]),(3,[(2,1,0)]),(4,[(0,1,3)]),(2,[]),(2,[(0,1,3)]),(8,[(2,2,1)]),(2,[(0,0,1)]),(8,[(0,0,2)]),(10,[(0,1,2)]),(10,[(2,2,0)]),(2,[(2,0,1)]),(4,[(0,1,3),(1,2,4)]),(9,[(0,1,2)]),(4,[(2,3,0),(1,2,4)]),(2,[(2,3,1)]),(11,[(2,0,2)]),(2,[(0,0,3)]),(11,[(1,1,2)]),(10,[(0,1,2),(2,2,0)]),(4,[(0,1,3),(2,1,0)]),(2,[(2,1,0),(2,3,4)]),(9,[(0,0,2)]),(3,[(0,1,3),(2,2,4)]),(3,[(2,3,0),(2,2,4)]),(2,[(2,1,3),(1,0,4)]),(2,[(2,0,1),(1,3,4)]),(2,[(2,1,3)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(9,[(2,1,2)]),(2,[(2,1,3),(2,0,4)]),(9,[(2,0,2)]),(2,[(1,0,1),(0,0,1)]),(2,[(2,0,3),(2,1,4)]),(9,[(2,1,2),(2,0,3)]),(9,[(2,0,2),(2,1,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[8,12,13,14,15,16,19,20,23,24,27,28,29,31],[0,1,2,3,4,5,6,7,9,10,11,17,18,21,22,25,26,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := s31_t.mts.map (Nat.pow 2)
def s31_QM : List Nat := s31_t.xts.map (Nat.pow 2)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 57 57 (Nat.pow 2 18 - 1) 14 18 (Nat.pow 2 18) (mkRep 18 14) (Nat.pow 2 252 - 1) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0,1,5,2,6,4,7,3,9,10,8,13,11,122,14,12],[21,19,118,20,15,159,16,17,23,64,68,22,25,24,57,59],[58,62,67,129,27,65,66,69,63,71,32,126,322,351,18,60],[61,36,88,149,81,80,83,148,34,108,142,125,31,127,33,76],[79,95,84,109,136,147,99,115,119,121,117,166,35,37,70,38],[110,133,90,85,74,75,73,82,72,78,107,135,86,87,97,141],[94,144,143,112,116,123,241,232,39,111,167,145,168,128,154,160],[146,96,103,89,92,93,120,124,134,158,170,382,340,369,368,251],[268,28,388,285,335,171,173,182,229,207,234,130,131,114,132,113],[105,98,156,150,151,155,77,100,91,138,161,104,140,152,153,162],[29,165,164,157,191,401,253,30,343,26,187,206,177,178,208,210],[209,212,226,227,139,137,102,101,106,163,202,235,256,189,188,195],[194,211,370,190,238,176,174,172,193,196,180,186,185,198,236,217],[222,225,223,228,233,239,247,258,259,240,255,290,45,41,40,42],[248,249,356,324,192,252,399,400,371,250,181,218,338,266,175,183],[184,403,200,199,220,219,224,221,230,309,231,246,244,242,257,245],[243,260,254,267,295,315,321,201,203,350,352]]
def s31_d_2 : List (List Nat) := [[w13,w15,0xfdccf100fdccf100]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_2 : LevelN true s31_T 2 s31_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 1) rfl rfl (by decide +kernel)
def s31_x_2 := toC16 s31_d_2
theorem s31_n_2 : 1 = s31_d_2.length := rfl
def s31_d_3 : List (List Nat) := [[w46,w4,w0,w111],[w123,w13,w9,w1],[w123,w108,w0,w3],[w27,w4,w0,0xdfdd0f00dfdd0f00],[w27,w4,w0,w111],[w21,w44,w11,w8],[0x4e4e0e0e4e4e0e0e,w13,w9,w1],[w44,w84,w8,w3],[w13,w9,w15,w124],[w13,w0,w82,w124],[w13,w15,w28,w1],[w13,w15,w120,w60],[w197,w9,w15,w2],[w4,0xcece0e0ecece0e0e,w11,w1],[w4,w15,0xfdccf100fdccf100,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 1) (nx := s31_x_2) (decHints s31_P 7 [0x3cd2f773c77]) s31_cfg (s31_l_2) s31_n_2 rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
theorem s31_n_3 : 15 = s31_d_3.length := rfl
def s31_d_4 : List (List Nat) := [[w46,w123,w4,w0,w3],[w46,w4,w74,w0,w8],[w46,w4,w0,w11,w8],[0x2000f0002000f00,w27,w4,w0,w11],[0xaaa0faa0aaa0faa,w4,w108,w0,w3],[0xccc0ccc0ccc0ccc,w4,w15,w124,w3],[w130,w13,w9,w15,w1],[w130,w13,w0,w82,w1],[w123,w44,w4,w0,w3],[w123,w13,w0,w1,w3],[w123,w14,w0,w1,w3],[w123,w4,w9,w1,w3],[w123,w4,w0,w124,w3],[w24,w27,w4,w0,w11],[w24,w13,w9,w15,w1],[0x2000f0002000f000,w27,w4,w0,w11],[w38,w27,w4,w0,w11],[w38,w21,w4,w11,w1],[w38,w4,w0,w11,w62],[w38,w4,w11,w15,w1],[w27,w21,w4,w11,w2],[w27,w4,w0,w11,w8],[w27,w4,w0,w11,w2],[w27,w4,w0,w11,w110],[w27,w4,w0,w2,w18],[w27,w4,w11,w15,w2],[w7,w21,w44,w8,w3],[w7,w48,w8,w1,w3],[w7,w108,w0,w8,w3],[w34,w21,w8,w1,w3],[w71,w13,w9,w2,w1],[w71,w13,w0,w2,w1],[w71,w13,w15,w2,w1],[0x2222ff222222ff22,w4,w0,w8,w3],[w57,w102,w4,w0,w1],[w57,w13,w9,w15,w1],[w41,w102,w4,w0,w2],[w41,w13,w9,w15,w2],[w41,w4,w0,w11,w2],[w21,w44,w11,w2,w1],[w21,w4,w0,w8,w109],[w21,w4,w164,w8,w3],[w21,w4,w134,w8,w3],[w21,w4,w11,w8,w1],[w21,w4,w11,w2,w62],[w21,w4,w28,w1,w3],[w21,w11,w2,w1,w32],[0x4444554444445544,w4,w0,w8,w3],[0x4444ff444444ff44,w4,w0,w8,w3],[0x4e4e0e0e4e4e0e0e,w13,w0,w1,w3],[w44,w84,w2,w1,w3],[w44,w23,w15,w8,w3],[w44,w4,w0,w11,w8],[w13,w61,w43,w0,w1],[w13,w61,w4,w54,w1],[w13,w61,w9,w15,w1],[w13,w37,w43,w0,w2],[w13,w37,w4,w54,w2],[w13,w37,w9,w15,w2],[w13,w4,w0,w28,w1],[w13,w4,w0,w120,w60],[w13,w9,w122,w15,w1],[w13,w9,w143,w2,w1],[w13,w9,w107,w2,w1],[w13,w9,w15,w8,w1],[w13,w9,w15,w2,w1],[w13,w9,w15,w2,w70],[w13,w9,w15,w2,w60],[w13,w9,w15,w101,w1],[w13,w9,w15,w120,w1],[w13,w0,0xeeee2222eeee2222,w2,w1],[w13,w0,w15,w124,w3],[w13,w11,w15,w2,w1],[w144,w61,w4,w0,w1],[w144,w37,w4,w0,w2],[w195,w61,w4,w0,w1],[w195,w37,w4,w0,w2],[w84,w4,w122,w1,w3],[w84,w4,w8,w1,w3],[0x7755330077553300,w4,w9,w2,w1],[w197,w4,w9,w0,w2],[w197,w4,w0,w2,w3],[w131,w0,w11,w2,w1],[w23,w37,w15,w2,w3],[w23,w4,w0,w8,w109],[w67,w61,w15,w1,w3],[w67,w37,w15,w2,w3],[w67,w4,w9,w2,w70],[0x8888ff888888ff88,w4,w0,w8,w3],[0x9999cccc9999cccc,w4,w2,w1,w3],[w37,w4,w74,w0,w2],[w37,w4,w0,w11,w2],[w14,w0,w15,w124,w3],[w4,0xb1b1f0f0b1b1f0f0,w0,w1,w3],[w4,0xbb11ff00bb11ff00,w0,w2,w3],[w4,w9,w0,w194,w1],[w4,w9,w0,w101,w70],[w4,w9,w15,w124,w3],[w4,w0,w11,0xdf000f00df000f00,w1],[w4,w0,w11,0xdfdd0f00dfdd0f00,w1],[w4,w0,w11,0xfd00f000fd00f000,w1],[w4,w0,w11,w111,w1],[w4,w0,w11,w110,w62],[w4,w0,w82,w124,w3],[w4,w0,0xf444f000f444f000,w1,w3],[w4,w0,0xf888f000f888f000,w1,w3],[w4,w0,w111,w1,w3],[w4,w0,w110,w62,w3],[w4,w15,w28,w1,w3],[w4,w15,w120,w60,w3],[w100,w0,w11,w2,w1],[w108,w0,w15,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 15) (nx := s31_x_3) (decHints s31_P 79 [0x75c75bcac4d3c14c,0xeb5d31f5d74d15c7,0x76c16cd2fcc5506c,0xdf730df6cebebdc7,0xe5fb777cd2fdc830,0x541ffb6d0575c7c0,0xcc70eb7bcac75fb,0xc17bc75d4d1ecac7,0x4cfb77c3]) s31_cfg (s31_l_3) s31_n_3 rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
set_option maxHeartbeats 0 in
theorem s31_n_4 : 112 = s31_d_4.length := by decide +kernel
def s31_d_5_0 : List (List Nat) := [[w19,w13,w61,w4,w0,w1],[w19,w13,w37,w4,w0,w2],[w26,w7,w13,w0,w2,w1],[w26,w13,w61,w4,w0,w1],[w26,w13,w37,w4,w0,w2],[w26,w13,w0,w15,w2,w1],[w26,w4,w99,w0,w2,w1],[w26,w4,w0,w11,w2,w1],[w68,w13,w0,w15,w2,w1],[w68,w4,w0,w122,w1,w3],[w46,w7,w4,w0,w8,w3],[w46,w21,w4,w0,w8,w3],[w46,w23,w4,w0,w8,w3],[w46,w4,w74,w0,w2,w1],[w46,w4,w0,w11,w2,w1],[w46,w4,w0,w15,w8,w3],[w130,w13,w0,w15,w1,w3],[w130,w14,w0,w15,w1,w3],[w130,w4,w9,w15,w1,w3],[w130,w4,w0,w82,w1,w3],[w123,w4,w0,w1,w3],[w24,w7,w13,w0,w1,w3],[w24,w17,w21,w4,w1,w3],[w24,w121,w4,w0,w1,w3],[w24,w21,w4,w9,w1,w3],[w24,w48,w4,w0,w1,w3],[w24,w13,w4,w9,w0,w1],[w24,w13,w0,w15,w1,w3],[w24,w66,w4,w0,w1,w3],[w24,w67,w4,w0,w1,w3],[w24,w14,w0,w15,w1,w3],[w24,w4,w74,w0,w1,w3],[w24,w4,w99,w0,w1,w3],[w24,w4,w9,w15,w1,w3],[w24,w4,w0,w11,w1],[w24,w4,w0,w11,w1,w3],[w24,w4,w0,w82,w1,w3],[w24,w4,w0,w81,w1,w3],[w142,w67,w4,w2,w1,w3],[w142,w61,w4,w0,w1,w3],[w142,w37,w4,w0,w2,w3],[w38,w7,w4,w0,w11,w1],[w38,w4,w0,w11,w1],[w38,w4,w0,w11,w1,w3],[0x2200aaaa2200aaaa,w4,w0,w87,w2,w1],[w27,w7,w4,w0,w11,w2],[w27,w7,w4,w0,w2,w3],[w27,w4,w0,w11,w2],[w27,w4,w0,w11,w2,w1],[w27,w4,w0,w11,w2,w3],[w7,w41,w4,w0,w2,w3],[w7,w21,w44,w2,w1,w3],[w7,w21,w4,w8,w1,w3],[w7,w21,w2,w1,w3,w32],[w7,w48,w2,w1,w3],[w7,w44,w4,w0,w8,w3],[w7,w13,w61,w0,w1,w3],[w7,w13,w37,w0,w2,w3],[w7,w13,w9,w0,w2,w1],[w7,w13,w0,w11,w2,w1],[w7,w13,w0,w8,w1,w3],[w7,w13,w0,w2,w1,w3],[w7,w13,w0,w2,w1,w18],[w7,w13,w0,w2,w70,w3],[w7,w13,w0,w101,w1,w3],[w7,w13,w15,w2,w1,w3],[w7,w66,w0,w2,w1,w3],[w7,w131,w0,w2,w1,w3],[w7,w37,w4,w0,w2,w3],[w7,w14,w0,w8,w1,w3],[w7,w100,w0,w2,w1,w3],[w7,w108,w0,w2,w1,w3],[w7,w74,w0,w2,w1,w3],[w34,w57,w4,w0,w1,w3],[w34,w41,w4,w0,w2,w3],[w34,w21,w2,w1,w3],[w34,w13,w9,w0,w2,w1],[w34,w13,w0,w2,w1,w3],[w34,w4,w0,w8,w1,w3],[w34,w4,w0,w2,w60,w3],[w71,w4,w9,w2,w1,w3],[w71,w4,w0,w2,w1,w3],[w71,w4,w15,w2,w1,w3],[0x2222ff222222ff22,w4,w0,w2,w1,w3],[w106,w13,w0,w2,w1,w3],[w57,w13,w4,w9,w0,w1],[w57,w4,w9,w0,w1,w32],[w57,w4,w9,w15,w1,w3],[w57,w4,w0,w81,w1,w3],[w36,w21,w4,w0,w8,w3],[w36,w13,w4,w9,w2,w1],[w36,w23,w4,w0,w8,w3],[w41,w17,w4,w0,w2,w3],[w41,w13,w4,w9,w0,w2],[w41,w13,w4,w0,w2,w3],[w41,w14,w4,w0,w2,w3],[w41,w4,w9,w0,w87,w2],[w41,w4,w9,w0,w2,w32],[w41,w4,w9,w15,w2,w3],[w41,w4,w0,w81,w2,w3],[w41,w4,w0,w15,w2,w3],[w17,w21,w4,w8,w1,w3],[w17,w21,w4,w2,w1,w3],[w17,w48,w4,w2,w1,w3],[w17,w151,w4,w2,w1,w3],[w17,w13,w15,w2,w1,w3],[w17,w166,w4,w2,w1,w3],[w17,w67,w4,w2,w1,w3],[w17,w37,w4,w0,w2,w3],[w17,w14,w15,w2,w1,w3],[w17,w4,w165,w2,w1,w3],[w49,w21,w4,w2,w1,w3],[w102,w4,w9,w0,w2,w1],[w83,w4,w0,w2,w1],[w121,w61,w4,w0,w1,w3],[w121,w37,w4,w0,w2,w3],[w121,w4,w0,w8,w1,w3],[w121,w4,w0,w2,w70,w3],[w121,w4,w0,w101,w1,w3],[w121,w4,w88,w2,w1,w3],[w21,w44,w4,w0,w8,w3],[w21,w13,w4,w9,w2,w1],[w21,w84,w4,w2,w1,w3],[w21,w66,w4,w2,w1,w3],[w21,w166,w4,w2,w1,w3],[w21,w23,w4,w8,w1,w3],[w21,w37,w4,w0,w2,w3],[w21,w4,w186,w0,w8,w3],[w21,w4,w9,w8,w1,w3],[w21,w4,w9,w2,w1,w32],[w21,w4,w0,w87,w2,w1],[w21,w4,w0,w11,w2,w1],[w21,w4,w0,w2,w1,w18],[w21,w4,w0,w2,w1,w109],[w21,w4,w35,w2,w1,w3],[w21,w4,w164,w2,w1,w3],[w21,w4,w134,w2,w1,w3],[w21,w4,w11,w2,w1],[w21,w4,w11,w2,w1,w3],[w21,w4,w88,w2,w1,w3],[0x4444554444445544,w4,w0,w2,w1,w3],[w48,w13,w4,w0,w2,w1],[w48,w4,w0,w8,w1,w3],[w48,w4,w0,w2,w1,w32],[w196,w14,w0,w2,w1,w3],[w196,w4,w0,w2,w1,w3],[w196,w0,w15,w2,w1,w3],[0x4444ff444444ff44,w4,w0,w2,w1,w3],[0x4455000044550000,w4,w0,w87,w2,w1],[0x4455000044550000,w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 112) (nx := s31_x_4) (decHints s31_P 347 [0x5f15f430dfe2f05f,0x1f230df51f35f7d2,0x4f2f520f2b045f6,0xc081f071f11af52b,0xc003f5c065f055f4,0x23f3c30e113f4c05,0x3f1dc33f8d5ebdc5,0xc0e131cc0e15eb64,0x3903c11fb11bc7ca,0xec77ec1130f1e630,0x1f16116675fec770,0x95f3985f53f30393,0xb62e5be20df40f38,0xb1fa1f91f40fa5f5,0x150f9d9dc1f01396,0x1fadb5fc1f4dd1f1,0xf038031fe1f165bb,0xc5f02fbd63ff1f60,0x1b670f442473fbd,0xc97f2b20f05bd80f,0x7cd097f8c5007708,0x5b2281f0f2f070f7,0x2b612f4424260f02,0x22f25521012f1300,0x188383f217d26630,0x5d5f93f30f5b371f,0xd2f90f132f1b93f2,0x52f60fa7f142f0b7,0x52f2a3f380388e5f,0x50502b07832b20df,0x2af39a00a3fd5f75,0xf96d399f5fa0f381,0xb0f1053f8dd85f95,0x70a0f003af442bbd,0x2f11443afb7f12f7,0xf1e673f11b0f65f3,0x6c5fb5fc7f91f663,0x470f30e006f473f2,0x996330f30f855f2e,0x3]) s31_cfg (s31_l_4) s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w44,w13,w14,w0,w2,w1],[w44,w13,w9,w0,w2,w1],[w44,w23,w4,w0,w8,w3],[w44,w23,w15,w2,w1,w3],[w44,w4,w0,w11,w2,w1],[w44,w4,w0,w15,w8,w3],[w13,w144,w4,w0,w2,w1],[w13,w195,w4,w0,w2,w1],[w13,0x5f550f005f550f00,w4,w0,w1,w3],[w13,w131,w0,w2,w1,w3],[w13,w23,w15,w2,w1,w3],[w13,w55,w0,w2,w1,w3],[w13,w67,w4,w9,w2,w1],[w13,w67,w15,w2,w1,w3],[w13,w61,w37,w4,w0,w3],[w13,w61,w14,w4,w0,w1],[w13,w61,w4,w9,w0,w1],[w13,w61,w4,w0,w70,w3],[w13,w61,w0,w15,w1,w3],[w13,w40,w9,w0,w2,w1],[w13,w37,w14,w4,w0,w2],[w13,w37,w4,w9,w0,w2],[w13,w37,w4,w0,w2,w3],[w13,w37,w4,w0,w101,w3],[w13,w37,w0,w15,w2,w3],[w13,w14,w4,w0,w8,w1],[w13,w14,w4,w0,w2,w70],[w13,w14,w0,w15,w2,w1],[w13,w43,w0,w2,w1],[w13,w4,w192,w0,w2,w1],[w13,w4,0xbb00ff00bb00ff00,w0,w2,w3],[w13,w4,w74,w0,w2,w1],[w13,w4,w31,w9,w2,w1],[w13,w4,w9,w0,w8,w1],[w13,w4,w9,w0,w2,w1],[w13,w4,w9,w0,w2,w70],[w13,w4,w9,w0,w2,w60],[w13,w4,w9,w0,w101,w1],[w13,w4,w9,w0,w120,w1],[w13,w4,w9,w88,w2,w1],[w13,w4,w9,w15,w2,w1],[w13,w4,w54,w0,w2,w1],[w13,w4,w54,w2,w1],[w13,w4,w0,w87,w2,w1],[w13,w4,w0,w11,w2,w1],[w13,w4,w0,0xee00ff00ee00ff00,w2,w3],[w13,w4,w0,w82,w2,w1],[w13,w4,w0,w194,w1,w3],[w13,w4,w0,w101,w70,w3],[w13,w99,w0,w2,w1,w3],[w13,w9,w0,w81,w2,w1],[w13,w9,w0,w15,w2,w1],[w13,w9,w15,w2,w1],[w13,w9,w15,w2,w1,w3],[w13,w0,w134,w2,w1,w3],[w13,w0,w122,w15,w1,w3],[w13,w0,w143,w2,w1,w3],[w13,w0,w107,w2,w1,w3],[w13,w0,w82,w15,w2,w1],[w13,w0,w81,w2,w1,w3],[w13,w0,w15,w8,w1,w3],[w13,w0,w15,w2,w1,w3],[w13,w0,w15,w2,w70,w3],[w13,w0,w15,w101,w1,w3],[w13,w88,w15,w2,w1,w3],[0x5555444455554444,w4,w9,w0,w2,w1],[w144,w4,w0,w2,w1],[0x55ff000055ff0000,w4,w9,w0,w2,w1],[w84,w4,w0,w2,w1,w3],[w84,w4,w15,w2,w1,w3],[w84,w4,w2,w1,w3],[w84,w0,w2,w1,w3],[w152,w23,w4,w0,w8,w3],[0x7733000077330000,w4,w0,w2,w1,w3],[0x7733550077335500,w4,w0,w2,w1,w3],[0x7755000077550000,w4,w0,w2,w1,w3],[0x7755330077553300,w4,w0,w2,w1,w3],[w66,w4,w0,w8,w1,w3],[w66,w4,w0,w2,w1,w3],[w66,w4,w15,w2,w1,w3],[w66,w0,w15,w2,w1,w3],[w131,w4,w0,w2,w1,w3],[w166,w4,w0,w2,w1,w3],[w119,w4,w0,w8,w1,w3],[w23,w37,w4,w0,w2,w3],[w23,w4,w0,w87,w2,w1],[w23,w4,w0,w2,w1,w109],[w23,w4,w122,w15,w1,w3],[w23,w4,w15,w8,w1,w3],[w55,w4,w0,w8,w1,w3],[w67,w61,w4,w0,w1,w3],[w67,w37,w4,w0,w2,w3],[w67,w4,w0,w8,w1,w3],[w67,w4,w0,w2,w70,w3],[w67,w4,w0,w101,w1,w3],[w67,w4,w15,w2,w1,w3],[0x8888ff888888ff88,w4,w0,w2,w1,w3],[0x88aa000088aa0000,w4,w0,w87,w2,w1],[0x88cc88cc88cc88cc,w4,w15,w2,w1,w3],[0xa0a0e0e0a0a0e0e0,w4,w100,w0,w1,w3],[0xa0a0e0e0a0a0e0e0,w100,w0,w1,w3],[w61,w4,w0,w88,w1,w3],[w37,w14,w4,w0,w2,w3],[w37,w4,w9,w0,w2,w3],[w37,w4,w0,w88,w2,w3],[w37,w4,w0,w15,w2,w3],[w14,w4,w0,w87,w2,w1],[w14,w99,w0,w2,w1,w3],[w14,w9,w15,w2,w1,w3],[w14,w0,w134,w2,w1,w3],[w14,w0,w122,w15,w1,w3],[w14,w0,w143,w2,w1,w3],[w14,w0,w107,w2,w1,w3],[w14,w0,w81,w2,w1,w3],[w14,w0,w15,w8,w1,w3],[w14,w0,w15,w2,w1,w3],[w161,w0,w15,w2,w1,w3],[w43,w0,w15,w2,w1,w3],[w4,w108,w0,w8,w3],[w4,w192,w9,w0,w2,w1],[w4,0xbb330000bb330000,w0,w2,w1,w3],[w4,0xbb33aa00bb33aa00,w0,w2,w1,w3],[w4,0xbbaa0000bbaa0000,w0,w2,w1,w3],[w4,w160,w0,w2,w1,w3],[w4,w165,w9,w2,w1,w3],[w4,w165,w0,w8,w3],[w4,w74,w0,w8,w1,w3],[w4,w74,w0,w2,w96,w1],[w4,w74,w0,w2,w1,w3],[w4,w74,w0,w2,w1,w32],[w4,0xbbbb8888bbbb8888,w0,w2,w1,w3],[w4,w99,w9,w0,w2,w1],[w4,w99,w0,w8,w1,w3],[w4,w99,w0,w2,w1,w3],[w4,0xbbffaaaabbffaaaa,w0,w2,w1,w3],[w4,w9,w0,0xcfcc0f00cfcc0f00,w1,w3],[w4,w9,w0,w11,w2,w1],[w4,w9,w0,w28,w1,w3],[w4,w9,w88,w2,w1,w3],[w4,w9,w122,w15,w1,w3],[w4,w9,w143,w2,w1,w3],[w4,w9,w107,w2,w1,w3],[w4,w9,w59,w2,w1,w3],[w4,w9,w15,w8,w1,w3],[w4,w9,w15,w2,w1,w3],[w4,w9,w15,w2,w1,w32],[w4,w9,w15,w2,w60,w3],[w4,w9,w15,w120,w1,w3],[w4,0xcccc00cccccc00cc,w15,w2,w1,w3],[w4,w54,w15,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 112) (nx := s31_x_4) (decHints s31_P 362 [0x3fedf1fed17d2f07,0x5f6ac3ed0e180f6,0x6793061f35f15f0,0xfd062f0416f530df,0xf5b4af4af98472f,0xd7f5fd4af36d82f3,0x80c0fcd00b3f082f,0xc20dfc0f072f36d3,0xf051f0e5664af077,0xf2af03800330045,0x2f7e0f126f1d0f0a,0x30f36f62f12b1179,0xf36f6f0fc3f11a2f,0xe54110f0f0dfc600,0xf30f880025f0e2f1,0x1138008ccd15b630,0x8c57d2b118977dd3,0xfc0fa2f82f00f004,0x52fc3f93f0d83f22,0xe0fd2fd2f55dc57b,0xf057b1af700e5ec,0xce0f00eb2b5b3f5d,0xf56da2f052b07b,0xf1f46d3f660018c5,0x90f1e07001e1602f,0x116f39946f024307,0xd5300ed02fd3f42f,0x3f562f0030072f0f,0x5577556330f30f80,0xb118316fcd38815b,0x330df6677c0e6752,0x33111e781f13f006,0xe1707000e31e735d,0x30105c305e700331,0x77fc3160f15b6793,0xe56fb3f5d0f57bfc,0xb52b17fb66fe0f10,0x1f0d41f01fc3f52,0x6630df55]) s31_cfg (s31_l_4) s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := [[w4,w191,w15,w2,w1,w3],[w4,w0,w164,w8,w3],[w4,w0,w87,0xeeffaaaaeeffaaaa,w2,w1],[w4,w0,0xdd000000dd000000,w11,w2,w1],[w4,w0,0xdd550000dd550000,w2,w1,w3],[w4,w0,0xddcc0000ddcc0000,w2,w1,w3],[w4,w0,0xddcc5500ddcc5500,w2,w1,w3],[w4,w0,w134,w8,w3],[w4,w0,w11,w8,w1],[w4,w0,w11,w8,w1,w3],[w4,w0,w11,w2,w96,w1],[w4,w0,w11,w2,w1],[w4,w0,w11,w2,w1,w3],[w4,w0,w11,w2,w1,w18],[w4,w0,w11,w2,w1,w32],[w4,w0,w11,w2,w62],[w4,w0,w11,w2,w62,w3],[w4,w0,w11,w110,w1],[w4,w0,w11,w110,w1,w3],[w4,w0,0xdddd8888dddd8888,w2,w1,w3],[w4,w0,w122,w82,w1,w3],[w4,w0,0xeeaa0000eeaa0000,w2,w1,w3],[w4,w0,0xeecc0000eecc0000,w2,w1,w3],[w4,w0,0xeeccaa00eeccaa00,w2,w1,w3],[w4,w0,w82,w8,w1,w3],[w4,w0,w82,w2,w1,w3],[w4,w0,w82,w2,w1,w32],[w4,w0,0xeeee00eeeeee00ee,w2,w1,w3],[w4,w0,0xeeee2222eeee2222,w2,w1,w3],[w4,w0,0xeeee4444eeee4444,w2,w1,w3],[w4,w0,w81,w8,w1,w3],[w4,w0,w81,w2,w1,w3],[w4,w0,w81,w2,w60,w3],[w4,w0,w81,w120,w1,w3],[w4,w0,0xeeeeaaeeeeeeaaee,w2,w1,w3],[w4,w0,w15,w124,w3],[w4,w0,0xeeffaaaaeeffaaaa,w2,w1,w3],[w4,w0,w8,w109],[w4,w0,w194,w1,w3],[w4,w0,w101,w70,w3],[w4,w0,w28,w1,w3],[w4,w0,w120,w60,w3],[w4,w11,w15,w2,w1],[w4,w11,w15,w2,w1,w3],[w100,w0,w15,w2,w1,w3],[w108,w0,w15,w2,w1,w3],[w74,w0,w15,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 112) (nx := s31_x_4) (decHints s31_P 181 [0x64e70e106f165f15,0x7003996399650f5b,0xf1c5f15e701b0f1,0x7f66e1f15be3f118,0xf15b0e604c1399e,0xe20df6603996115,0x1fab3e1c7f173f9d,0x5b663976f0e150fa,0x1876f3686fadab5b,0xe1630e020f0130e0,0x3f6c0e123f8d10c0,0x2f117143f1cc1313,0x7dddd06fe732f114,0xdd1e7dd7726f7dd7,0x7f66fdddd6d36fdd,0xfc1e7fc792f77fcb,0x41ff0f41f201f1e7,0x1f140faa48c40efc,0x13f0e51af8c41e1c,0x2]) s31_cfg (s31_l_4) s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := (s31_d_5_0 ++ (s31_d_5_1 ++ s31_d_5_2))
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append s31_l_5_0 (LevelN_append s31_l_5_1 s31_l_5_2))
def s31_x_5 := toC16 s31_d_5
set_option maxHeartbeats 0 in
theorem s31_n_5 : 347 = s31_d_5.length := by decide +kernel
def s31_d_6_0 : List (List Nat) := [[w19,w21,w4,w0,w2,w1,w3],[w19,w13,w4,w0,w2,w1],[w19,w4,w0,w15,w2,w1,w3],[w26,w7,w4,w0,w2,w1,w3],[w26,w17,w4,w0,w2,w1],[w26,w13,w4,w0,w2,w1],[w26,w4,w0,w15,w2,w1,w3],[w68,w4,w0,w15,w2,w1,w3],[w46,w7,w4,w0,w2,w1,w3],[w46,w21,w4,w0,w2,w1,w3],[w46,w23,w4,w0,w2,w1,w3],[w46,w4,w0,w15,w2,w1,w3],[w46,w4,w0,w8,w3],[w130,w4,w0,w15,w1,w3],[w24,w7,w4,w0,w1,w3],[w24,w17,w4,w0,w1,w3],[w24,w21,w4,w0,w1,w3],[w24,w13,w4,w0,w1,w3],[w24,w23,w4,w0,w1,w3],[w24,w14,w4,w0,w1,w3],[w24,w4,w9,w0,w1,w3],[w24,w4,w0,w15,w1,w3],[w142,w13,w4,w0,w2,w1,w3],[w142,w4,w0,w2,w1,w3],[w97,w4,w0,w2,w1,w3],[w7,w21,w4,w0,w2,w1,w3],[w7,w21,w4,w2,w1,w3],[w7,w21,w0,w2,w1,w3],[w7,w44,w4,w0,w2,w1,w3],[w7,w13,w4,w0,w2,w1,w3],[w7,w13,w0,w2,w1,w3],[w7,w23,w0,w2,w1,w3],[w7,w14,w0,w2,w1,w3],[w7,w4,w9,w0,w2,w1,w3],[w7,w4,w0,w11,w2,w1],[w7,w4,w0,w11,w2,w1,w3],[w7,w4,w0,w8,w1,w3],[w7,w4,w0,w2,w96,w1,w3],[w7,w4,w0,w2,w1,w3],[w7,w4,w0,w2,w1,w3,w18],[w7,w4,w0,w2,w1,w3,w32],[w7,w4,w0,w2,w1,w18],[w7,w4,w15,w2,w1,w3],[w34,w4,w9,w0,w2,w1,w3],[w34,w4,w0,w2,w1,w3],[w106,w4,w0,w2,w1,w3],[w57,w4,w9,w0,w1,w3],[w36,w17,w4,w2,w1,w3],[w36,w21,w4,w0,w2,w1,w3],[w36,w13,w4,w0,w2,w1,w3],[w36,w23,w4,w0,w2,w1,w3],[w36,w14,w4,w0,w2,w1,w3],[w36,w4,w9,w0,w2,w1,w3],[w36,w4,w9,w2,w1,w3],[w36,w4,w0,w8,w3],[w41,w4,w9,w0,w2,w1,w3],[w41,w4,w9,w0,w2,w3],[w41,w4,w0,w2,w3],[w17,w21,w4,w0,w2,w1,w3],[w17,w21,w4,w2,w1,w3],[w17,w44,w4,w0,w2,w1,w3],[w17,w13,w4,w0,w2,w1,w3],[w17,w23,w4,w0,w2,w1,w3],[w17,w55,w4,w0,w2,w1,w3],[w17,w40,w4,w0,w2,w1,w3],[w17,w14,w4,w0,w2,w1,w3],[w17,w4,w99,w0,w2,w1,w3],[w17,w4,w31,w2,w1,w3],[w17,w4,w9,w0,w2,w1],[w17,w4,w9,w0,w2,w1,w3],[w17,w4,w0,w8,w1,w3],[w17,w4,w0,w2,w1,w3],[w17,w4,w15,w2,w1,w3],[w49,w4,w0,w2,w1,w3],[w158,w4,w0,w2,w1,w3],[w121,w13,w4,w0,w2,w1,w3],[w121,w4,w0,w2,w1,w3],[w21,w44,w4,w0,w2,w1,w3],[w21,w13,w4,w0,w2,w1,w3],[w21,w23,w4,w2,w1,w3],[w21,w40,w4,w0,w2,w1,w3],[w21,w14,w4,w0,w2,w1,w3],[w21,w4,w186,w0,w2,w1,w3],[w21,w4,w74,w0,w2,w1,w3],[w21,w4,w9,w2,w1,w3],[w21,w4,w0,w15,w2,w1,w3],[w21,w4,w0,w8,w1,w3],[w21,w4,w0,w2,w96,w1,w3],[w21,w4,w0,w2,w1,w3],[w21,w4,w0,w2,w1,w3,0xffff4444ffff4444],[w21,w4,w0,w2,w1,w3,w32],[w21,w4,w0,w2,w1,w3,w51],[w21,w0,w15,w2,w1,w3],[w48,w14,w4,w0,w2,w1,w3],[w48,w4,w0,w2,w1,w3],[w151,w4,w0,w2,w1,w3],[0x5500000055000000,w13,w4,w0,w2,w1,w3],[w44,w13,w4,w0,w2,w1,w3],[w44,w13,w0,w2,w1,w3],[w44,w23,w4,w0,w2,w1,w3],[w44,w14,w4,w0,w2,w1,w3],[w44,w14,w0,w2,w1,w3],[w44,w4,w9,w0,w2,w1,w3],[w44,w4,w0,w15,w2,w1,w3],[w44,w4,w0,w8,w3],[w47,w14,w4,w0,w2,w1,w3],[w13,w23,w4,w0,w2,w1,w3],[w13,w67,w4,w0,w2,w1,w3],[w13,w61,w4,w0,w1,w3],[w13,w40,w4,w0,w2,w1,w3],[w13,w40,w0,w2,w1,w3],[w13,w37,w4,w0,w2,w1,w3],[w13,w37,w4,w0,w2,w3],[w13,w14,w4,w0,w2,w1],[w13,w14,w4,w0,w2,w1,w3],[w13,w4,w31,w0,w2,w1,w3],[w13,w4,w9,w0,w2,w1],[w13,w4,w9,w0,w2,w1,w3],[w13,w4,w0,w88,w2,w1,w3],[w13,w4,w0,w15,w2,w1,w3],[w13,w4,w0,w8,w1,w3],[w13,w4,w0,w2,w1,w3],[w13,w4,w0,w2,w70,w3],[w13,w4,w0,w101,w1,w3],[w13,w0,w15,w2,w1,w3],[0x5555444455554444,w4,w0,w2,w1,w3],[0x55ff000055ff0000,w4,w0,w2,w1,w3],[w152,w23,w4,w0,w2,w1,w3],[w66,w23,w4,w0,w2,w1,w3],[w66,w4,w0,w2,w1,w3],[w119,w4,w0,w2,w1,w3],[w23,w4,w0,w15,w2,w1,w3],[w23,w4,w0,w8,w1,w3],[w23,w4,w0,w2,w96,w1,w3],[w23,w4,w0,w2,w1,w3],[w23,w4,w0,w2,w1,w3,w193],[w23,w4,w0,w2,w1,w3,w32],[w23,w4,w0,w2,w1,w3,w51],[w23,w4,w15,w2,w1,w3],[w23,w0,w15,w2,w1,w3],[w55,w4,w0,w2,w1,w3],[w67,w4,w0,w2,w1,w3],[w140,w4,w0,w2,w1,w3],[0x88cc88cc88cc88cc,w4,w0,w2,w1,w3],[w40,w14,w0,w2,w1,w3],[w40,w4,w9,w0,w2,w1,w3],[w40,w4,w0,w15,w2,w1,w3],[w37,w4,w0,w2,w3],[w14,w4,w31,w0,w2,w1,w3],[w14,w4,w9,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 347) (nx := s31_x_5) (decHints s31_P 2161 [0xdf5d0df04296ff7f,0xe56af5af1e40111,0x1df7af11d005c03c,0x420fe5f6030df28,0x1dc1e2f3f104c2eb,0x8f40e06d0df04e,0xc5d1e04d51100b2f,0x2d8afa6f1e0554c6,0xf155f20df6c181df,0x5bc1ac04f2d11da6,0xc003423f1016f015,0x29af20cc0df07ce,0x20f21df0fb31f03,0xdf1341df291dfcc3,0xf0883081df110361,0x61df2e0541df00d1,0xfb7cd1fcc4e72e06,0xdf10e9b0e8b04fe7,0xb1f91f10c0e16881,0xe615140f2e1a1f11,0xf93f10e04e166112,0x3f15e7e1f61611d5,0xc02e150f104e1618,0xad1e0b66110b2e0,0xdf7750f9d16167d0,0xe012f11ad7e797d0,0x600e1f70f660e72,0xb0b0e61b2e60bd0e,0x9e7611681f0061e1,0x6622f061e0c1f116,0x67e79651df7761e0,0xe0bd09d71fad652f,0x3e9b0e12e0110e74,0x22f10b0e168b8b91,0x1a3f2e171f1170f,0x1b6faaf06b518f21,0x114f132f163fa60f,0x311001133aa0e51e,0x1e13ea0e41e104f1,0xf311df114134f24f,0x1df3b0df41238f28,0xd41ea58f48f2e451,0x611df21680f451fe,0x1120e1668c0e21e1,0x21df82fed68f01b,0xf42b00f110f644f0,0xec6f54f2b8d0dfc3,0xfe0f2292f0e0d0f1,0xf4cc0f4425fb3f45,0x2f0e21e1044e1ff0,0x4f0e61d44004411a,0xd7b4e2f21e40046,0xf22d6f02d181df6,0xbaf10e4f1f110f6c,0x2f4142e12e6078f1,0x10caf11b7f165f69,0x110f692f47b2178f,0xe10e10f0e11b173f,0x61df10e011311000,0x82f1180f11d61dfe,0x30017c16611f0f0d,0x2e13ea0e4f61df0,0x7b4141134f24f10e,0x7b4d0f424f78f1e1,0xe47b51f871dfdaf0,0x41134f78f1e13ea0,0xe19b9b0e411d0f41,0xf1e12b414bafcaf0,0x661f0e2d6f002d74,0x4111e415f90f05f,0xf24f400443002e60,0xfd3f0e435f20e434,0xf0014e31e10e2602,0x1e51142f41e1961d,0x62f205f03f271c1c,0x23320e91e2fd72f2,0xf30f2552cbcb11f,0xe1003ee6ff2f2e03,0x8f1b1e07e6fe6f03,0xf1b11df153f1f6f8,0xf3998eaf0bbbb07,0xd1421df521df0b7a,0xdf064f441a41df1c,0xbcb998db00730931,0xcb0cbcbb41df171c,0xcb56fa0f0cb0e02e,0x33e07cbcb11cb1e0,0x1df7e702e3c41df3,0x6fe753f11cd1e7a8,0xcb00338db0770e00,0xb77cb1e0dbdb77cb,0x2a5f215f75f236fd,0x23320e81e285f33f,0x2002b20dfb20df8d,0x1e32f1f86f202fe3,0x8d0021e395f0026f,0xfafe7f21121df1e3,0xf00e6fe6f1ea2244,0xee6f1911df150fe3,0x2f0bf18f2184f170,0x46f66f011f576f1b,0xab0e114f1ab151df,0x1f5f13031841df11,0xf43f14a31df2194f,0x2e1ab111bf41101,0xe0111bf1e02ee6f1,0x11f0e51e1554e213,0x21df1351df1008d0,0x1010e71e01e70e18,0xe70e170e11e71e3f,0xb101e14ea4114f12,0xe1440e10e02e151a,0xe146f01f1ab2d100,0xa2114f0e102e1550,0xe11e513f1015e04e,0x32e141551df10e02,0xe0df06b52bf4e16e,0x8fa4f3bf2a8f98fd,0x320e51e274f2c8fb,0xf2294f23320e020e,0xd2d8f3010e0badb4,0xf98f054f100217fe,0x227f4bf0b3b0c2e8,0xf416c4ff8f1e4202,0xbf5bf220441d281d,0x200222d22ab0e206,0x35f240e20021e56f,0x9d19fab2e227f09f,0x110c3b41243af3af,0xf2e0b0e3b9c9cc4f,0xfd41df00b4f30b5b,0x17f0b3b3b180f1c4,0xce3f19f53f0b3b3b,0x41df03003fb0b0c0,0x21e0b0e3b0e211e,0x20b0bab2242294f0,0x2051df0ab2294f2,0xdf13f209f51f14f0,0xf29b9b0e2ab21151,0x29f0e41d3e12126b,0x33660e200221224,0xfe2f242294f00230,0x1c1f8bf43f229f7b,0x741df0027e30b0b1,0x6b50033f5f2331e6,0x39f2e0303839fd4f,0xdf2e07e4fbbbb998,0xbc6fc6f003ebb501,0xbb037f0e4fbb0e0b,0x4f4057f47f1007bb,0xe02e64fc31df007e,0xf300764f64f0e4f1,0xf641df0cb223b61d,0xb0b131df17399837,0xe067f088347f010,0x57f1e78e3c61df33,0xe006fe717f82f67f,0xf1b9c6871df70e40,0x60f2149f447b321d,0xfc21df921dfd21df,0x5abf9bf047b0a21d,0x1df63f431dfa4f2e,0x9f33cbf0e9bbf392,0xb45f69f70e6b21f5,0x4d79f53c559fbbb,0xbbc6f004bbbb996,0x2ebb801df44bb1e,0xb771e03383e077f0,0x731dfc8f2e077bbb,0xf0e8dbf3a21df32f,0x77bbbbebf87f33cb,0xc20dfc20df25ffbf,0x62e05d89f05c087f,0xf29f0e687f99f59f,0x1f556c2fe4f1e6f4,0x399881130e0ebf02,0x44f00a9f42f701df,0xabf110cf4134fd6f,0x9fdbdb12cf79f1cf,0xfc9fb9f61f43cf48,0x37f77f5527fc0fd9,0xf5585f5cffd4cf55,0x2124f2bde9fa0fa9,0xf631df01c52951df,0x95f06b506cfd3f2b,0xdf1431dfa21a8f00,0x4f0cf7b0f01df731,0x8b9b0112e21df104,0x9ff4f2b49f831df1,0xf11b4f005b6f56bb,0xe7b81df77cf3b21d,0xf8cf7c2f0e71e02,0x700e7c2f0e700e7f,0xb2e52112004e7e9f,0x54f4430d4f2e00e6,0xe0b2f0e041ec6f7b,0xdf9f9c21df11b8f2,0xd4f99bbf6dc81df6,0x6db3fd01df099f30,0xe02cf0e099f006d,0xe6bd21dfaa3bf55,0xdbfddc81dfddf9f8,0xec6fe0fe01df6688,0x1df27751cf0e561,0x1df0a6f00229bff,0xdf4ffbfd01df69fe,0x6cd9f6cfc9f2b7b1,0xbb55b1f5601df46f,0xf8cf0ac0901dfbb,0x5e00e59c9c112007,0x126e0011df1e01ea,0x442e30e01e32e821,0xf221e0331e0211df,0x122f8fa2f0711d,0xf223003366320024,0x4f8fa2ff11dfe11d,0xe20e481fc11df224,0x23320e0233660e50,0x1df60af440e2484f,0x3b3bc4f1169c2131,0x31b711df2e1b0e9c,0xf119cfc11df000af,0x6cd1b57f1b9c9cc4,0xe6220e43003cc1b6,0x1b0e2484f0023001,0xdf021df4484f221b,0x511df411df0e4121,0xf647f0e624e11df4,0x10e269cf6621df49,0x10ea2f11df2611df,0x3b3b40e01e42e121,0x411484f0023001e6,0x20e0226821df0bf4,0x4f00230033660e21,0x21df76f1e2e21df8,0x4e33b3b000e412fb,0x32e1b1eaa11df004,0x811df0027e310e1b,0x1df2e00e322131df,0x440044003e64ff3,0x2c51df23c71df32e,0xbdb399677f211df0,0xdf321df00fe36340,0xebf1e34bf00f831,0x6f00631df1e3d4f0,0x4f24e31df3112e36,0x41dfb2f2d51df210,0x26f021f6acf40]) s31_cfg (s31_l_5) s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w14,w4,w0,w59,w2,w1,w3],[w14,w4,w0,w15,w2,w1,w3],[w14,w4,w0,w8,w1,w3],[w14,w4,w0,w2,w1,w3],[w14,w4,w0,w2,w1,w32],[w14,w0,w15,w2,w1,w3],[w161,w4,w0,w2,w1,w3],[w43,w4,w0,w2,w1,w3],[w43,w0,w2,w1,w3],[w190,w4,w0,w2,w1,w3],[w4,w100,w0,w2,w1,w3],[w4,w108,w0,w2,w1,w3],[w4,w192,w0,w2,w1,w3],[w4,w165,w0,w2,w1,w3],[w4,w74,w0,w2,w1,w3],[w4,w99,w0,w2,w1,w3],[w4,w31,w9,w2,w1,w3],[w4,w9,w0,w81,w2,w1,w3],[w4,w9,w0,w15,w2,w1,w3],[w4,w9,w0,w8,w1,w3],[w4,w9,w0,w2,w1,w3],[w4,w9,w0,w2,w1,w32],[w4,w9,w0,w2,w1,w51],[w4,w9,w0,w2,w60,w3],[w4,w9,w0,w120,w1,w3],[w4,w9,w15,w2,w1,w3],[w4,0xcccc00cccccc00cc,w0,w2,w1,w3],[w4,w54,w0,w2,w1,w3],[w4,w54,w2,w1,w3],[w4,w191,w0,w2,w1,w3],[w4,w0,w35,w2,w1,w3],[w4,w0,w164,w2,w1,w3],[w4,w0,w87,w2,w1],[w4,w0,w87,w2,w1,w3],[w4,w0,w134,w2,w1,w3],[w4,w0,w11,w2,w1],[w4,w0,w11,w2,w1,w3],[w4,w0,w88,w2,w1,w3],[w4,w0,w122,w15,w1,w3],[w4,w0,w143,w2,w1,w3],[w4,w0,w107,w2,w1,w3],[w4,w0,w82,w15,w2,w1,w3],[w4,w0,w82,w2,w1,w3],[w4,w0,w81,w2,w1,w3],[w4,w0,w59,w2,w1,w3],[w4,w0,w15,w8,w1,w3],[w4,w0,w15,w2,w96,w1,w3],[w4,w0,w15,w2,w1,w3],[w4,w0,w15,w2,w1,w3,w32],[w4,w0,w2,w1,w18],[w4,w0,w2,w1,w109],[w4,w35,w2,w1,w3],[w100,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 347) (nx := s31_x_5) (decHints s31_P 1060 [0x4f44f7f0e41d4244,0x78bf110af00621ff,0xdbcf7c2f0e71e02e,0x42e70c2f3e700e70,0x61d040e02e62110e,0x47bf0e40041e01e,0xccf24240e04111df,0x1facf4454ff4fdcf,0xf64f5691f6d31df0,0x2110e422fbcf0064,0xe01e6341df1e05e3,0x2045e02e62110e22,0x8f044e02e6248af,0x8f5e02e6248af200,0x3b110e404fe01e50,0xe23e01ea4e01e63b,0x125e01e5220fa6f0,0xfbe02e533231df21,0x1121e01e323f291d,0x41df334e05e81e32,0x7e3211239f2e0335,0x333ea1e30e0641df,0x941df4e33b3b0e1b,0xf33f2fb41df07f00,0xc6bf1014f033c41d,0x663200298f051df8,0xf7dd41df1e230033,0x1e131fe41df2af2a,0x63b3b00218fa31df,0xc1bf20094f300336,0x2b51df83f351dfd,0x1e2002ecb2e0a9f,0x1df43cf0e22e0220,0x2d75f581df03f68,0x18b9be5fc9f1e210,0x1df0af1551c1186f,0x7019fecfb4f02f38,0x1df7851df0e7e9f7,0xe7110e71e02e7d8,0x74f200db3e713e70,0x1c2e500b2f022d24,0x1e56f113322e00e,0x2f09ffcf441e010e,0x9a0df33f072f1e5b,0x1df0211e012e0550,0xf23e1f3f02e20001,0xf02161df290f581d,0x1fe81df41f22005c,0x41f41f113029924,0xdf26681df21e012e,0x220e1c554cf52261,0x6faa882fce81dffc,0x424fcfc7720e51e5,0xf6cfb9ffcfacf0e2,0x62f261df97fa7fd9,0x5a51df11a5f161df,0xecf1001cbcb55a1f,0x1df24781df21171f,0xe30e01e30e52e236,0xf224124e00e23e50,0x5e01e5005af0247a,0x2e6247af27e01e5,0x4f204fe01e56af5e,0xe00e51e2561df217,0x211496f1143e0555,0x9af17e01e55e05e5,0xe50e30e15c0df114,0x1df33661df335e03,0x61df031dff6f1142,0xdbdb5e3dc0dfc7f7,0x44e30edb0e3ae800,0x931df07f4981df,0xe32e8100db1e0eaf,0x8f1000edbae30e01,0x1dfc31df011b1bd,0xdf1aa00a61df9e35,0x8f38f1baf1411c61,0xf111e6444f4daf45,0xb1e11ea1eb1d6f68,0x1dfb0f5b6671df65,0xb06f55f1471df186,0xfcafd5f611d61df5,0x1044f4daf4040248,0x5771df31eb1d6f10,0xe0571df0e3c5f0e,0xb93fe61df1133d7f,0xf11ec1f61df65b65,0x11951df0e10112e8,0x101134f24f2e11ea,0x1df13b0e1621df0e,0xb1a51df11601dfd3,0x21bc1971df3e10e9,0xe1701dfe31df111e,0xdf5e80e311b51df1,0xdf2110e40e100a71,0xc51df3e3801dff31,0x100b71df5e8330ea,0x112d901df21d31e,0x2074f01140f971df,0x630e1012b6ff71df,0xa3fd71df11300336,0x122bf041df1e211,0x4f300336610f10f,0x110e452f381df100,0xf1e11ea1d51df112,0x10b0e19cf0e10104,0x18b0e18cfbcf67f1,0xb5f8b10e8b11ecf1,0xd71df311000e18b,0x100883d1f19b9b10,0x12d1154f1d220e14,0x104f1e11e9b0e8b1,0x1561dffcf54f0e10,0x574f5f71df5130df,0xe56e02e628f11415,0x88f11521df04fe01,0xa81df338e07e55e3,0x56e02e696f114ae3,0x5220fa6f204fe01e,0xe01e55e01e5331df,0x6f]) s31_cfg (s31_l_5) s31_n_5 rfl (by decide +kernel)
def s31_d_6 : List (List Nat) := (s31_d_6_0 ++ s31_d_6_1)
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append s31_l_6_0 s31_l_6_1)
def s31_x_6 := toC16 s31_d_6
set_option maxHeartbeats 0 in
theorem s31_n_6 : 203 = s31_d_6.length := by decide +kernel
def s31_d_7 : List (List Nat) := [[w19,w4,w0,w2,w1,w3],[w26,w4,w0,w2,w1,w3],[w46,w4,w0,w2,w1,w3],[w24,w4,w0,w1,w3],[w7,w4,w0,w2,w1,w3],[w36,w4,w0,w2,w1,w3],[w17,w4,w0,w2,w1,w3],[w21,w4,w0,w2,w1,w3],[w44,w4,w0,w2,w1,w3],[w13,w4,w0,w2,w1,w3],[w23,w4,w0,w2,w1,w3],[w40,w4,w0,w2,w1,w3],[w14,w4,w0,w2,w1,w3],[w4,w31,w0,w2,w1,w3],[w4,w9,w0,w2,w1,w3],[w4,w0,w15,w2,w1,w3],[w4,w0,w8,w1,w3],[w4,w0,w2,w96,w1,w3],[w4,w0,w2,w1,w3,w32],[w4,w0,w2,w1,w3,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 203) (nx := s31_x_6) (decHints s31_P 1005 [0xc9fde0df1e047f00,0x5e50e008ff4f1e0,0xc5e01e643c44c45e,0xd9f49f08fe01e505,0xf007d0df6d0df1e0,0x4ddc25e05e50e087,0xd6e01e56c6e01e52,0xd0df0e00bf02fe05,0xe099f0e098f0e05,0x5e3bcacfb7c07e3,0xcc03e530e03e33e,0x1fa1f1e74b7e3dde,0xf0040f3007b1fece,0xe0d1f00b5f1e4b91,0x317cfb0f196f7d41,0x1013110f10f5156,0x118f065f63f9d131,0x7d42cf5cfd5f93f0,0x12e670fbdc1fb0f1,0xf12f432f83f481f1,0xf14d171f1e11ea22,0xf610fec611a3f10,0x39bf0e31ac152f61,0xcf0ae30e9338bf0e,0x11f1fa9fe9f33003,0x6e3d7f00ed5e355f,0x6f10051f80f4b4b,0x1334b4b8e3e2f0e3,0xdfb3fad159fa2f9d,0xf1e511f11f0015c0,0xf0d311e03111f11,0x2fc0f18c1d0f87f0,0xf00e0f11f5511f9,0x3f110e5aa7b002bf,0xd00100f0d06f0e1c,0xe5d1f50020f11f05,0xf90f27cf8dfd1e01,0xb323b3b1e0c3296,0x2053f61f2397f1e,0x1f8dfd90f2cbf16f,0x7f3b0c0c3b70fbdc,0x3ca0fe5fd3f0b0ba,0xf0b0b23b0c0c202f,0xb92fc0f2cd42f255,0xc3bb1f0c0b0b72f3,0xe00bbc0b62f0c3b0,0xbe37bf0e3b2f0e30,0x81f43f75fabf30e0,0xe3f86f4b4b6e3d3f,0xf00ab5e3a5f33f00,0x5f0e0ae3f5f0e3f0,0xfad50f1cf3bf61f3,0x3d5f8f56b6b29f76,0x336f2c6b66f6b55,0xdf13f004b03b0df,0x7ff3fa4fcc0df39a,0x22f12ffafa8fe7f4,0xf2f01f6b1e56b02f,0xe0f3fa4fa5f33f00,0xf00c8f6b556b05c0,0x6b7b6c00b4fb8fd7,0x41e01e591f50017f,0x563203f90f260f7d,0x35bf1e1b329c9c52,0x9f19f0209aff6f2,0x90f27d4e8f48f38f,0xf4d8f475f1b1b2e6,0x2f1f1b1b29c662e7,0x1b1b28f9cd0f258f,0xc1b88f69c69ca1f6,0xf0e3b9f0e30e01b7,0xdcf44bf30e0be326,0xcf432e4b1e34a7f4,0xf7f5e3f2f01f00c,0xe0334b4b9e3e0f0,0x85f9d444fe4ff6f4,0x3421f21f1e53495f,0x27ff3fa4f346f1e0,0x54e5f83f467f37f4,0xe3f86f00ccf661e,0x621ff3fa4f0e068f,0x7fed00dc0df21f6,0x40f60057f21f2b00,0xb7f30cf0e31e01e5,0xdc0df5e3211233,0x15f10e0be30e0c8f,0xf10079f232e4b2e3,0xfeafbbff6f2be3c3,0xc2f69f261f2c7fc5,0xf7f1c551c42f271f,0xfb8f089f007fab00,0x3d5fbf51c1c0e0b4,0xbf0322c1c73f1c55,0x25f345f82f004b0d,0xf21c1e5223f00f0d,0xe0d4f051f80f0079,0x5f50077f1c00f0d0,0xf38fdb00db001e5b,0xffd8dfdb0f1e8f48,0x1dcf8b9b9b8b8d03,0xf4cf9f67f37f43f1,0x11eab0f60f1fafa8,0xfa8c1dc1c2f69f1e,0xd9b31f0e9b2c2c4c,0x5af310101318b8b3,0xaaf8bad10eb016af,0xf9b8b9b8be1f9b11,0xfa3faaf28f1fb1b6,0x57ff5f2e4b1e2c72,0xe2f2e4b1e2c17f00,0xb3e70e3d20f0077f,0x52fb6f88f4bcc4b4,0x31e02e31e04e362f,0x4fe32e02e31e04e,0x5a0f32ff9fd8f5e0,0x5027f3e068f2e01e,0xe039f2e089f2e01e,0x58f7e09e58e005f2,0x8d0df6e01e5cd11,0xe0d4f2e01e5c4f2e,0x7e09e59e023f3]) s31_cfg (s31_l_6) s31_n_6 rfl (by decide +kernel)
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 20 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w4,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 20) (nx := s31_x_7) (decHints s31_P 42 [0xc3d3d2ceb5dd1f7c,0x3ca1fccac4b4bfb2,0xb4b31f2c3d3d2cbc,0x1f2cdc5c40fec6c4,0xd2c3d2c4d3d4b4bb,0x4b4c4b91f3]) s31_cfg (s31_l_7) s31_n_7 rfl (by decide +kernel)
def s31_x_8 := toC16 s31_d_8
theorem s31_n_8 : 1 = s31_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def stop_T : Nat := 13373985551614735138
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,2,3,4,5],true) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348814741910323,6,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,9,[0,1,3,4,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (281470681808895,6,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,9,[0,1,2,3,4],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,3,4,5],true) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,2,4,5],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,2,3,4],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4222189076152335,7,[0,1,4,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (67555025218437360,7,[0,1,4,5],false) := mkSlice (w := 4) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,6,[0,1,3,4],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,1,3,4],false) := mkSlice (w := 36) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18374966855136706560,6,[0,1,2,4],true) := mkSlice (w := 40) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (65535,4,[0,1,2,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,5,[0,1,2,3],true) := mkSlice (w := 48) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (9259542123273814144,3,[3,4,5],false) := mkSlice (w := 7) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (9799982325021313024,3,[2,4,5],false) := mkSlice (w := 11) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2814792717434890,4,[1,4,5],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (720586935663331840,4,[1,4,5],true) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (11574251045037015040,4,[1,3,5],true) := mkSlice (w := 21) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1347440720,3,[1,3,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (47850746051952640,3,[1,5],true) := mkSlice (w := 17) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (12249790989299875840,4,[1,2,5],true) := mkSlice (w := 25) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (844437815230467,3,[0,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3311419785987,3,[0,3,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14699973484109365248,3,[0,2,4],false) := mkSlice (w := 42) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (4222124651642880,4,[0,1,5],true) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1080863910820577280,4,[0,1,5],true) := mkSlice (w := 24) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (4222189075169280,4,[0,1,4],false) := mkSlice (w := 32) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (71776119061217280,3,[0,1],true) := mkSlice (w := 48) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4,5],true),(3689348814741910323,6,[0,2,3,4,5],false),(1085102592571150095,8,[0,1,3,4,5],false),(17361641481138401520,9,[0,1,3,4,5],false),(71777214294589695,7,[0,1,4,5],false),(281470681808895,6,[0,1,2,3,5],false),(4294967295,6,[0,1,2,3,4],false),(18446744069414584320,9,[0,1,2,3,4],false),(5787213827046133840,3,[1,3,4],false),(11574427654092267680,6,[1,3,4,5],true),(12249977906276641280,6,[1,2,4,5],true),(1431655765,4,[1,2,3,4],false),(3689348813882916864,4,[0,2,3,4],false),(4222189076152335,7,[0,1,4,5],false),(67555025218437360,7,[0,1,4,5],false),(1085102592318504960,6,[0,1,3,4],false),(17361641477096079360,6,[0,1,3,4],false),(18374966855136706560,6,[0,1,2,4],true),(65535,4,[0,1,2,3],false),(18446462598732840960,5,[0,1,2,3],true),(9259542123273814144,3,[3,4,5],false),(9799982325021313024,3,[2,4,5],false),(2814792717434890,4,[1,4,5],true),(720586935663331840,4,[1,4,5],true),(11574251045037015040,4,[1,3,5],true),(1347440720,3,[1,3,4],false),(47850746051952640,3,[1,5],true),(12249790989299875840,4,[1,2,5],true),(844437815230467,3,[0,4,5],false),(3311419785987,3,[0,3,5],false),(14699973484109365248,3,[0,2,4],false),(4222124651642880,4,[0,1,5],true),(1080863910820577280,4,[0,1,5],true),(4222189075169280,4,[0,1,4],false),(71776119061217280,3,[0,1],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact stop_s_33
  · exact stop_s_34
  · exact stop_s_35
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(28,[]),(22,[]),(25,[]),(11,[]),(32,[]),(19,[]),(32,[(0,0,2)]),(27,[]),(30,[]),(2,[]),(20,[]),(11,[(0,0,2)]),(0,[]),(10,[]),(35,[]),(31,[]),(6,[]),(14,[(0,1,2)]),(21,[]),(7,[]),(23,[]),(14,[]),(12,[]),(9,[]),(14,[(2,2,1)]),(33,[(0,0,2)]),(2,[(0,0,4)]),(11,[(2,0,3)]),(18,[(0,1,3)]),(14,[(2,0,1),(2,2,4)]),(14,[(0,0,3)]),(4,[(2,0,1),(2,3,5)]),(14,[(0,0,3),(2,0,1)]),(8,[(2,0,1),(1,4,5)]),(11,[(0,0,3)]),(14,[(2,0,1)]),(10,[(0,0,2)]),(29,[]),(8,[(2,0,1),(2,4,5)]),(14,[(0,0,3),(2,1,4)]),(24,[]),(14,[(0,0,1)]),(13,[]),(4,[(0,0,4),(1,1,5)]),(2,[(0,0,4),(1,0,3)]),(14,[(2,0,1),(2,2,4),(0,0,3)]),(4,[(0,1,3),(2,0,5)]),(4,[(0,1,3),(1,2,5)]),(8,[(1,0,1)]),(11,[(0,0,2),(1,1,4)]),(8,[(0,1,4),(2,0,5)]),(14,[(0,0,3),(0,1,2)]),(8,[(2,4,0),(2,0,1)]),(8,[(2,4,1),(2,0,5)]),(8,[(2,0,1)]),(4,[(0,0,1)]),(7,[(1,0,3)]),(7,[(1,0,3),(0,2,3)]),(8,[(2,1,4),(2,0,5)]),(4,[(2,0,1),(1,3,5)]),(7,[(0,2,3)]),(14,[(1,1,2)]),(14,[(0,1,2),(2,0,4)]),(8,[(0,0,4)]),(4,[(2,3,1),(2,0,5)]),(14,[(0,0,3),(2,2,4)]),(14,[(0,0,3),(2,1,4),(2,0,1)]),(8,[(2,0,4)]),(8,[(0,0,1)]),(8,[(2,1,0),(2,0,1)]),(8,[(2,1,4)]),(8,[(2,0,4),(1,1,5)]),(8,[(0,2,3),(2,0,1)]),(8,[(1,1,4)]),(4,[(2,3,1)]),(8,[(0,1,4)]),(7,[(1,0,1)]),(8,[(0,1,4),(1,0,1)]),(8,[(2,4,1)]),(8,[(1,0,4)]),(8,[(1,0,3)]),(4,[(2,0,1)]),(8,[(1,0,1),(0,0,1)]),(4,[(2,0,3),(1,1,5)]),(4,[(0,0,4),(0,1,3),(2,0,6)]),(11,[(0,0,2),(2,0,3)]),(8,[(1,3,4)]),(4,[(2,1,3)]),(4,[(2,0,3)]),(8,[(2,1,0)]),(10,[(2,0,3)]),(14,[(0,0,3),(1,1,4)]),(8,[(2,0,4),(2,1,5)]),(4,[(0,0,4),(1,1,5),(2,0,1)]),(4,[(0,1,3)]),(8,[(1,0,1),(2,4,1)]),(4,[(0,0,3),(2,5,1)]),(8,[(1,0,1),(0,0,4)]),(4,[(0,0,1),(2,3,5)]),(4,[(0,0,4),(2,3,1)]),(8,[(0,0,4),(2,0,1)]),(4,[(0,0,4),(0,1,3)]),(8,[(2,4,1),(1,0,5)]),(4,[(2,1,3),(2,0,5)]),(4,[(0,0,4),(2,0,1)]),(8,[(1,0,1),(2,0,4)]),(4,[(1,1,3)]),(8,[(0,0,1),(2,0,1)]),(8,[(2,0,3),(1,1,5)]),(8,[(2,4,0),(1,0,1)]),(4,[(2,0,1),(2,3,5),(0,0,4)]),(8,[(2,4,0)]),(8,[(0,2,3),(0,1,4)]),(8,[(0,2,3),(0,0,1)]),(8,[(2,1,4),(2,4,0)]),(8,[(1,0,4),(0,1,4)]),(14,[(0,0,3),(2,4,1)]),(4,[(0,0,3),(2,0,1)]),(8,[(2,1,4),(2,0,5),(2,4,0)]),(14,[(0,0,3),(0,1,2),(2,0,5)]),(14,[(0,0,3),(1,1,4),(2,0,1)]),(16,[(2,0,1),(2,3,4)]),(8,[(1,1,3)]),(8,[(2,0,3)]),(8,[(0,1,4),(1,3,5)]),(8,[(0,1,4),(2,4,0),(1,0,1)]),(2,[(1,0,3)]),(8,[(1,0,1),(2,0,1)]),(8,[(2,0,1),(1,4,5),(2,4,0)]),(18,[(0,1,3),(1,2,4)]),(8,[(2,1,0),(2,0,4),(1,1,6)]),(8,[]),(8,[(0,2,3)]),(8,[(1,0,3),(0,2,3)]),(8,[(0,0,4),(2,5,1)]),(8,[(1,0,1),(0,4,5)]),(8,[(0,0,1),(2,4,5)]),(4,[(0,0,4),(2,0,3),(1,1,6)]),(4,[(0,0,4),(2,3,1),(2,0,6)]),(8,[(0,1,4),(2,4,0)]),(8,[(2,0,1),(2,4,5),(0,2,3)]),(8,[(2,1,0),(2,0,4)]),(14,[(2,0,1),(1,2,4),(0,0,3)]),(8,[(2,4,0),(1,0,1),(2,0,1)]),(11,[(2,2,3),(1,1,4)]),(8,[(0,2,3),(2,4,1)]),(4,[(0,0,1),(2,0,1)]),(6,[(2,0,4)]),(8,[(0,2,3),(0,0,4)]),(8,[(2,1,4),(1,0,5)]),(4,[(0,0,4),(2,0,3)]),(8,[(2,4,0),(1,3,5)]),(26,[]),(8,[(0,0,1),(0,4,5)]),(4,[(0,0,1),(0,3,5)]),(8,[(1,0,3),(2,5,1)]),(8,[(0,2,3),(1,0,3),(2,6,1)]),(15,[(0,0,3),(2,0,1),(1,2,5)]),(4,[]),(8,[(2,4,3)]),(8,[(2,1,3)]),(4,[(0,0,3)]),(4,[(2,1,3),(2,4,5)]),(4,[(0,1,3),(1,1,3)]),(8,[(0,1,4),(1,0,5)]),(10,[(0,0,3)]),(4,[(2,0,3),(2,1,5)]),(8,[(0,2,3),(2,4,1),(2,0,6)]),(8,[(0,2,3),(0,1,4),(2,0,6)]),(8,[(1,1,3),(0,2,3)]),(8,[(2,1,4),(2,0,1)]),(8,[(0,1,4),(2,0,1)]),(15,[(0,0,3)]),(3,[(0,0,4),(0,3,4),(2,0,6)]),(34,[]),(14,[(2,2,1),(0,0,3)]),(8,[(1,0,4),(2,5,1)]),(4,[(0,0,4),(1,1,5),(0,1,3)]),(3,[(0,0,4),(1,1,5),(2,0,1)]),(15,[(2,0,1),(2,2,4)]),(5,[(0,0,3),(0,1,3),(2,0,5)]),(23,[(0,1,2)]),(4,[(0,0,4)]),(8,[(2,4,1),(2,1,4)]),(4,[(2,3,1),(2,1,3)]),(4,[(0,1,3),(2,3,1)]),(8,[(1,1,4),(0,1,4)]),(15,[(2,0,1)]),(8,[(2,1,0),(2,4,5)]),(4,[(0,0,4),(0,1,3),(1,2,6)]),(14,[(2,0,1),(1,2,4)]),(4,[(0,0,4),(2,0,1),(1,3,6)]),(3,[(2,0,1),(1,3,5),(0,0,4)]),(8,[(2,3,2),(2,1,0)]),(1,[(2,0,4),(0,0,3)]),(8,[(2,0,1),(2,4,5),(1,0,1)]),(8,[(1,3,4),(0,2,3)]),(8,[(2,4,1),(2,1,0)]),(8,[(1,0,4),(0,1,4),(2,3,6)]),(8,[(1,0,4),(0,1,4),(2,2,6)]),(4,[(2,0,2),(0,1,3)]),(8,[(0,2,3),(2,1,0),(2,3,0)]),(24,[(0,0,1)]),(4,[(0,0,4),(2,0,2),(0,1,3)]),(8,[(2,4,0),(2,0,4)]),(8,[(2,4,0),(2,3,5),(2,0,1)]),(8,[(2,4,0),(2,2,5),(2,0,1)]),(3,[(0,0,4),(1,1,5),(1,0,2)]),(8,[(2,0,1),(2,4,5),(2,4,0)]),(25,[(1,0,1)]),(3,[(0,0,3)]),(4,[(1,2,3),(0,1,3)]),(14,[(0,1,2),(2,0,1)]),(15,[(0,1,2),(2,2,1)]),(8,[(0,2,3),(2,4,0)]),(8,[(0,2,3),(2,1,0)]),(8,[(1,1,4),(2,5,0)]),(4,[(0,1,3),(2,2,5),(2,0,4)]),(10,[(0,0,2),(1,1,4)]),(15,[(0,1,2),(1,0,4)]),(8,[(2,3,2),(2,4,0)]),(25,[(2,2,1)]),(4,[(0,0,4),(0,1,4),(2,0,6)]),(14,[(0,0,2)]),(8,[(0,1,4),(2,4,1)]),(8,[(1,0,3),(0,1,4)]),(14,[(0,0,2),(2,0,1)]),(14,[(0,1,2),(0,0,3),(2,0,1)]),(4,[(0,0,4),(1,1,5),(2,0,3)]),(8,[(1,0,1),(2,4,5)]),(8,[(2,4,0),(2,1,0)]),(8,[(2,3,4),(1,0,5)]),(8,[(2,3,1),(1,0,5)]),(8,[(1,0,1),(2,3,5)]),(8,[(2,4,0),(2,3,0)]),(8,[(2,4,0),(2,3,5)]),(8,[(2,4,0),(2,2,5)]),(8,[(0,2,3),(2,3,4),(1,0,6)]),(8,[(0,2,3),(2,3,1),(1,0,6)]),(8,[(2,4,1),(2,3,1),(1,0,6)]),(16,[(2,1,3),(1,0,4)]),(8,[(0,1,4),(2,3,1),(1,0,6)]),(8,[(0,1,4),(1,0,1),(2,3,6)]),(8,[(0,1,4),(2,0,1),(2,4,0)]),(8,[(2,0,1),(2,3,4),(1,0,6)]),(8,[(1,0,1),(2,3,4),(1,0,6)]),(8,[(2,4,0),(1,0,1),(2,3,6)]),(8,[(0,0,4),(1,0,1),(2,3,6)]),(8,[(2,0,1),(1,4,5),(2,1,0)]),(8,[(2,0,1),(2,1,4),(1,0,6)]),(8,[(0,2,3),(2,0,1),(2,3,4),(1,0,7)]),(8,[(0,2,3),(1,0,1),(2,3,4),(1,0,7)]),(8,[(0,1,4),(2,4,0),(1,0,1),(2,3,7)]),(8,[(1,0,1),(2,0,1),(2,4,6),(2,4,0)]),(8,[(0,1,4),(2,3,5)]),(8,[(0,1,4),(2,2,5)]),(4,[(0,1,3),(2,0,1)]),(8,[(2,3,0)]),(8,[(0,2,3),(2,3,0)]),(8,[(2,4,1),(2,3,0)]),(14,[(2,2,1),(2,0,4),(0,0,3)]),(8,[(0,1,4),(2,3,0)]),(4,[(0,1,3),(0,0,4),(2,0,1)]),(3,[(2,0,1),(1,3,5)]),(8,[(0,0,4),(2,3,0)]),(8,[(2,1,0),(2,3,0)]),(8,[(1,0,1),(2,3,0)]),(8,[(2,0,1),(1,0,4)]),(8,[(1,0,1),(2,5,4)]),(8,[(2,4,0),(0,0,1)]),(4,[(0,0,4),(2,3,4),(2,0,6)]),(8,[(2,4,0),(2,1,5)]),(8,[(2,4,0),(1,1,5)]),(8,[(2,3,1),(2,0,4)]),(8,[(0,1,3),(2,0,4)]),(4,[(0,0,4),(2,4,1),(2,0,6)]),(7,[(0,1,2)]),(8,[(2,3,4),(2,0,1)]),(4,[(2,0,1),(2,3,5),(0,0,3)]),(6,[(2,3,2)]),(8,[(0,2,3),(1,0,1),(2,3,0)]),(16,[(1,0,1)]),(15,[(0,1,2),(1,0,4),(0,0,3)]),(8,[(0,1,4),(2,4,0),(2,3,0)]),(8,[(2,0,4),(2,1,5),(1,0,1)]),(8,[(2,4,0),(2,3,5),(2,3,0)]),(8,[(2,1,0),(2,0,1),(1,0,4)]),(8,[(2,0,1),(2,4,5),(1,0,4)]),(8,[(2,4,0),(1,0,1),(2,6,4)]),(10,[(2,2,3),(2,1,4)]),(8,[(2,4,0),(1,0,1),(0,0,4)]),(17,[(2,3,0)]),(8,[(2,4,0),(2,3,5),(1,0,1)]),(8,[(2,4,0),(2,2,5),(1,0,1)]),(4,[(0,0,4),(1,1,5),(2,3,4),(2,0,7)]),(8,[(2,4,0),(2,1,5),(1,0,1)]),(8,[(1,0,1),(0,2,5),(2,0,4)]),(4,[(0,1,3),(0,0,4),(2,3,6),(1,1,4),(2,0,8)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,8,9,12,13,14,15,16,17,20,21,24,25,28,29,40,44,45,46,47,48,51,52,55,56,59,60,61,63],[0,2,3,4,6,7,10,11,18,19,22,23,26,27,30,31,32,33,34,35,36,37,38,39,41,42,43,49,50,53,54,57,58,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := stop_t.mts.map (Nat.pow 2)
def stop_QM : List Nat := stop_t.xts.map (Nat.pow 2)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 298 298 (Nat.pow 2 34 - 1) 30 34 (Nat.pow 2 34) (mkRep 34 30) (Nat.pow 2 1020 - 1) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,5,2,3,6,12,7,8,11,9,10,16,15,26,23],[4,14,17,20,19,27,22,18,29,13,34,25,33,21,28,44],[24,39,45,36,30,42,32,49,38,57,60,56,40,31,52,35],[46,37,66,76,65,51,91,69,306,41,305,309,308,365,322,335],[64,48,55,300,85,303,302,304,311,317,372,343,62,299,301,307],[321,316,329,331,120,374,125,401,50,77,82,47,326,325,312,313],[314,315,320,337,353,333,334,338,345,342,352,130,522,143,298,328],[357,354,358,319,360,318,323,369,327,330,336,332,339,346,347,348],[361,376,390,403,412,84,54,373,324,310,157,351,370,375,349,355],[356,359,362,366,527,436,142,437,518,404,418,535,427,119,488,489],[495,500,97,105,53,109,58,90,63,363,367,368,341,344,364,377],[381,121,392,393,529,593,540,116,630,383,395,633,397,567,406,407],[576,416,579,431,578,423,396,408,426,432,649,425,443,455,470,484],[494,512,543,144,551,626,627,641,141,95,72,371,340,129,350,379],[380,391,394,444,448,451,517,595,598,102,628,382,389,388,384,405],[402,410,430,417,419,424,414,415,420,586,599,428,642,441,445,454],[456,462,615,471,472,508,493,509,616,530,589]]
def stop_d_3 : List (List Nat) := [[w39,w5,w0,w128],[w79,w12,w9,w20],[w79,w174,w0,w3],[w148,w5,w0,w128],[w22,w12,w5,w28],[w22,w5,w9,w69],[w22,w5,w8,0xfbbb0000f3330000],[w22,w5,w208,w3],[w63,w5,w0,w69],[w12,w4,w10,0xfdccf100ffccf300],[w12,w10,w28,w20],[w180,w5,w9,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 3 [0xe6b]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 12 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[w46,w5,w4,w0,w128],[w39,w79,w5,w0,w3],[w39,w17,w16,w5,w8],[w39,w12,w5,w0,w69],[w39,w73,w5,w0,w8],[w39,w5,w53,w0,w8],[w39,w5,w75,w0,w8],[w39,w5,w0,w25,w8],[w39,w5,w0,w69],[w177,w63,w5,w0,w3],[w177,w5,w0,w28,w3],[0xaaa0faa00000faa,w5,w0,w69,w3],[w79,0x55005500ffaaffaa,w5,w0,w3],[w79,w12,w4,w9,w1],[w79,w12,w0,w20,w3],[w79,w30,w0,w20,w3],[w79,w5,w9,w20,w3],[w79,w5,w0,0xf100f100f322f322,w3],[w178,w5,w108,w0,w25],[w178,w5,w0,w25,w20],[w38,w149,w11,w10,w1],[w86,w5,w4,w0,0xdfdd0f00ffff0f00],[w86,w5,w4,w0,w128],[w27,w5,w0,0xdddd0000ffff2222,w2],[w27,w149,w11,w10,w2],[w7,w16,w5,w8,w109],[w7,w12,w10,w139,w3],[w7,w5,w56,w139,w3],[w71,w12,w10,w2,w1],[w148,w5,w0,w25,w8],[w148,w5,w0,w8,w3],[w22,w113,w5,w8,w3],[w22,w16,w5,w77,w8],[w22,w16,w5,w8,w78],[w22,w76,w5,w8,w3],[w22,w12,w5,w9,w8],[w22,w12,w10,w8,w3],[w22,w30,w10,w8,w3],[w22,w5,w53,w8,w3],[w22,w5,w75,w8,w3],[w22,w5,w9,w28,w3],[w22,w5,w0,w77,w179],[w22,w5,w0,w69,w3],[w22,w5,w0,w28,w3],[w22,w5,w0,w179,w3],[w22,w5,w56,w8,w3],[w22,w5,w104,w8,w3],[w22,w5,w28,w3],[w63,w16,w5,w8,w3],[w63,w12,w5,w0,w8],[w63,w5,w0,w28,w3],[w63,w5,w10,w8,w3],[w113,0xddddccccffffeeee,w2,w1,w18],[w16,0x77667766ffeeffee,w5,w8,w3],[w16,w5,w136,w8,w3],[w16,w5,w0,w8,w78],[w16,w5,w137,w8,w3],[w16,w5,w28,w20,w3],[0x44445544ccccffee,w5,w0,w8,w3],[0x4444ffeeccccffee,w5,w0,w8,w3],[w12,0x5555ffaaffffffaa,w5,w0,w8],[w12,w5,w0,w28,w20],[w12,w4,w9,w10,w139],[w12,w4,w10,w28,w1],[w12,w9,w10,w8,w20],[w12,w0,w175,w8,w3],[w65,w209,w0,w2,w1],[w65,w0,0xeeee2222cccc0000,w2,w1],[0x77223322ffaa3322,w5,w0,w8,w3],[w50,w64,w10,w1,w3],[w50,w58,w10,w2,w3],[w50,w11,w10,w2,w1],[w180,w5,w9,w2,w1],[w180,w5,w0,w8,w3],[w33,w5,w0,w8,w78],[0x8888ffaa0000ffaa,w5,w0,w8,w3],[w5,w174,w0,w69,w3],[w5,w133,w0,w77,w8],[w5,w9,w0,w69,w20],[w5,w0,w25,w128,w20],[w5,w0,w8,0xfbbb0000f3330000,w20],[w5,w0,w208,w20,w3],[w5,w0,w128,w20,w3],[w5,w10,w28,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 12) (nx := stop_x_3) (decHints stop_P 66 [0xb21f533f90f1180f,0xf121f6b6b21f80f6,0xfa0f6b00f11fd31,0xb6bcc75a0f5cc75b,0xf56b17ddb0f7cc76,0xf10f41f6bb0f6b10,0xf0e000f006b21f10,0xdc0f31fa0fdd1500,0x6b10f33ff]) stop_cfg (stop_l_3) stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 84 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[0x22222222,w27,w5,w0,w11,w2],[w89,w27,w4,w0,0xdddd0000ffffaaaa,w2],[0xffff2222,w27,w4,w0,w11,w2],[w19,w79,w5,w0,w1,w3],[w19,w12,w5,w0,w69,w1],[w19,0x66666666cccccccc,w0,w2,w1,w3],[w19,w73,w5,w0,w8,w1],[w19,w52,w5,w0,w2,w114],[w19,w64,w5,w0,w116,w1],[w19,w58,w5,w0,w116,w2],[w19,w5,w0,w25,w8,w1],[w26,w7,w12,w10,w2,w1],[w170,w7,w12,w10,w2,w1],[w68,w42,w12,w0,w2,w1],[w68,w17,w16,w5,w2,w1],[w68,w73,w5,w0,w2,w1],[w68,w5,w53,w0,w2,w1],[w68,w5,w75,w0,w2,w1],[w68,w5,w0,w25,w2,w1],[w46,w29,w5,w53,w0,w2],[w46,w29,w5,w0,w25,w2],[w46,w5,w4,w53,w0,w8],[w46,w5,w4,w0,w25,w8],[w39,w42,w5,w0,w8,w3],[w39,w17,w16,w5,w2,w1],[w39,w17,w5,w0,w8],[w39,w16,w5,w0,w8,w3],[w39,w12,w5,w0,w8],[w39,w73,w5,w0,w2,w1],[w39,w33,w5,w0,w8,w3],[w39,w5,w53,w0,w2,w1],[w39,w5,w75,w0,w2,w1],[w39,w5,w0,w25,w2,w1],[w39,w5,w0,w10,w8,w3],[w29,w138,w5,w0,w25,w1],[w29,w86,w5,w0,w25,w2],[w29,0x2222ff220000ff00,w5,w0,w2,w3],[w29,w12,w9,w10,w2,w1],[w29,w207,w5,w0,w2,w3],[0x2000f0000000f00,w86,w5,w4,w0,w25],[0x2220aaa02220aaa,w5,w0,w28,w1,w3],[w177,w63,w4,w0,w3,w6],[w177,w4,w0,w28,w3,w6],[0x44404440ccc0ccc,w5,w0,w8,w20,w3],[0xaaa0aaa00000aaa,w5,w0,w69,w1,w3],[w171,w33,w0,w147,w1,w3],[w171,w5,w0,w25,w8,w1],[w171,w5,w0,w172,w1,w3],[w117,w7,w12,w10,w1,w3],[w117,w7,w5,w56,w1,w3],[w117,w12,w4,w9,w10,w1],[w79,w12,w4,w0,w1,w3],[w79,w30,w4,w0,w1,w3],[w79,w5,w4,w9,w1,w3],[w79,w5,w0,w20,w3],[w24,w86,w5,w4,w0,w25],[w24,w7,w12,w10,w1,w3],[w24,w16,w95,w5,w1,w3],[w24,w16,w5,w0,w1,w18],[w24,w16,w5,w35,w1,w3],[w24,w105,w5,w0,w1,w3],[w24,w12,w94,w5,w0,w1],[w24,w12,w4,w9,w10,w1],[w24,w50,w5,w0,w1,w3],[0x1100ffaa3322ffaa,w5,w0,w2,w1,w3],[0x1111000033332222,w65,w0,w2,w1,w18],[w178,w86,w5,w4,w0,w25],[w178,w5,w4,w0,w25,w1],[0x2020e0e02020e0e0,w71,w5,w0,w1,w3],[w138,w7,w5,w0,w25,w1],[w138,w5,w0,w25,w15,w1],[w138,w5,w0,w25,w1,w20],[w38,w7,w16,w5,w11,w1],[w38,w7,w16,w5,w1,w3],[w38,w7,w5,w0,w11,w62],[w38,w7,w5,w0,w1,w18],[w38,w7,w5,w11,w10,w1],[w38,w5,w149,w0,w11,w1],[w38,w5,w0,w11,w1,w18],[w38,w4,w0,w176,w1,w6],[w86,w7,w5,w0,w25,w2],[w86,0x88aa00aaaaaa00aa,w5,w0,w25,w2],[w86,w5,w4,w0,w25,w8],[w86,w5,w108,w0,w25,w2],[w86,w5,w0,w25,w15,w2],[w86,w5,w0,w25,w2,w20],[w27,w7,w16,w5,w11,w2],[w27,w7,w16,w5,w2,w3],[w27,w7,w5,w0,w11,w110],[w27,w7,w5,w0,w2,w18],[w27,w7,w5,w11,w10,w2],[w27,w5,w149,w0,w11,w2],[w27,w5,w0,w11,w2,w18],[w27,w4,w0,0xdddd0000ffff2222,w2,w6],[w27,w4,w0,0xdddd0000ffffaaaa,w2,w6],[w27,w4,w0,w176,w2,w6],[w42,w105,w0,w2,w1,w3],[w42,w12,w0,w8,w20,w3],[w42,w50,w0,w2,w1,w3],[w7,w36,w16,w5,w8,w3],[w7,w16,w5,0xbb00bb0033003300,w8,w3],[w7,w16,w5,w87,w2,w1],[w7,w16,w5,w80,w8,w3],[w7,w16,w5,w11,w8,w1],[w7,w16,w5,w11,w2,w62],[w7,w16,w5,w93,w1,w3],[w7,w16,w5,w8,w1,w18],[w7,w16,w5,w2,w1,w109],[w7,w16,w11,w2,w1,0xffffaaaadddd0000],[w7,w76,w5,w8,w1,w3],[w7,0x4444eeeecccccccc,w10,w2,w1,w3],[w7,0x55550000dddd0000,w11,w10,w2,w1],[w7,w12,w64,w10,w1,w3],[w7,w12,w58,w10,w2,w3],[w7,w12,w9,w10,w2,w1],[w7,w12,w11,w10,w2,w1],[w7,w12,w93,w10,w1,w3],[w7,w12,w56,w10,w2,w1],[w7,w12,w10,w8,w1,w3],[w7,w12,w10,w2,w1,w18],[w7,w12,w10,w2,w114,w3],[w7,w12,w10,w115,w1,w3],[w7,w65,0xa0a0f0f00000d0d0,w0,w1,w18],[w7,w65,0xaa00ff000000dd00,w0,w2,w18],[w7,w65,w10,w2,w1,w18],[w7,w73,w10,w2,w1,w3],[w7,w50,w10,w2,w1,w3],[w7,w205,w92,w0,w1,w3],[w7,w30,w93,w10,w1,w3],[w7,w30,w10,w8,w1,w3],[w7,w5,w0,w11,w111,w1],[w7,w5,w0,w11,w110,w62],[w7,w5,w0,w69,w1,w3],[w7,w5,w0,w115,w114,w3],[w7,w5,w0,w28,w1,w3],[w7,w5,w0,w111,w1,w3],[w7,w5,w0,w110,w62,w3],[w7,w92,w0,w11,w2,w1],[w7,w92,w10,w2,w1,w3],[w7,w53,w10,w2,w1,w3],[0x2222aaaa0000aaaa,w5,w0,w25,w8,w1],[w34,w16,w5,w8,w1,w3],[w34,w12,w5,w0,w8,w1],[w34,w5,w0,w28,w1,w3],[w34,w5,w93,w10,w1,w3],[w34,w5,w10,w8,w1,w3],[w173,w12,w4,w0,w2,w1],[w173,w12,w4,w10,w2,w1],[0x2222eeee0000eeee,w5,w0,w25,w2,w1],[0x2222eeee0000eeee,w5,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 84) (nx := stop_x_4) (decHints stop_P 177 [0xf12f1530e2b251f9,0xdf043f33f104c12,0x91080f2c0dffd0af,0x5180f1550e1c0f00,0xf080fa0f063f053f,0x1e5dd531f111e573,0xfa0fb0f00c4fb0f,0x21f51e1bf0dffd0c,0x10f741f0c0c83f15,0x150c6ca71df6b6b0,0x2b921df93f22fd4f,0x152fd0f42fd0f32f,0x2f1e4f116b162f1e,0xf21f1152f1e132f4,0xf20f50536b050c83,0x8c0ce0f5e0f61f72,0xf72f1550c3a3fa3f,0xf030f30ff4fe0f61,0xaf0df0e6f251f5f4,0x6fc3fb3f90fb3fab,0xfdf0df0c3f4c07ff,0xe0c1d0df7ccc73c3,0xc1001d0df7c7cc72,0x160]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w71,w12,w5,w0,w2,w1],[w71,w5,w10,w2,w1,w3],[w148,w5,w0,w25,w2,w1],[w148,w5,w0,w2,w1,w3],[w57,w102,w5,w0,w1],[w41,w102,w5,w0,w2],[w22,w17,w5,w8,w3],[w22,w113,w5,w2,w1,w3],[w22,w16,w5,w0,w8,w3],[w22,w16,w5,w77,w2,w1],[w22,w16,w5,w8,w3],[w22,w16,w5,w2,w1,w78],[w22,w76,w5,w2,w1,w3],[w22,w12,w5,w9,w2,w1],[w22,w12,w5,w0,w8,w3],[w22,w12,w10,w2,w1,w3],[w22,w33,w5,w0,w8,w3],[w22,w30,w5,w0,w8,w3],[w22,w30,w10,w2,w1,w3],[w22,w5,w133,w0,w8,w3],[w22,w5,w53,w2,w1,w3],[w22,w5,w75,w2,w1,w3],[w22,w5,w9,w0,w8,w3],[w22,w5,w9,w8,w3],[w22,w5,w0,w77,w8],[w22,w5,w0,w77,w8,w3],[w22,w5,w0,w8,w78],[w22,w5,w56,w2,w1,w3],[w22,w5,w104,w2,w1,w3],[w22,w5,w10,w8,w3],[w22,w4,w9,w28,w3,w6],[w22,w4,w0,w77,w179,w6],[w22,w4,w0,w28,w3,w6],[w22,w4,w0,w179,w3,w6],[w22,w4,w28,w3,w6],[w63,w16,w5,w2,w1,w3],[w63,w12,w5,w0,w2,w1],[w63,w5,w9,w0,w8,w3],[w63,w5,w0,w8,w3],[w63,w5,w10,w2,w1,w3],[w63,w4,w0,w28,w3,w6],[w17,w16,w5,w8,w20,w3],[w203,w16,w5,w2,w1,w3],[w49,w16,w5,w2,w1,w18],[w49,w76,w5,w2,w1,w3],[w49,w12,w10,w2,w1,w3],[w49,w52,w5,w2,w1,w3],[w49,w30,w10,w2,w1,w3],[w83,0x8888222288882222,w5,w0,w2,w1],[w200,w4,w0,w28,w6],[0x4400ffaacc88ffaa,w5,w0,w2,w1,w3],[w113,w65,w0,w2,w1,w18],[w113,w5,w0,w8,w20,w3],[w16,w65,w0,w2,w1,w18],[w16,w95,w5,w11,w2,w1],[w16,w95,w5,w8,w1,w3],[w16,w95,w5,w2,w1,w18],[w16,0x77667766ffeeffee,w5,w2,w1,w3],[w16,w50,w5,w2,w1,w3],[w16,0x77776666ffffeeee,w5,w2,w1,w3],[w16,w55,w5,w8,w1,w3],[w16,w5,w4,w28,w1,w3],[w16,w5,w133,w0,w8,w3],[w16,w5,w136,w2,w1,w3],[w16,w5,w9,w8,w20,w3],[w16,w5,w9,w2,w1,w72],[w16,w5,w0,w8,w1,w18],[w16,w5,w0,w2,w1,w78],[w16,w5,w35,w8,w1,w3],[w16,w5,w137,w2,w1,w3],[w16,w5,w11,w2,w1,w18],[0x44445544ccccffee,w5,w0,w2,w1,w3],[0x44446666cccceeee,w5,w0,w2,w1,w3],[w76,w5,w0,w8,w20,w3],[w76,w5,w0,w2,w1,w72],[w76,w5,w35,w2,w1,w3],[0x4444cceecceeccee,w5,w0,w2,w1,w3],[w105,w12,w5,w0,w2,w1],[w105,w5,w0,w8,w1,w3],[w105,w5,w0,w2,w1,w3],[w105,w5,w0,w2,w1,w85],[w105,w0,w10,w2,w1,w3],[0x4444eeeeeeeeeeee,w0,w10,w2,w1,w3],[0x4444ffeeccccffee,w5,w0,w2,w1,w3],[w12,w94,w5,w0,w8,w1],[w12,0x5555eeeeffffeeee,w5,w0,w2,w1],[w12,0x5555ffaaffffffaa,w5,w0,w2,w1],[w12,w50,w10,w2,w1,w3],[w12,w64,w103,w43,w0,w1],[w12,w64,w43,w5,w0,w1],[w12,w58,w103,w43,w0,w2],[w12,w58,w43,w5,w0,w2],[w12,w43,w0,w10,w2,w1],[w12,w5,w4,w0,w28,w1],[w12,w5,w174,w0,w8,w3],[w12,w5,w9,w0,w8,w20],[w12,w5,w0,w69,w20,w3],[w12,w4,w9,w93,w10,w1],[w12,w4,w9,w10,w8,w1],[w12,w4,w54,w10,w2,w1],[w12,w4,w0,w10,w139,w3],[w12,w9,w10,w2,w1,w20],[w12,w0,w175,w2,w1,w3],[w12,w0,w10,w8,w20,w3],[w12,w0,w10,w2,w1,w18],[w12,w35,w10,w2,w1,w3],[w65,w50,w0,w2,w1,w3],[w65,w50,w0,w2,w1,w18],[w65,w33,w0,w2,w1,w18],[w65,w52,w0,w2,w1,w18],[w65,w0,0xddddccccffffeeee,w2,w1,w18],[w65,w0,w10,w2,w1,w18],[w94,w52,w5,w0,w2,w1],[w94,w64,w5,w0,w1],[w94,w58,w5,w0,w2],[w94,w5,w54,w0,w2,w1],[w94,w0,w10,w2,w1,w3],[w204,w64,w5,w4,w0,w1],[w204,w58,w5,w4,w0,w2],[w95,w5,w0,w11,w2,w1],[w95,w5,w0,w2,w1,w18],[0x77223322ffaa3322,w5,w0,w2,w1,w3],[0x77227722ffaaffaa,w5,w0,w8,w3],[w73,w5,w0,w8,w20,w3],[w73,w5,w0,w2,w1,w18],[0x77770022ffff00aa,w5,w0,w2,w1,w3],[w50,w64,w5,w0,w1,w3],[w50,w58,w5,w0,w2,w3],[w50,w5,w0,w11,w2,w1],[w50,w5,w0,w8,w1,w3],[w50,w5,w0,w2,w1,w3],[w50,w5,w0,w2,w1,w18],[w50,w5,w0,w2,w114,w3],[w50,w5,w0,w115,w1,w3],[w50,w5,w10,w2,w1,w3],[w50,w0,w10,w2,w1,w3],[w180,w5,w0,w2,w1,w3],[w33,w5,w4,w0,w8,w109],[w33,w5,w0,w8,w1,w18],[w33,w5,w0,w2,w1,w78],[w33,w0,w8,w147,w20,w3],[w52,w64,w4,w10,w1,w3],[w52,w58,w4,w10,w2,w3],[w52,w5,w0,w8,w20,w3],[w52,w5,w35,w2,w1,w3],[0x8888eeee0000eeee,w5,w0,w2,w1,w3],[w207,w5,w4,w0,w8,w3],[0x8888ffaa0000ffaa,w5,w0,w2,w1,w3],[w30,w4,w0,w10,w139,w3],[w30,w0,w10,w8,w20,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 84) (nx := stop_x_4) (decHints stop_P 371 [0x5543fd3f112f12f0,0xe76b6b2e0221e522,0xfb71f00177182f12,0x1105ffbe3f0e192f,0x7d7d11e3f81f7d7d,0x4f81f17d7df3f71f,0x10afa2fcf0df15f0,0xfb2f71af171f6b6b,0xe6b1abf0f6bb2fa2,0xf6b1140f40f04f11,0x7f0082ff3fab1125,0x1f27f95e76b6b171,0x1177d2f7c2fa2f07,0xf17c7c001e125f70,0x91e07c14f7c199e3,0x3e7f0f6b6b17e2f1,0x127f01f3e781f101,0x40f1ab1191f91f1e,0x2f7101f91f0e1b2f,0xce2f717f7cc14f7c,0xf2afd2f2afcccc7c,0x744f0e034f024f2a,0x91e741f77006b6b1,0x7010e734f024f35f,0x80f6bf2f44f735f,0x37f50536b88cccc0,0x7f071f6b774af3af,0xf2fab1145f05f113,0x6090f24f45fec6b0,0xb0055f663f92f150,0xf3e553f06004fec6,0xc30c307ff6f73,0xf10e5a1f0065f54f,0x2f34f65f6b75f164,0x4f75f31f6ba1f55a,0xf93f6bd4f32bd0f5,0xbf0df0e6f75fcf0d,0xf60e06b32f75fb2f,0x121e520f35b1f03a,0xb0df4b0df1e085f0,0xb0df4b0dfecec004,0x7f0f6f30b0fc4f04,0xe04c3061e0c3f00,0xdff0f502b0af15f,0x4bc4f0085f004b4b,0x6b42f40f4b]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w30,w0,w10,w2,w1,w72],[w30,w0,w10,w2,w1,w18],[w30,w35,w10,w2,w1,w3],[w103,w0,w10,w2,w1,w18],[w5,0xaaaaaaaa0000aaaa,w0,w69,w1,w3],[w5,w149,w0,w11,w2,w62],[w5,w4,w9,w0,w69,w1],[w5,w4,w0,w25,0xdf000f00ff000f00,w1],[w5,w4,w0,w25,0xdfdd0f00ffff0f00,w1],[w5,w4,w0,w25,0xfd00f000ff00f000,w1],[w5,w4,w0,w25,w128,w1],[w5,w4,w0,w56,w139,w3],[w5,w4,w0,w208,w1,w3],[w5,w4,w0,w128,w1,w3],[w5,w4,w10,w28,w1,w3],[w5,0xbbaa332233223322,w0,w2,w1,w3],[w5,w133,w0,w77,w2,w1],[w5,w133,w0,w2,w1,w78],[w5,w53,w0,w8,w20,w3],[w5,w53,w0,w2,w1,w72],[w5,w53,w0,w2,w1,w18],[w5,0xbbbb00aa33330022,w0,w2,w1,w3],[w5,w209,w0,w2,w1,w3],[w5,w209,w0,w2,w1,w18],[w5,w75,w0,w8,w20,w3],[w5,w75,w0,w2,w1,w18],[w5,w206,w0,w2,w1,w18],[w5,w136,w0,w8,w3],[w5,w9,w0,w28,w20,w3],[w5,w9,w10,w8,w20,w3],[w5,w9,w10,w2,w1,w72],[w5,w9,w10,w2,w1,w18],[w5,w0,w137,w8,w3],[w5,w0,w175,w8,w3],[w5,w0,w25,0xddff00aaffff00aa,w2,w1],[w5,w0,w25,w8,w20],[w5,w0,w25,w8,w20,w3],[w5,w0,w25,w2,w1,w72],[w5,w0,0xdddd0088ffff00aa,w2,w1,w3],[w5,w0,w56,w8,w20,w3],[w5,w0,w56,w2,w1,w72],[w5,w0,w56,w2,w1,w18],[w5,w0,0xeeee2222cccc0000,w2,w1,w18],[w5,w0,w104,w8,w20,w3],[w5,w0,w104,w2,w1,w18],[w5,w0,w8,0xf222f222f000f000,w20,w3],[w5,w0,w8,0xf444f444fcccfccc,w20,w3],[w5,w0,w8,w172,w20,w3],[w5,w0,w8,w78],[w5,w0,w69,w20,w3],[w5,w0,w28,w20,w3],[w5,w11,w10,w2,w1,w18],[w4,w92,w0,w25,w2,w1],[w4,w10,w28,w1,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 84) (nx := stop_x_4) (decHints stop_P 139 [0xfcb83f4b64f10c35,0xf4af16b122f72f47,0xf16b057f54f33f5a,0xf00a0ff3f6b06b25,0xf16b1c0f82f6b037,0xccc2f44f4e70e1f2,0xf16b52f35f57f75f,0xe155f163f13b1fb1,0x4b0e1e6f2eec4e50,0xf47f0e1ecec1100,0x3f555af4b4bd3f1e,0x20f016b001f0fd14,0x4b0e6c4b4b6b027f,0xb06fe592f11f0f4b,0xf0e764f1af76b6,0x76b6b45f57fdd2e7,0xf77d2f717f7765f,0xdf0df0e71]) stop_cfg (stop_l_4) stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 354 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[0x22222222,w27,w4,w0,w11,w2,w6],[w89,w38,w7,w4,w0,w11,w1],[w89,w38,w4,w0,w11,w1],[w89,w27,w7,w4,w0,w11,w2],[w89,w27,w4,w0,w11,w2],[w89,w27,w4,w0,w11,w2,w6],[w89,w34,w57,w4,w0,w1,w3],[w89,w34,w41,w4,w0,w2,w3],[w89,w83,w4,w0,w2,w1],[w89,w4,w9,w0,w28,w1,w3],[w89,w4,w0,w28,w1,w3],[w127,w38,w4,w0,w11,w1,w6],[w127,w27,w4,w0,w11,w2,w6],[w127,w16,w5,w0,w2,w1,w3],[w19,w117,w5,w0,w10,w1,w3],[w19,w24,w16,w5,w0,w1,w3],[w19,w24,w12,w5,w0,w1],[w19,w42,w16,w0,w2,w1,w3],[w19,w42,w5,w0,w8,w1,w3],[w19,w16,w12,w5,w0,w2,w1],[w19,w16,w5,w54,w2,w1,w3],[w19,w16,w5,w0,w8,w1,w3],[w19,w16,w5,w0,w2,w1,w85],[w19,w16,w5,w35,w2,w1,w3],[w19,w16,w0,w10,w2,w1,w3],[w19,w76,w5,w0,w2,w1,w3],[w19,w105,w5,w0,w2,w1,w3],[w19,w12,w94,w5,w0,w2,w1],[w19,w12,w52,w5,w0,w2,w1],[w19,w12,w64,w5,w4,w0,w1],[w19,w12,w64,w5,w0,w1],[w19,w12,w58,w5,w4,w0,w2],[w19,w12,w58,w5,w0,w2],[w19,w12,w5,w54,w0,w2,w1],[w19,w12,w5,w0,w35,w2,w1],[w19,w12,w5,w0,w116,w2,w1],[w19,w12,w5,w0,w10,w2,w1],[w19,w12,w5,w0,w8,w1],[w19,w12,w5,w0,w2,w114],[w19,w12,w5,w0,w115,w1],[w19,w12,w4,w0,w10,w2,w1],[w19,w12,w0,w10,w2,w1,w3],[w19,w94,w5,w0,w2,w1],[w19,w73,w5,w0,w2,w1],[w19,w33,w5,w0,w8,w1,w3],[w19,w33,w0,w10,w2,w1,w3],[w19,w52,w5,w0,w2,w1,w3],[w19,w30,w0,w10,w2,w1,w3],[w19,w5,w54,w10,w2,w1,w3],[w19,w5,w0,w25,w2,w1],[w19,w5,w0,w116,w2,w1,w3],[w19,w5,w0,w93,w10,w1,w3],[w19,w5,w0,0xeeee4444cccc4444,w2,w1,w3],[w19,w5,w0,w202,w2,w1,w3],[w19,w5,w0,w10,w8,w1,w3],[w19,w5,w0,w10,w2,w1,w85],[w19,w5,w35,w10,w2,w1,w3],[w19,w112,w0,0xeeeeffffcccccccc,w2,w1,w3],[w26,w42,w12,w4,w0,w2,w1],[w26,w7,w12,w5,w0,w2,w1],[w26,w7,w5,w0,w11,w2,w1],[w26,w7,w5,w10,w2,w1,w3],[w26,w49,w5,w0,w2,w1],[w26,w132,w4,w0,w8,w6],[w26,w12,w64,w5,w4,w0,w1],[w26,w12,w58,w5,w4,w0,w2],[w26,w12,w4,w0,w10,w2,w1],[w26,w5,w4,w75,w0,w2,w1],[w26,w5,w4,w0,w25,w2,w1],[w170,w7,w5,w10,w2,w1,w3],[w170,w12,w4,w0,w10,w2,w1],[w68,w42,w5,w0,w2,w1,w3],[w68,w17,w5,w0,w2,w1],[w68,w16,w5,w0,w2,w1,w3],[w68,w12,w5,w0,w2,w1],[w68,w33,w5,w0,w2,w1,w3],[0xf0f00000f0f0,w5,w4,w53,w0,w2,w1],[0xf0f00000f0f0,w5,w4,w0,w25,w2,w1],[w46,w29,w42,w5,w0,w2,w3],[w46,w29,w33,w5,w0,w2,w3],[w46,w33,w5,w4,w0,w8,w3],[w46,w5,w4,w53,w0,w2,w1],[w46,w5,w4,w0,w25,w2,w1],[w39,w42,w5,w0,w2,w1,w3],[w39,w17,w5,w0,w2,w1],[w39,w17,w4,w0,w8,w6],[w39,w16,w5,w0,w2,w1,w3],[w39,w12,w5,w0,w2,w1],[w39,w33,w5,w0,w2,w1,w3],[w39,w5,w0,w10,w2,w1,w3],[w39,w5,w0,w8,w3],[w167,w17,w4,w0,w8,w6],[w29,w42,w12,w0,w2,w1,w3],[w29,w17,w16,w5,w2,w1,w3],[w29,w113,w5,w0,w2,w1,w3],[w29,w16,w5,w9,w2,w1,w3],[w29,w76,w5,w0,w2,w1,w3],[w29,w12,w58,w5,w0,w2,w3],[w29,w12,w5,w9,w0,w2,w1],[w29,w12,w5,w0,w115,w1,w3],[w29,w12,w0,w10,w2,w1,w3],[w29,w73,w5,w0,w2,w1,w3],[w29,w52,w5,w0,w2,w1,w3],[w29,w30,w0,w10,w2,w1,w3],[w29,w5,w53,w0,w2,w1,w3],[w29,w5,w75,w0,w2,w1,w3],[w29,w5,w9,w10,w2,w1,w3],[w29,w5,w0,w25,w2,w1],[w29,w5,w0,w25,w2,w1,w3],[w29,w5,w0,w56,w2,w1,w3],[w29,w5,w0,w104,w2,w1,w3],[0x2220aaa02220aaa,w4,w0,w28,w1,w3,w6],[0x3330fff00000000,w4,w0,w28,w1,w3,w6],[w171,w33,w5,w0,w8,w1,w3],[w117,w7,w5,w10,w1,w3],[w117,w12,w4,w0,w10,w1,w3],[w117,w30,w4,w0,w10,w1,w3],[w117,w5,w4,w9,w10,w1,w3],[w117,w5,w4,w0,w56,w1,w3],[w79,w5,w4,w0,w1,w3],[w24,w42,w12,w4,w0,w1,w3],[w24,w7,w16,w5,w0,w1,w3],[w24,w7,w16,w5,w1,w3],[w24,w7,w12,w5,w0,w1,w3],[w24,w7,w5,w0,w1,w18],[w24,w17,w16,w5,w4,w1,w3],[w24,w83,w4,w0,w1,w6],[w24,w113,w5,w4,w0,w1,w3],[w24,w16,w5,w4,w9,w1,w3],[w24,w76,w5,w4,w0,w1,w3],[w24,w12,w5,w4,w9,w0,w1],[w24,w12,w4,w0,w10,w1,w3],[w24,w73,w5,w4,w0,w1,w3],[w24,w52,w5,w4,w0,w1,w3],[w24,w30,w4,w0,w10,w1,w3],[w24,w5,w4,w53,w0,w1,w3],[w24,w5,w4,w75,w0,w1,w3],[w24,w5,w4,w0,w25,w1],[w24,w5,w4,w0,w25,w1,w3],[w24,w5,w4,w0,w56,w1,w3],[w24,w5,w4,w0,w104,w1,w3],[0x2020e0e02020e0e0,w71,w4,w0,w1,w3,w6],[w138,w5,w4,w0,w25,w2,w1],[w138,w5,w4,w0,w25,w1],[w38,w7,0x5555555500000000,w0,w11,w1,w6],[w38,w7,w5,w4,w0,w11,w1],[w38,w7,w5,w0,w11,w1],[w38,w7,w5,w0,w11,w1,w3],[w38,w7,w5,w0,w11,w1,w6],[w38,w7,w4,w0,w11,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 772 [0xc33f83b0df6afdb9,0x90df7732e67f2237,0xdf21f2207c390df3,0x90df390df7700390,0xe00b928c0e277f3,0xc776b6b76bcc7cc7,0xdf87f47f1e7cc77c,0xdf51e2b4c03f802,0xc365f053f073f4e,0xdfa0f7af503e50c,0x2df10f5502b2b08a,0xe02df204c03f0d0,0x12df5abab402df,0xb02df095f0197f02,0xdffd032df5053020,0x32df250c5b0df5b0,0xe50e0c22dd0e321,0x32df255b0df5b0df,0x2df550e241f0e022,0x412df035241fdd33,0xe50500e505b0f3e5,0x550c50e2fd1e200,0x6322df552231e230,0x62020922df432df6,0xf2e264e56332df0e,0x55fbfb07a0df4bc0,0xdf0a7fa0f2b2bc0f,0x11df852df2b20052,0x4b10f5e23e12211c,0x2e2b2e131e2b20e1,0xb852df2b355031f5,0x4c69af68af35102,0x1df0e063b1df900f,0x10e091000f6a5f1c,0xe0911e04c4c3e14c,0x912df2532dfbe710,0xb12df2632df0c3,0x12a82df000f22b7f,0xe4f6a5f11c1df006,0xf0fb1dfe4f2221df,0x2f910d0f61f09f0d,0x3f095f1132f3e16,0x100512df032f52f0,0xd0f021df52e0c31,0x7f0b2f342f00a7f0,0xb0252df050f3f0ec,0x3f6183fe0f4b0dff,0xf04f0df0aaf72f0a,0x3e171f0091051fe3,0x3e091055b3f5530f,0x12df1e6bb3f6b0e7,0xd4f30f43f0baf03,0xe52e0c31100612df,0x3f12f00caf5522f0,0xf1005351e15f0dfd,0xd7f2e0de0df0081,0x4f51f81fd3f4e52e,0x3e5b3f6e522f6e5d,0x505308b05e70e910,0x13f08b90f60102df,0x540f1155f4f05560,0x5500540f0f4f0e0c,0xf50962df08bdaf00,0x40ffaf50eafeafe0,0xe4b3e1872df11661,0x72df0511a2f104f1,0x2df08ba3f150531b,0xf877cc5008b150e7,0x1f505d2ffb2b5c2,0x22dfaed50df12ecb,0xf44f321df24f32b4,0xf2e1b0df4b4b452d,0x11df114b134f162d,0xbd0e12b2b0ebd119,0xf0e1f2f1e135f3af,0xfb2b0bd1105f1131,0xb4b45f4b7d7d155f,0x63f700154f31d114,0x4b1012e02e4b02e3,0x3c3c330c1e74b04b,0xf0e4b0090f4b4b05,0x4b93f11ac0dfac0d,0x4b4b093f63f02b,0x2df4b16b06b04b2b,0x4b0e11e4b14b4be5,0x4b14b330c92f0e1,0xb85f88336b016b05,0x267f2d52df20f0e4,0x204fc3f22f6f07f2,0xc7c4b0e7c8c37c32,0x4fb5f8c8c67f25f7,0xf15fa1f7c7cb5f6,0x7f588b1d64f337cf,0xdb36]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w38,w7,w4,w0,w11,w62,w6],[w38,w7,w4,w0,w1,w18,w6],[w38,w5,w4,w0,w11,w1],[w38,w4,w0,w11,w1,w18,w6],[w86,w5,w4,w0,w25,w2],[w86,w5,w4,w0,w25,w2,w1],[w27,w7,0x5555555500000000,w0,w11,w2,w6],[w27,w7,w5,w4,w0,w11,w2],[w27,w7,w5,w0,w11,w2],[w27,w7,w5,w0,w11,w2,w3],[w27,w7,w5,w0,w11,w2,w6],[w27,w7,w4,w0,w11,w2,w6],[w27,w7,w4,w0,w2,w18,w6],[w27,w5,w4,w0,w11,w2],[w27,w4,w0,w11,w2,w18,w6],[w27,w4,w0,w11,w2,w6,0xffffffff22222222],[w27,w4,w0,w11,w2,w6,0xffffffffcccccccc],[w97,w5,w0,w2,w1,w18],[0x2222000022222222,w5,w169,w2,w1,w3],[w42,w12,w4,w0,w8,w1,w3],[w42,w12,w0,w15,w2,w1,w3],[w42,w12,w0,w2,w1,w20,w3],[w42,w5,w0,w8,w20,w3],[w42,w5,w0,w2,w1,w3,w72],[w42,w4,w92,w0,w2,w1,w3],[w7,w71,w5,w0,w2,w1,w3],[w7,w150,w16,w5,w2,w1,w3],[w7,w36,w16,w5,w2,w1,w3],[w7,w17,w16,w5,w2,w1,w3],[w7,w16,w12,w5,w2,w1,w3],[w7,w16,w95,w5,w2,w1,w3],[w7,w16,w5,0xb0b0b0b030303030,w2,w1,w3],[w7,w16,w5,0xbb00bb0033003300,w2,w1,w3],[w7,w16,w5,w53,w2,w1,w3],[w7,w16,w5,w0,w11,w2,w1],[w7,w16,w5,w0,w8,w1,w3],[w7,w16,w5,w0,w2,w1,w18],[w7,w16,w5,w80,w2,w1,w3],[w7,w16,w5,w11,w2,w1],[w7,w16,w5,w11,w2,w1,w3],[w7,w16,w5,w10,w2,w1,w3],[w7,w16,w5,w8,w1,w3],[w7,w16,w5,w2,w1,w3,w18],[w7,w16,w5,w2,w1,w3,0xffff4444ffffcccc],[w7,w16,w5,w2,w1,w3,w85],[w7,w16,w5,w2,w1,w3,w51],[w7,w16,w5,w2,w1,w18],[w7,w16,w10,w2,w1,w3],[w7,w76,w5,w2,w1,w3],[w7,0x55550000dddd0000,w5,w0,w11,w2,w1],[w7,w12,w64,w5,w0,w1,w3],[w7,w12,w58,w5,w0,w2,w3],[w7,w12,w5,w9,w0,w2,w1],[w7,w12,w5,w0,w11,w2,w1],[w7,w12,w5,w0,w8,w1,w3],[w7,w12,w5,w0,w2,w1,w18],[w7,w12,w5,w0,w2,w114,w3],[w7,w12,w5,w0,w115,w1,w3],[w7,w12,w5,w10,w2,w1,w3],[w7,w12,w4,w10,w2,w1,w3],[w7,w12,w0,w10,w2,w1,w3],[w7,w12,w10,w2,w1,w3],[w7,w65,w5,w0,w2,w1,w18],[w7,w65,w0,w2,w1,w18],[w7,w201,w5,w0,w2,w1,w3],[w7,w95,w5,w0,w2,w1,w3],[w7,w95,w5,w2,w1,w3],[w7,w73,w5,w0,w2,w1,w3],[w7,w50,w5,w0,w2,w1,w3],[w7,w33,w5,w0,w8,w1,w3],[w7,w33,w10,w2,w1,w3],[w7,w30,w5,w0,w8,w1,w3],[w7,w30,w0,w10,w2,w1,w3],[w7,w30,w10,w2,w1,w3],[w7,w103,w0,w2,w1,w3],[w7,w103,w0,w2,w1,w18],[w7,w5,w92,w0,w2,w1,w3],[w7,w5,w53,w0,w2,w1,w3],[w7,w5,w75,w0,w2,w1,w3],[w7,w5,w9,w0,w11,w2,w1],[w7,w5,w9,w0,w8,w1,w3],[w7,w5,w9,w0,w2,w1,w18],[w7,w5,w9,w0,w2,w1,w85],[w7,w5,w9,w10,w2,w1,w3],[w7,w5,w168,w2,w1,w3],[w7,w5,w0,w11,w8,w1],[w7,w5,w0,w11,w8,w1,w3],[w7,w5,w0,w11,w2,w1,w18],[w7,w5,w0,w11,w2,w1,0xffffaaaadddd0000],[w7,w5,w0,w11,w2,w1,w85],[w7,w5,w0,w11,w2,w62],[w7,w5,w0,w11,w2,w62,w3],[w7,w5,w0,0xdddd8888dddd0000,w2,w1,w3],[w7,w5,w0,w56,w2,w1,w3],[w7,w5,w0,w104,w2,w1,w3],[w7,w5,w0,w8,w1,w18],[w7,w5,w169,w2,w1,w3],[w7,w5,w35,w2,w1,w3],[w7,w5,w11,w10,w2,w1],[w7,w5,w11,w10,w2,w1,w3],[w7,w5,w93,w10,w1,w3],[w7,w5,w56,w10,w2,w1,w3],[w7,w5,w202,w2,w1,w3],[w7,w5,w10,w8,w1,w3],[w7,w5,w10,w2,w1,w3,w18],[w7,w5,w10,w2,w1,w3,w85],[w7,w5,w10,w2,w1,w18],[w7,w4,w0,w11,w111,w1,w6],[w7,w4,w0,w11,w110,w62,w6],[w7,w4,w0,w28,w1,w3,w6],[w7,w4,w0,w111,w1,w3,w6],[w7,w4,w0,w110,w62,w3,w6],[w7,w92,w0,w2,w1,w3],[w7,w112,w0,w11,w2,w1],[w7,w112,w0,w2,w1,w18],[w7,w135,w0,w11,w2,w1],[w7,w135,w0,w2,w1,w18],[0x2222aaaa0000aaaa,w5,w0,w25,w2,w1],[0x2222aaaa22222222,w5,w168,w2,w1,w3],[w34,w57,w5,w4,w0,w1,w3],[w34,w57,w5,w0,w1,w3],[w34,w41,w5,w4,w0,w2,w3],[w34,w41,w5,w0,w2,w3],[w34,w16,w5,w2,w1,w3],[w34,w12,w5,w0,w2,w1],[w34,w5,w9,w0,w8,w1,w3],[w34,w5,w0,w11,w2,w1],[w34,w5,w0,w10,w2,w1,w3],[w34,w5,w0,w8,w1,w3],[w34,w5,w0,w2,w1,w85],[w34,w5,w0,w2,w60,w3],[w34,w5,w10,w2,w1,w3],[w34,w4,w0,w28,w1,w3,w6],[w173,w5,w4,w0,w2,w1,w3],[w173,w5,w4,w10,w2,w1,w3],[w71,w5,w0,w2,w1,w3],[w71,w5,w0,w2,w1,w3,w6],[w57,w102,w4,w0,w1,w6],[w57,w5,w9,w0,w1,w32],[w36,w33,w5,w4,w0,w8,w3],[w41,w102,w4,w0,w2,w6],[w41,w5,w9,w0,w2,w32],[w22,w17,w5,w2,w1,w3],[w22,w17,w4,w8,w3,w6],[w22,w16,w5,w0,w2,w1,w3],[w22,w16,w5,w2,w1,w3],[w22,w12,w5,w0,w2,w1,w3],[w22,w33,w5,w0,w2,w1,w3],[w22,w30,w5,w0,w2,w1,w3],[w22,w5,w133,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 1116 [0x77330c0df2f0f80c,0x27c7c227c8c228c2,0x7f67f250c64f8332,0xdf282f37f114af5,0x11e2a71df0bf2239,0x5af1a2fe7f4b20f6,0xc7c10e7c907c092f,0xf74fb5f9933f1bf7,0x7c281df3bf2bfb5,0xb033f588bf4f74f0,0x22927700e7cb5f2d,0x5f4f74f8001e27c9,0xe32e63b0df8880f2,0xe64e00e62e011e02,0xf9f0df0f7f2b1e01,0xf7f4f0df0622dfd0,0x1151382df11ecec1,0xa72df10e011772df,0xf7fec1ec1ec1108f,0xb72df051f14b4b11,0x82df0ac3d6c72df0,0x1df4bfab138b990a,0x23f6af1dfab18ff8,0x1df8f1df7dab7d4b,0xdf28fc5fe81df16f,0xb202dfabfb14c2c0,0xf11832df18fab17a,0xd5f0e66f1df6091d,0xf4b4b38f1190f90f,0xd5f4bc1f3bf5bf15,0xdfab0af4b4be11df,0xf1dffb4b84f8d181,0x1c1fe5f7dab7d7d7,0xdab0e7dab0e7dab1,0xd5f0e68f1df6d5f7,0x3b66113b14be5f11,0x3b0e63b3b61e1c5f,0xc4b0b58f4b48f2e6,0xdfe32df991df7c17,0x32df6bf8b1d35ec0,0x1df8bf4f05dc0dff,0xb1058f94f1104cb9,0x142dfd91df7c17c4,0x78f168f7077bf001,0xf00c0df30e080df1,0x88f01442df68bfb5,0xb34b542dff5f8b1d,0x1642df9bff4f88f8,0xf662691f12b0df4b,0x94f0e3b822df742d,0xf23f23f06fabf00f,0xf9bfa5f3bd91df8b,0xfbbf66b91dff5f6b,0xf163f68fe4fcbf24,0xfc22df1e080df178,0xdfb5f00c0df30d0d,0x80dfb22df0b66a1,0xd0df1e03e3080df,0xdf665a1df0dbf30,0x2df0e1601fb0e03f,0x3e63b3b166128f83,0xa8fc32df098ffbfb,0x6babf0058f78fb8f,0x612e617ababebffb,0x48f1006b6b1e1a8f,0xe63b3bfbf3b16f71,0x16f4bd8f23f6c8f2,0x2e6002e64e00e64b,0xb0e00e6061e02e3,0xc62df38b13ba5f2e,0x2df0ab6c5fa62df0,0xe017c17c4b0061f6,0x3f0df0017707e8f0,0xdf3b00b5f00c0df3,0xb0df4b94f3b3b572,0x2e64e00e6391f12,0x7c2e0c80dfc80df0,0xf117c1c1f111e97c,0xb1df0e00e7c17c0c,0xf30d0df607c17071,0xbf11df381df0c4,0xe01e1b52df0038f1,0xf0fda1df1e15bf11,0xb1d2b1df00117c7c,0x3b3b1f72df101008,0x7ebf6b6b113b1cf1,0x71e5f1015111e04e,0x1e65e00e62e700e,0xdf006111e02e60e,0x1df63e1f8f111e3c,0x1e12bf1a1f4b1699,0x1df623f6f8f3c0df,0x3e191f12b0df4bd9,0x114b4bbbfd8f184f,0x3e162e134fcbf3b6,0x1ab1e12b0df2b0df,0xe191f68f16f91f1,0x8bf6f8f091f14b4b,0xf8f1014e623f23f6,0xdbcc71e16a1df616,0xcda1df1d0dfdb0cf,0x1df877cc7e8f877c,0xb2b1df21d0dfdb1b,0x3ba5f3b1df5e00b0,0xebb12e84e00e309f,0x112e86e011e02e32,0xe23e1222e010bbbb,0xe64e00e64b6b1df5,0xc8c1e1d220e8c002,0xf26f3b3b1e277238,0x3b02226f26f0e926,0x2e3b1e21e26f2099,0x64b7b1df0e23b0e6,0x2cf0e04b8b1df8e2,0x2b995e23e1229707,0x7006b6b326f3b21e,0x7b1df19f91e71e07,0x2e62e708b1df779,0xb2e6002e24e0220e,0x4b19f4bab1df1e23,0xf3b1356002cf87cc,0xb0b13cf3b6618a,0x3b1c1df92e0385f0,0x7780eac1e0109af0,0x55338c8c4c1df28c,0x54c1df50e20e52e2,0x12b942dffbab554c,0x500995c1df291e5b,0xc1df50e20e52e21e,0x11fe0df2e04c55,0x4cf0301e15d1df1,0xcf2b001770e17e70,0xcf11302dffb2b2b4,0xfbc1df119f1dffb5,0xd4d1df29f1e19c1d,0x42df7d7dac1df7d7,0xc0c3129f06f0df18,0x6cfdc1dffc1df8b0,0xf0d1df1abb42dfab,0xc1df107f0df1562d,0x7cf111d1df2d1dfc,0x3d1dfab11662df]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w22,w5,w9,w0,w2,w1,w3],[w22,w5,w9,w2,w1,w3],[w22,w5,w0,w77,w2,w1],[w22,w5,w0,w77,w2,w1,w3],[w22,w5,w0,w8,w3],[w22,w5,w0,w2,w1,w78],[w22,w5,w10,w2,w1,w3],[w22,w4,w9,w0,w8,w3,w6],[w22,w4,w9,w8,w3,w6],[w22,w4,w0,w77,w8,w3,w6],[w22,w4,w0,w77,w8,w6],[w22,w4,w0,w8,w78,w6],[w63,w5,w9,w0,w2,w1,w3],[w63,w5,w0,w2,w1,w3],[w63,w4,w9,w0,w8,w3,w6],[w63,w4,w0,w8,w3,w6],[w17,w16,w5,w4,w8,w1,w3],[w17,w16,w5,w15,w2,w1,w3],[w17,w16,w5,w2,w1,w20,w3],[w17,w5,w0,w8,w20,w3],[w17,w5,w0,w2,w1,w18],[w203,w5,w0,w2,w1,w3],[w49,w16,w5,w0,w2,w1,w3],[w49,w16,w5,w2,w1,w3],[w49,w12,w5,w0,w2,w1,w3],[w49,w33,w5,w0,w2,w1,w3],[w49,w30,w5,w0,w2,w1,w3],[w49,w5,w206,w0,w2,w1,w3],[w49,w5,w9,w0,w2,w1],[w49,w5,w9,w0,w2,w1,w3],[w49,w5,w0,w2,w1,w18],[w49,w5,w10,w2,w1,w3],[w132,w4,w9,w0,w8,w6],[0x3333333300000000,w4,w0,w28,w1,w3,w6],[w102,w5,w9,w0,w2,w1],[w102,w5,w0,w2,w1,w3],[w83,0x8888222288882222,w4,w0,w2,w1,w6],[w83,w5,w4,w0,w2,w1],[w83,w5,w4,w0,w2,w1,w6],[w83,w4,0xcccc333300000000,w0,w2,w1,w6],[w83,w4,w0,w8,w1,w6],[w200,w4,w9,w0,w8,w6],[0x3333ffff00000000,w4,w0,w28,w1,w3,w6],[w113,w5,w4,w0,w8,w1,w3],[w113,w5,w0,w2,w1,w20,w3],[w16,w105,w5,w0,w2,w1,w3],[w16,0x44ee44eecceeccee,w5,w0,w2,w1,w3],[w16,w95,w5,w4,w2,w1,w3],[w16,w95,w5,w2,w1,w3],[w16,0x77774444ffffcccc,w5,w4,w2,w1,w3],[w16,w55,w5,w0,w2,w1,w3],[w16,w55,w5,w2,w1,w3],[w16,w5,w4,w9,w8,w1,w3],[w16,w5,w4,w0,w11,w2,w1],[w16,w5,w4,w0,w2,w1,w18],[w16,w5,w4,w35,w2,w1,w3],[w16,w5,w4,w11,w2,w1],[w16,w5,w4,w116,w2,w1,w3],[w16,w5,w133,w0,w2,w1,w3],[w16,w5,w206,w0,w2,w1,w3],[w16,w5,w9,w2,w1,w20,w3],[w16,w5,w9,w2,w1,w32],[w16,w5,w0,w35,w2,w1,w3],[w16,w5,w0,w98,w2,w1,w3],[w16,w5,w0,w8,w20,w3],[w16,w5,w0,w2,w1,w3,w72],[w16,w5,w0,w2,w1,w3,w18],[w16,w5,w0,w2,w1,w18],[w16,w5,w35,w2,w1,w3],[0x44444444cccceeee,w5,w0,w35,w2,w1,w3],[w76,w5,w4,w0,w8,w1,w3],[w76,w5,w0,w2,w1,w20,w3],[w76,w5,w0,w2,w1,w3,w32],[0x4444eeeecccccccc,w4,w0,w10,w2,w1,w3],[w105,w5,w4,w0,w2,w1,w3],[w105,w5,w0,w2,w1,w3],[0x4444eeeeeeeeeeee,w5,w0,w2,w1,w3],[0x5500ffaaffaaffaa,w5,w0,w2,w1,w3],[w12,w94,w5,w4,w0,w2,w1],[w12,w94,w5,w0,w2,w1],[w12,w204,w5,w4,w0,w2,w1],[w12,0x5f550f00ffff0f00,w5,w4,w0,w1,w3],[w12,w50,w5,w0,w2,w1,w3],[w12,w23,w4,w10,w2,w1,w3],[w12,w52,w4,w10,w2,w1,w3],[w12,w64,w5,w0,w15,w1,w3],[w12,w64,w4,w0,w10,w1,w3],[w12,w58,w5,w0,w15,w2,w3],[w12,w58,w5,w0,w2,w20,w3],[w12,w58,w4,w0,w10,w2,w3],[w12,w14,w4,w0,w10,w2,w1],[w12,w103,w43,w0,w2,w1],[w12,w43,w5,w0,w2,w1],[w12,w5,w4,w9,w0,w8,w1],[w12,w5,w4,w54,w0,w2,w1],[w12,w5,w4,w0,w69,w1,w3],[w12,w5,0xaaaaeeee0000eeee,w0,w2,w1,w3],[w12,w5,w174,w0,w2,w1,w3],[w12,w5,w9,w0,w15,w2,w1],[w12,w5,w9,w0,w2,w1,w20],[w12,w5,w0,w35,w2,w1,w3],[w12,w5,w0,w98,w2,w1,w3],[w12,w5,w0,w8,w20,w3],[w12,w5,w0,w2,w1,w18],[w12,w4,w9,w0,w10,w2,w1],[w12,w4,w9,w10,w2,w1],[w12,w4,w0,w93,w10,w1,w3],[w12,w4,w0,w56,w10,w2,w1],[w12,w4,w0,w10,w8,w1,w3],[w12,w4,w0,w10,w2,w114,w3],[w12,w4,w0,w10,w115,w1,w3],[w12,w4,w116,w10,w2,w1,w3],[w12,w0,w10,w2,w1,w20,w3],[w12,w0,w10,w2,w1,w3,w32],[w65,w5,w0,w2,w1,w18],[w65,w0,w2,w1,w18],[w201,w5,w4,w9,w0,w2,w1],[w94,w5,w0,w2,w1,w3],[w84,0x9999999900000000,w0,w2,w1,w3,w6],[w84,w0,w11,w2,w1,w6],[w84,w0,w2,w1,w18,w6],[0x66666666cccccccc,w4,w0,w2,w1,w3],[w95,w5,w0,w2,w1,w3],[0x77227722ffaaffaa,w5,w0,w2,w1,w3],[w73,w5,w4,w0,w8,w1,w3],[w73,w5,w0,w15,w2,w1,w3],[w73,w5,w0,w2,w1,w20,w3],[w73,w4,w0,w10,w2,w1,w3],[w131,w0,w11,w2,w1,w6],[w131,w0,0xdddddddd00000000,w2,w1,w3,w6],[w50,w5,w4,w0,w2,w1,w3],[w50,w5,w0,w2,w1,w3],[0x77772222ffffaaaa,w5,w0,w2,w1,w3],[0x77774444ffffcccc,w5,w4,w0,w2,w1,w3],[w33,w5,w4,w0,w2,w1,w109],[w33,w5,w0,w35,w2,w1,w3],[w33,w5,w0,w98,w2,w1,w3],[w33,w5,w0,w8,w20,w3],[w33,w5,w0,w2,w1,w3,w72],[w33,w5,w0,w2,w1,w3,w18],[w33,w5,w0,w2,w1,w18],[w33,w4,w0,w8,w147,w1,w3],[w33,w4,w0,w2,w147,w1,w3],[w23,w5,w0,w2,w1,w18],[0x8888aaaa00000000,w5,w0,w35,w2,w1,w3],[w55,w5,w0,w8,w1,w3],[w55,w5,w10,w2,w1,w3],[w55,w0,w145,w2,w1,w3],[w52,w64,w5,w4,w0,w1,w3],[w52,w58,w5,w4,w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 1254 [0xdf39f18b0c0c300,0xcd1df93e02f0df1f,0xdf2e0c3dc1df029f,0x2df1e08cf03113e0,0xe99c1df11e01e166,0xc7c9cf0e7c17c8c1,0x1df8b0c0c3191e07,0x6b1ee0df3d1df19d,0xdf013ebc0e00d1df,0x9d1df00682df0ad1,0xf1dd1df10d1df9cf,0x1d1df1ebcac1df5c,0x8cf39f3ebc6cf00,0x2df17cf11e74cf10,0xc1df1014e0c0e1b4,0x3e100ad1df033e0b,0x3e1fc1df2d1df1ab,0xd1df91f91f1bd1df,0xe1df39f0091f91fd,0x3c8cf3c3e95e7170,0x1772e1df7ed1df3c,0xdf19009d1df00701,0x2b100dbdb4e071e1,0xd1dfdb1992b2b9cf,0xb1e02e2b017e7dbf,0xe02e70e2bad1df2,0xdf5e1df126f0c0c3,0x26f30c00ea0dfea0,0xe1df7e1df92e026f,0xe06e1df031049f03,0x771e01736f5e1df4,0x6e1df3c1e91e714f,0x46facf7010e73c3c,0xfe0dfff1df32f03f,0x7ec1e62df130f46f,0xb46f101172df118e,0xe70e14cf111e76b6,0x17e561f62df1b3f4,0xdf110e03e1eaf2e0,0xcfb0e00e10e51ae1,0x1dfbf1dffb4c4c14,0xfabab1e533114cbe,0x5bcf505359f10198,0xdf101c62df1ab6ab,0x14c072df1156fce1,0x34e4c13e0114cab1,0xdf10e50530e01e13,0xbe1df1017e561072,0xf1ab3e10e00e13e5,0x1102e1330e1bcf56,0x811e8000e10e84e0,0x1df50e202e23e122,0x22995c1df52254c,0xdf00f1df5e54e24e,0x2e700b003e2b0f1,0x88711df8812e00e7,0xc0e81f1df88000e9,0xf506b262df6b0883,0xf29fea0df0505366,0xd3b1e6003f97f066,0x103f60645f7f1df8,0xdffc04bacf11603f,0x90fccf90f69f7b1,0x3e602b2b62c0df16,0x90f1e20e62c0df11,0x116690f90f1e290f,0xdf04cab11ef1dfab,0xdf69f3e1df0d1f0,0xe290f21e4c00112c,0x5ecec116162e90f2,0x1df2eab517f482df,0xcf0066fee0dfabef,0x9c0df6c6c1ec1ecd,0xfab5cfabab6c6cab,0xabab6c46f69fac1d,0xfb62df0962df0d4f,0x2df004cae1df102d,0x4c11ab4cc62df0a6,0x2df004c50055330e,0x8f0df8f0df4c4cd6,0xdfbe1df4c5f1df4c,0x2df00661155f202,0x6b001103f03f53f4,0xdf00902df48ffc50,0x902dfcc1df0d562,0x6fce1df22c62df0e,0x3f03f16022c8f7,0x2df012df7af97f2e,0x2e10073fe02dfd0,0xd002e11e00e8decf,0xdf5b0df6006b030,0x50e2032df21e025b,0xdf232df5225132df,0x632df532df65f412,0xdf10c4b70c0c3360,0x2df442dfe32df542,0x1df6623f606f06f3,0x33223fe42dffcf72,0xf3fcf521df58b1d5,0xf058b121df50026b,0x21df5d11df70e5f4,0x662b91df0e42df4,0x12df0812df4b4b3e,0x30065e0606b7f66a,0xb7f00b12df0912df,0x222df1c52df10e06,0xdf0d12df79f8b1df,0xf789f5a52df52322,0x5505300b0f022d,0x1f0e1e12df0e5053,0x11df522df0e19afb,0x2df179fdc1df49fb,0x5922df5053a7f105,0x66f0e08b0c0ccb51,0xdf7022df5f42df11,0xe0df7e12df6e7782,0xe6b77f7f99fececd,0x5e7079f6cf1e0ec0,0xc2e34c114c0022f,0x80df822df660e55e,0x9e28af94fb1f1e00,0x40f522dfb1fb1f26,0xf44f122df1e23cf2,0x2dfbbf52b93f222d,0xf99f68f02b2cbf12,0xdf2f5f02b35f222d,0xf0223f2b29bf3621,0xdf522dffc1df5f0d,0xc00bcf22b099f6f0,0x60e55e0c2e34c114,0x80dff22dfc22df6,0x670df065e55f1df,0x2df3f1df0e0b1f0e,0xe0c2e3d22dfe6fe2,0x1009fe5670df553,0xe2432df00221e11e,0x1e2b0012e84e53,0xb1e1a0f4e1acac11,0x18d001efb3b3bfbf,0xdf0d0d5e0fbfb3b1,0xf0fbfba32dffb5a0,0xf0c0fb32df507a0d,0x2fb32dfcaf042fa7,0x6006012e82a8f2b1,0x78f2e0a22df0b8f6,0x8f742df642df60e0,0x42df4c4c66af1dfb,0x2112003efb1154f1,0x942df2b60fbfb4c2,0xec0e1ab1802df03f,0xfbec5ec582df6c6c,0xecb32df00eca32df,0xbfbececc42dfec11,0xd3ffb4b4b0d1dff,0x32df006d32df0665,0x55330e4c1198f0c,0x2df6611678f00650,0xc42df01f54bebfc2,0xf1e00e65e02e32e6,0x1e0711e6b1103f03,0x2122e7071acf1011,0xfcfec0df33001e12,0xe42dfdc0df00]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w52,w5,w4,w0,w8,w1,w3],[w52,w5,w4,w0,w2,w114,w3],[w52,w5,w4,w0,w115,w1,w3],[w52,w5,w4,w10,w2,w1,w3],[w52,w5,w0,w2,w1,w20,w3],[w52,w5,w0,w2,w1,w3,w32],[0x8888f8f80000f0f0,w5,w4,w0,w2,w1,w3],[w207,w5,w4,w0,w2,w1,w3],[w205,w5,w4,w92,w0,w1,w3],[w205,w4,w92,w0,w1,w3],[w64,w5,w4,w0,w116,w1,w3],[w58,w5,w4,w0,w116,w2,w3],[w30,w5,w0,w35,w2,w1,w3],[w30,w5,w0,w98,w2,w1,w3],[w30,w5,w0,w8,w20,w3],[w30,w5,w0,w2,w1,w72],[w30,w5,w0,w2,w1,w18],[w30,w4,w0,w93,w10,w1,w3],[w30,w4,w0,0xeaeaeaeac0c0c0c0,w2,w1,w3],[w30,w4,w0,0xeeaaeeaacc00cc00,w2,w1,w3],[w30,w4,w0,w10,w8,w1,w3],[w30,w4,w0,w2,w147,w1,w3],[w30,w0,w10,w2,w1,w20,w3],[w30,w0,w10,w2,w1,w3,w32],[w103,w43,w0,w10,w2,w1,w3],[w103,w5,w0,w2,w1,w18],[w103,w0,w2,w1,w18],[w43,w5,w0,w10,w2,w1,w3],[w43,w0,w11,w2,w1,w6],[w5,w4,0xbaba303030303030,w0,w2,w1,w3],[w5,w4,0xbbaa330033003300,w0,w2,w1,w3],[w5,w4,w53,w0,w8,w1,w3],[w5,w4,w75,w0,w8,w1,w3],[w5,w4,w9,w0,w28,w1,w3],[w5,w4,w9,w93,w10,w1,w3],[w5,w4,w9,w10,w8,w1,w3],[w5,w4,w54,w10,w2,w1,w3],[w5,w4,w0,w25,w8,w2,w1],[w5,w4,w0,w25,w8,w1],[w5,w4,w0,w25,w8,w1,w3],[w5,w4,w0,w25,w2,0xffddff00ffffff00],[w5,w4,w0,w25,0xfdfdf0f0fffff0f0,w1],[w5,w4,w0,w93,w56,w1,w3],[w5,w4,w0,w56,w8,w1,w3],[w5,w4,w0,0xeeee4444cccc4444,w2,w1,w3],[w5,w4,w0,w104,w8,w1,w3],[w5,w4,w0,w8,w172,w1,w3],[w5,w4,w0,w2,w172,w1,w3],[w5,w4,w0,w2,0xfaaaf000f000f000,w1,w3],[w5,w4,w0,w69,w1,w3],[w5,w4,w0,w115,w114,w3],[w5,w4,w0,w28,w1,w3],[w5,w4,w0,w28,w1,w3,w6],[w5,w4,w11,w10,w2,w1],[w5,w53,w0,w15,w2,w1,w3],[w5,w53,w0,w2,w1,w20,w3],[w5,w75,w0,w15,w2,w1,w3],[w5,w75,w0,w2,w1,w20,w3],[w5,w136,w0,w2,w1,w3],[w5,w9,w0,w35,w2,w1,w3],[w5,w9,w0,0xccee00aaccee00aa,w2,w1,w3],[w5,w9,w0,w98,w2,w1,w3],[w5,w9,w0,w8,w20,w3],[w5,w9,w0,w2,w1,w72],[w5,w9,w0,w2,w1,w18],[w5,w9,w10,w2,w1,w20,w3],[w5,w9,w10,w2,w1,w32],[w5,w54,w0,w35,w2,w1,w3],[w5,0xccccaaaaccccaaaa,w0,w2,w1,w3],[w5,w0,w35,w8,w1,w3],[w5,w0,w137,w2,w1,w3],[w5,w0,w175,w2,w1,w3],[w5,w0,w11,w2,w1,w18],[w5,w0,w11,w2,w1,w18,w6],[w5,w0,w25,w15,w2,w1],[w5,w0,w25,w15,w2,w1,w3],[w5,w0,w25,w2,w1,w20],[w5,w0,w25,w2,w1,w20,w3],[w5,w0,w25,w2,w1,w32],[w5,w0,0xdddd8888ffffaaaa,w2,w1,w3],[w5,w0,w56,w2,w1,w20,w3],[w5,w0,w56,w2,w1,w32],[w5,w0,w104,w15,w2,w1,w3],[w5,w0,w104,w2,w1,w20,w3],[w5,w0,w10,w8,w20,w3],[w5,w0,w10,w2,w1,w3,w72],[w5,w0,w10,w2,w1,w3,w18],[w5,w0,w10,w2,w1,w18],[w5,w0,w8,w1,w18],[w5,w0,w2,w1,w78],[w5,w35,w10,w2,w1,w3],[w4,w92,w0,w10,w2,w1,w3],[w4,w53,w0,w10,w2,w1,w3],[w4,w136,w0,w8,w3,w6],[w4,w9,w0,w28,w20,w3,w6],[w4,w9,w0,w28,w91,w6],[w4,w0,w137,w8,w3,w6],[w4,w0,w11,w176,w2,w1,w6],[w4,w0,w11,w2,w1,w146],[w4,w0,w11,w2,w1,w126],[w4,w0,w11,w111,w1,w6],[w4,w0,w176,w2,w1,w6],[w4,w0,w8,w78,w6],[w4,w0,0xf888f000f888f000,w1,w3,w6],[w4,w0,w28,w20,w3,w6],[w4,w0,w28,w118,w3,w6],[w4,w0,w28,w3,w91,w6],[w4,w0,w111,w1,w3,w6],[w112,w0,w35,w2,w1,w3],[w112,w0,w2,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 354) (nx := stop_x_5) (decHints stop_P 897 [0x2b00f42df502b00,0xf932df0064b332fd,0x6059f298f0e0f42d,0xf30f0df3252dff3f,0x30f0df31e530e567,0x2ddec0df32e5309f,0xb02df1241fdc0df0,0x1c02df1852df95f1,0x1e7902df11ec008b,0x77ec552df0ec0e6b,0x71d1df0ec0e00e6b,0x6daf060013f6001e,0xf065e54c1161e00e,0xdf16fd8f0e01e6fb,0x7f0df2d1df3af552,0xf056f2432df552df,0x160035952df606b7,0xc6952df6065e54c1,0xdf600670df068e54,0xe5670df6e54c6952,0xe83e035b7f1e109f,0x50dcf6b070b0b002,0xcf750e62df6b083f,0x22dfcc7cc5cca9f2,0xf19f222df1ab1df1,0x22df105f462df1b9,0xefc2b2bcbcb61123,0xf1127f16b1df0e11,0xaf120f062df1e108,0xa72df8a0df04b4b5,0x72f1505362df10f1,0xe21e120e1212b2b,0x4bcb20ecb1e4b0e1,0x1df14bf52df224b2,0x1511d72df6b0182,0x2b0d2f50c9f6b012,0xda0df006030582df,0xbf7789f6b6bda0df,0xf1e7782df77e2f77,0x1e789f77c52df789,0x20e89f88f89f89f2,0x6b6b89f89fdd0df2,0x12df77ccccf462df,0x882df77c2f7e8f7d,0x770edb0df77cc1e7,0xaf2af877cc8b82df,0x11e21e1211220e62,0xf2f1df052f95f01e,0x62fac043fdcf4d1d,0xe62df5d1dfea0df0,0x1ff1df1ea0df171f,0x531e0172df0302e,0x8b0c0ca11df00e5,0x9fec108b0c0ccb09,0x6b6b69fb9f66fecc,0x882df7a9f50079f0,0x116e1df75e1df6e7,0xe710e78cf739f1e7,0xf0102dffaf660093,0x1e01e152e0c300b1,0xe4c572df4c61cf6,0x5110e55e0c5e3b1f,0x7e1df522df1e014e,0xf1210e21b9f2f0df,0xe01e206e12e212b1,0xe509c0df1402df17,0x1baf14e54e0c0e12,0xd7f552e00e1702df,0xb02e1622df2e0d55,0x6d5ff8f11772df1c,0x13e00d0df000b60b,0x74f1e055364f2e3,0xbbb50530b1e0115,0xdf1e18d8d12bbb0b,0x3e10bf107fcbeb1,0x61f18b1d1d3fb1df,0x7f1c3fcb0e10d0d1,0x3e108f1cb2c1df1e,0x3f1a72dfaaf55053,0x1e22e12e22e10e2e,0xf75f0bd1df1106e1,0xcac2e122e121d72d,0xcc9fea0df0cd1dfa,0x2df1811df1ab0e1e,0x1e1fc0df0e199f55,0xdf117711b9fdd1df,0xe1fc0dff2ffc0,0xdf16b6bd72df6b11,0xaf23fdaf81f11fc0,0xffbf133e72df351f,0xf351572df23f822d,0xc4c0e160e133f72d,0x2df11f22df952df4,0x2df2e13311551157,0x2df11ebf0e10108,0xfe50e0ae56e0c2,0xdfe5302df11b42df,0xf103f11ae5682df0,0xf1102e1922df852d,0x2b0e02c5f350b0a5,0x7a9f2e72e2b172df,0x2e82ecced1df36f7,0xb0e0cc2e81f1dfcc,0x87f047f39e6bd7f6,0x2ecc02e81e03e200,0xb02fe03880edb5e8,0xd1e70ffe6b682df6,0xaf882df2af2e73e6,0x2e1df2af0e1df1e2,0x72af2af1af2af2af,0x84e74e87e71ecc0e,0xe0881db0e71edb4e,0x15fe5881184]) stop_cfg (stop_l_5) stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ stop_d_6_3)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 stop_l_6_3)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 560 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w89,w57,w4,w9,w0,w1,w3],[w89,w41,w4,w9,w0,w2,w3],[w127,w7,w5,w0,w2,w1,w3],[w127,w5,w0,w2,w1,w3],[w127,w4,w0,w11,w2,w1,w6],[0x8888aaaaaaaa,w4,w0,w2,w1,w3],[0xaaaa00000000,w7,w5,w0,w2,w1,w3],[w19,w42,w5,w0,w2,w1,w3],[w19,w7,w5,w0,w2,w1,w3],[w19,w17,w5,w0,w2,w1,w3],[w19,w16,w5,w4,w0,w2,w1,w3],[w19,w16,w5,w0,w2,w1,w3],[w19,w12,w5,w4,w0,w2,w1],[w19,w12,w5,w0,w2,w1],[w19,w12,w5,w0,w2,w1,w3],[w19,w66,w4,w0,w2,w1,w6],[w19,w33,w5,w0,w2,w1,w3],[w19,w23,w5,w0,w2,w1,w3],[w19,w30,w5,w0,w2,w1,w3],[w19,w5,w4,w0,w10,w2,w1,w3],[w19,w5,w9,w0,w2,w1,w3],[w19,w5,w54,w0,w2,w1,w3],[w19,w5,w0,w35,w2,w1,w3],[w19,w5,w0,w10,w2,w1,w3],[w19,w5,w0,w8,w1,w3],[w19,w5,w0,w2,w1,w85],[w19,w4,w0,w11,w2,w1,w6],[w19,w112,w0,w2,w1,w3],[w26,w42,w5,w4,w0,w2,w1,w3],[w26,w7,w13,w0,w2,w1,w6],[w26,w7,w5,w0,w2,w1,w3],[w26,w7,w4,w0,w11,w2,w1,w6],[w26,w17,w5,w4,w0,w2,w1],[w26,w17,w4,w0,w8,w1,w6],[w26,w49,w4,w0,w2,w1,w6],[w26,w132,w4,w0,w2,w1,w6],[w26,w12,w5,w4,w0,w2,w1],[w26,w5,w4,w0,w10,w2,w1,w3],[w26,w5,w0,w2,w1,w32],[w26,w4,w0,w11,w2,w1,w6],[w26,w4,w0,w88,w2,w1,w6],[w26,w4,w0,w8,w91,w6],[w26,w4,w0,w2,w70,w6],[w170,w5,w4,w0,w10,w2,w1,w3],[w68,w17,w4,w0,w2,w1,w6],[w68,w5,w0,w2,w1,w3],[0xf0f00000f0f0,w33,w5,w4,w0,w2,w1,w3],[w46,w33,w5,w4,w0,w2,w1,w3],[w39,w17,w4,w0,w2,w1,w6],[w39,w5,w0,w2,w1,w3],[w39,w4,w0,w8,w3,w6],[w167,w17,w4,w0,w2,w1,w6],[w167,w4,w0,w8,w3,w6],[w29,w42,w5,w0,w2,w1,w3],[w29,w17,w5,w0,w2,w1,w3],[w29,w16,w5,w0,w2,w1,w3],[w29,w12,w5,w0,w2,w1,w3],[w29,w33,w5,w0,w2,w1,w3],[w29,w30,w5,w0,w2,w1,w3],[w29,w5,w9,w0,w2,w1,w3],[w29,w5,w0,w10,w2,w1,w3],[w117,w5,w4,w0,w10,w1,w3],[w24,w42,w5,w4,w0,w1,w3],[w24,w16,w5,w4,w0,w1,w3],[w24,w12,w5,w4,w0,w1,w3],[w24,w33,w5,w4,w0,w1,w3],[w24,w30,w5,w4,w0,w1,w3],[0x1111000033330000,w5,w4,w0,w2,w1,w3],[0x11110000ffff0000,w4,w0,w145,w2,w1,w3],[w38,w7,w4,w0,w11,w1,w3,w6],[w38,w7,w4,w0,w11,w1,w6],[w38,w4,w0,w11,w1,w6],[w27,w7,w4,w0,w11,w2,w3,w6],[w27,w7,w4,w0,w11,w2,w6],[w27,w4,w0,w11,w2,w6],[w97,w7,w5,w0,w2,w1,w3],[w97,w5,w4,w0,w2,w1,w3],[w97,w4,w0,w8,w1,w3,w6],[w97,w4,w0,w2,w1,w18,w6],[w42,w16,w4,w0,w2,w1,w3],[w42,w12,w4,w0,w2,w1,w3],[w42,w5,w4,w0,w8,w1,w3],[w42,w5,w0,w15,w2,w1,w3],[w42,w5,w0,w2,w1,w20,w3],[w42,w5,w0,w2,w1,w3,w32],[w7,w71,w4,w0,w2,w1,w3,w6],[w7,w17,w5,w0,w2,w1,w3],[w7,w21,w0,w11,w2,w1,w6],[w7,w21,w0,w2,w1,w18,w6],[w7,w16,w5,w4,w0,w2,w1,w3],[w7,w16,w5,w4,w2,w1,w3],[w7,w16,w5,w0,w2,w1,w3],[w7,w16,w5,w2,w1,w3],[w7,w13,w9,w0,w2,w1,w6],[w7,w13,w0,w11,w2,w1,w6],[w7,w13,w0,w2,w1,w18,w6],[w7,w12,w5,w4,w0,w2,w1,w3],[w7,w12,w5,w0,w2,w1,w3],[w7,w84,w0,w2,w1,w3,w6],[w7,w66,w0,w2,w1,w3,w6],[w7,w131,w0,w2,w1,w3,w6],[w7,w119,w0,w11,w2,w1,w6],[w7,w33,w5,w0,w2,w1,w3],[w7,w23,w5,w0,w2,w1,w3],[w7,w23,w0,w11,w2,w1,w6],[w7,w23,w0,w8,w1,w3,w6],[w7,w23,w0,w2,w1,w3,w18,w6],[w7,w23,w0,w2,w1,w18,w6],[w7,w55,w0,w2,w1,w3,w6],[w7,w30,w5,w0,w2,w1,w3],[w7,w14,w5,w0,w2,w1,w3],[w7,w14,w0,w11,w2,w1,w6],[w7,w14,w0,w8,w1,w3,w6],[w7,w14,w0,w2,w1,w18,w6],[w7,w43,w0,w2,w1,w3,w6],[w7,w43,w0,w2,w1,w18,w6],[w7,w190,w0,w2,w1,w3,w6],[w7,w5,w4,w9,w0,w2,w1,w3],[w7,w5,w4,w0,w11,w2,w1],[w7,w5,w4,w0,w11,w2,w1,w3],[w7,w5,w4,w0,w2,w1,w18],[w7,w5,w4,w10,w2,w1,w3],[w7,w5,w9,w0,w2,w1,w3],[w7,w5,w0,w11,w2,w1],[w7,w5,w0,w11,w2,w1,w3],[w7,w5,w0,w10,w2,w1,w3],[w7,w5,w0,w8,w1,w3],[w7,w5,w0,w2,w1,w3,w18],[w7,w5,w0,w2,w1,w3,w85],[w7,w5,w0,w2,w1,w3,w51],[w7,w5,w0,w2,w1,w18],[w7,w5,w10,w2,w1,w3],[w7,w4,w9,w0,w11,w2,w1,w6],[w7,w4,w9,w0,w8,w1,w3,w6],[w7,w4,w9,w0,w2,w1,w18,w6],[w7,w4,w54,w2,w1,w3,w6],[w7,w4,w0,w11,w8,w1,w3,w6],[w7,w4,w0,w11,w8,w1,w6],[w7,w4,w0,w11,w2,w1,w3,w6],[w7,w4,w0,w11,w2,w1,w18,w6],[w7,w4,w0,w11,w2,w1,w6],[w7,w4,w0,w11,w2,w62,w3,w6],[w7,w4,w0,w11,w2,w62,w6],[w7,w4,w0,w8,w1,w18,w6],[w7,w4,w0,w2,w1,w3,w146],[w7,w4,w0,w2,w1,w3,w126],[w7,w4,w0,w2,w1,w146,w18],[w7,w4,w35,w2,w1,w3,w6],[w7,w112,w0,w2,w1,w3],[w7,w74,w0,w2,w1,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 560) (nx := stop_x_6) (decHints stop_P 3392 [0xf3ac770e33eac22,0xe1dacac338c8c3c,0x390df390df8b8bac,0xac0dfac0dfac33ac,0x90df9770e03eac22,0xac00990fd0390df3,0xf8b8bac0e9d0dfac,0x6ac00ac390df390d,0xc2e01e31122df14e,0xe061015e02e32e61,0x1cae0980df2e01c1,0xdf2e114fe5d0f116,0xb1e01e31153dfd43,0x9b0e0e4f000f32eb,0x6fe002fe3de0b9b,0xe60680df100d1f6,0x3412df3b01022df1,0xe03e64e00e62e02e,0x1c1c0e6020d1f661,0x2e4b86f0e23e12,0x2f0e234f22000e25,0xa4f61e04b61f1e26,0x2e33b01122df17e6,0xe6066e02e32e62e0,0x2e23e12208f20e01,0xa2df05e55e26e5,0xb0e60063bd82df3b,0x1a2df382dfd4f0a,0x2df492df51f2ed9f,0xf30f1eaba3fd0fa9,0x2002500553352286,0x22e0f72f62f230f2,0x60e04a2df042f83f,0xb4b003e0b4b2df1e,0x66c2f6671f0d3f4,0x2df1af22f3e02e36,0x7e5681f604f2e65a,0xf5382f3212f2a2f2,0xb2f2e3f50f3f0543,0x533550055332e0f2,0x2052f0e540f55005,0xe0ab2df0022bc2df,0xc0e32227f244f24,0xe01e214f220e55e,0x4e10e09107e52002,0xd2df0e202096f660,0x2e4bd9f0e21efb6d,0x1f217f22000e2500,0x80df1004be2f1e20,0x32e62e0110e61e0a,0x1c20e01e6016e02e,0x5f23e068f2df0e60,0xcc0df224e52b3f20,0x6f76f002000e2d2f,0xf813df110013df17,0xf20223510600e6c2,0x6e292e0723df033d,0x20e0220e55e0c3e3,0xdf0c50dfc50df1e0,0xe0f23df0980dff23,0xa3f24fd9f286f293,0xf740df0de50081f0,0x23df2e08f2df740d,0x1f63f6e50f23df0f,0x1e004f0d9f286f25,0xf163fd2f1e86fbe5,0xaf3e86f024f1643d,0xfd9f30f201f21e13,0xe214fb2f92fd2f30,0x553332f35535f1,0xf004e0dff2f20025,0x52e0133df2e0480d,0x1ff2fe2f1e01e45e,0xe540f3e56e0c83f6,0xf206fe000fe50e03,0x5cc0df5e5272f292,0x2e3109110e009fe,0x3df5e01e1b4ebb1e,0x3fe588245f2be085,0xf0ac6129cf542df1,0x10e0910155f3b85,0x742df9d1df09e10,0x3f600032dfc02df0,0xb0b2e01e33b3b01,0x53f03b65f73f5e0,0xe0bb2bbb992e010,0xf12e0b72df10073f,0xe03e2b2e1000e120,0xe81e04e81e72df10,0x10e0910334e10e00,0x12e00b0b93f0b8e0,0xe054f03be010e09,0xf1e09b9b0e06a2df,0x11270df3e0202b2d,0x7f0b0be6f1e075f3,0x743df1e053f055f3,0x65f37f22703df19b,0xcde095e0133510b0,0x5270df6e54c114c1,0xf00990e0ee593fce,0xedc2e05e80803d,0x80e00e87e0f43df2,0xe0904fe01e1b1e08,0xce6b754f12fe77b9,0x1e2b1e012fe395e0,0x9b743df1e01e33e0,0xb0f6f07f22176f1,0xb5e10e0910133511,0x590df1e00b0b15f0,0xdfc4fde0980df2e0,0x5f0fae50afc3fc01,0x202f2df0de515fae,0xf2df05ed0dfed0df,0x47f50511df6fb203,0xb7e10e0910a71df,0xf1e0e7f030b0b0bf,0xfde0233df2e07e0d,0x53bf57f381df281d,0xe50bfae5181dfae,0xe0c43df5e0ce52bf,0xfbe6b2bf6b09fe72,0x37e191000fe6be7,0x1bf1bfe77b7e01bf,0xe60108b0e100fe6b,0xe4b1166118cf3e10,0x8f10e0118b110e02,0xe174f66116114bf3,0xfe9f1e08b10064f0,0xe0c6184f1003e1e9,0xa0df16af1018b118,0x8b482dfab3e00e1f,0xab592dfcdcd0eab0,0xe6c6611ab792df2e,0xcab16165bf0077f5,0x6cab6c6c6af87f6,0xbb2df3d3d1e0550,0x18f5091df1177f6e,0x68b0cf7f5e0c0eeb,0xe069d074fe81df6,0x60efb08b663e0b8f,0xe2dffb1e6ed2df6,0xe02e4b6c6c611fb,0x6116f81df0068b56,0xe08b60047f0efb0e,0xdf0e01e69f2df661,0x6e0c7af1161e0bf2,0x6001e6c1f068b06,0xb823df00e1fe1f1e,0x23df4e0923df1e08,0x7fe5f77f6c8f600b,0xbc0df500b8f0ad08,0x1000e10ead5e0c1e,0xb2e1f1ff1f0091e0,0xe161143df2e10108,0x1e81dfc1fbd11ab0,0xe1eb3110c511e5f1,0xb20dfbd1e10148f2,0xdf0e4b114e4b1ffe,0x1dfa5f10e05e1311,0xb2e1f5f4b12e4b3b,0x1c0df2eab115e6c4,0xf0009f1eab4b4b0e,0x4b1c0df1c0df1b1d,0xabdbf9bf0eab14b1,0x2df33a8fd8f42f0e,0x9f0ecd0dfce71d7a,0x4b4b0e72e088f110,0xe04bf5fda1df6b6b,0xcf52f3e05a1df1,0xd0df4b4b11fb4e4b,0xbf004b5006c6c4be,0xefb4bfb4b110e4b7,0x6f114b0e6b9e74b0,0x4be8f6b6b04b1e01,0x1e21e04b04b004b,0xe8b10e31e11c110e,0x23e10e28b1100110,0xbf1ff1f022e00e12,0xb1e08b8b320e34e2,0x30e05e2b0e28b2b2,0x1d3cf1e800faaf23,0x8c8c88dbdb8c7edb,0xedbeb0dfaafeb0df,0xe88c8c8267f67f21,0xf21f8afeb1df19f0,0x3b0df8edb9afab1d,0xe1b88db8c85edb0e,0x7f67f2c1df21edb0,0x7f20edb1e82280f6,0x1edb6e1b2267f6,0xf9c1df1e8e4f6cf2,0x988dbdb15edbbb0d,0xdbeb0df6cfeb0df9,0x8998233ffc1df21e,0x31f5cfac1df29f0e,0xedb98edb3b0df4cf,0x21edb0e1b88db987,0x6e89b0fa0f9dc1df,0x1edb6e1b2280d1df,0xc1e12e4b002e60e0,0x1d1df010e00e6dcd,0xe3a80df3e6116110,0xe02e11e69011e03,0xb9017110e02e82e1,0xe06ecb2e71e02e2,0xf2b002ebb153df01,0x2df3b1001e2b1d1d,0xf4e11e20ecd5e1fc,0x2d01df0e2113b162,0xb21c1c1e20022a6f,0x5d1df3d4d1df3e23,0x3d1df55f2262274f,0xe1170df1fcfc1f5f,0x1171100111ec7f0,0xb2b213df313df10e,0x3d1dffcfc11fc112,0x1f0e139f11c7f0e1,0x8d8d1c7f14b4b116,0x10e02e12ecb1c0e1,0xd18d11633df733df,0x3f4e14d1df8dcd18,0xf2e13ecb0d0d0e1c,0xf933df10e011333d,0xdf0d10d10d11833d,0x7f4e139f1cb115d1,0x210e02e13ecb0e25,0x1211b33df12a33df,0x990a0665e13d10e2,0xe19d1df113dbbbbb,0x11e0e9fe9f1e040,0xb61e02df110a62df,0x31cd1df13b1e14ec,0x80e1dc2df1e102e1,0xf0e12e8332df2b5e,0xe00e12b100e1ec2d,0xfb002b2b432df2b1,0x2b2bb82dfc82df11,0x82df6abab6112b60,0xeab611e82df26e65,0xeab6ab60eab5e4b2,0xb3b0d2df3b102df0,0x892df49f1eabac13,0xb112e1dfd0f992df,0x3b8b008b8b330e3,0xcd56f136f6d02df0,0xb3bad1df4b4b3bcd,0xf3bbcf3bbd1dfaba,0xd1df9bf3e1dfcd1d,0xb6e4b682df202dfe,0x9fae1df65e1dfaba,0xf36f6e1df7e1df65,0x1df4b4b3bf70df56,0xf3b0e1dfabab3bfd,0xb2e4b1e1df3bbe1d,0xd1df6ce1df67daba,0xb7ddbf0e7d46f7dd,0xe1ab7dab7d4b7d4,0x6d2df2e101fe81e0,0x8132dfbb8e8000e1,0x80df010e06ecb14e,0x232dfbb1e04e11e0,0xb2218d2df1001e1,0xd8b1d1d4b4b00620,0xf402df1660bf1df3,0xe04e3d19d2df8a2d,0x1df0db2df07f1df1,0xf1df8b3b113b005f,0xdf0ebc2f1df0eeb9,0x6bcbc3f1df4408f1,0xdf3dccfacfaf1df6,0x1df53f66f0606dd1,0xf02e16ecb5a1df6f,0x3e2bdc2df810ec2d,0x10ebb6e11e2b80e1,0xe17d2df16d2df88e,0x3dfbbbb1e10ebb2,0xdf2e8bb7e8bb9bb8,0xf61efb4eb60df890,0xcdcd2e62e2df1e2d,0x302df0068b002e4b,0x60e04bbaf61d5f16,0x3e605e2df010e00e,0x116110061002e4b0,0x82e012e813e812e9,0x81ebeb0e10e85e18,0x812e02bbb1a1bb80,0xbbb1e2b1bb0bbbb1,0xbaa1e10e24e10e02,0xe60b0b1b6f0e61e2,0x12e60cf2df060e03,0x4b0f1df3b61622df,0xf802df63d68b002e,0xb702df6000e6902d,0x4e64e01e61e00e64,0xbb001e63e03e3100,0xe80e00ebb803dfbb,0x81e0611df2e8bb6,0x2e7007e81e70770,0xe02ebb880bbbb1e,0xe02e30ebb1e0bbbb,0x3e04ebb803df0bb6,0x30ebb00bbbb13fbb,0xebb803df0bb1e02e,0xbbbbb02dfbb1e04,0x60622e07e81e15e,0x1e04e68b1d1d3110,0x6161e93e61002e4b,0x29f119f4b1e12e8c,0x3161606060e01011,0x365e2df3e68b1d1d,0x30e102e69011e02e,0xdf20e1016e67e04e,0x166bf1df610e6123,0x1f2e16161e14ecb0,0xc23df097f4e0e1fe,0x2df3b6e12df695f0,0xeb1e3b66fecf3b31,0xc3b4403b0ebc3b0e,0x13e0df3b3311bcb,0xdc11601df012df10,0x433df1c06f0e962e,0x22df1611e92e4b1c,0x2df66e1df2e1df12,0xc111e4b61f1df681,0x1e11ecb173f195f7,0x2df17c8af2ee60df,0xc512df7c5cf7c1a1,0x14e0dcdce60df0e7,0x322df01433df006f,0xf63d6b01df67e1df,0xf0013b5f1df6912d,0xcf2ee60df173f195,0xb12dfbcbce60df3,0x2df11bcbc9c1df44,0xf17c17c2ee60df61,0xe10b1103e11ef70d,0xf1611343df243df0,0xdf3b3b56f136f1d5,0x2df1e13ecbacf802,0xb311bcbc1165f131,0x9f1e101d12df2e1e,0x3e45ebc0e0baf1ef,0xf00443df079f01bc,0x99f1baf512df612d,0xe43ebc46f3e1df1,0xbc6f1df00702dfbc,0xc100012dfbc0e43e,0x2df0e1cbcbc446eb,0x1d1df011e03e31e,0xdf0dc433df006f0e,0x7f1df006ae1df822,0x97f3d03d0013f06,0xb7e05e3001003b10,0xf3e01912df5e00b0,0xe06ce1df922dfb7,0xe3001003b0ecf03d,0xe01e15e00b0b3e01,0xe0169f006bcf111,0xdf63e1c3e01e31e1,0x1eb5f1e3510e02e2,0x6433dfdc06f511e0,0xe4b59f49f1a22df1,0xdf00b02df6b5f002,0xf1e11ecbff1dfef1,0x30079f0c0df10197,0xf70df1e01e36a1df,0x4b2ef70df6d5f61e,0x1a22df822df1e12e,0xfcd36f222df322df,0x2df691f112e4b56,0xbccfaf1df6922df9,0x1cb94fcbcb422dfc,0xb0df1f6f1522df1e,0xf191f5ed50df99f2,0x1db8c95f0e800191,0xf012df1e877001db,0x70df20017707d22d,0x701df397f1e70dfe,0xebb2e00ebbeb0df0,0x612df1e800171e06,0x2e1db1707e22df,0x3e2bdb111e92edb,0xe2b512df2b0e1881,0xe2d0edb1dbb22df1,0x1df306f1bb0bb08a,0xfe2d2bbbcc1df01c,0x2dbc1df2dfb1df0d,0xdfb12df1e800102d,0xdf1002e1db1df22,0x6e2bdbdbad0dfad,0xe2ba12df2b0e1881,0x4e1dbdb9afc22df3,0x3e2b9017111e01e7,0xb3e71e2b79f2b4e0,0x43df0bb6e02e30eb,0xbbb13fbb1e04ebbe,0x6e02e30ebb2b0e0b,0xb1e04ebbf43df0bb,0xe30ebb00bbbb13fb,0xbbe43df02ebb1e02,0xebbb02dfbb000e,0x3ebb1e03e12b2b0e,0xbb1e2b122df2b1e0,0x2df01e12ecb0e01e,0x132df800953df023,0x84008b8b3388118,0x1e32e42e81003e80,0x300e803e80e082e0,0x3]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w7,w135,w0,w2,w1,w3],[w34,w57,w4,w0,w1,w3,w6],[w34,w41,w4,w0,w2,w3,w6],[w34,w5,w4,w9,w0,w2,w1,w3],[w34,w5,w4,w0,w2,w1,w3],[w34,w5,w9,w0,w2,w1,w3],[w34,w5,w0,w2,w1,w3],[w34,w4,w9,w0,w8,w1,w3,w6],[w34,w4,w0,w11,w2,w1,w6],[w34,w4,w0,w8,w1,w3,w6],[w34,w4,w0,w2,w60,w3,w6],[w71,w4,w0,w2,w1,w3,w6],[w150,w33,w5,w4,w0,w2,w1,w3],[w150,w30,w5,w4,w0,w2,w1,w3],[w57,w5,w4,w9,w0,w1,w3],[w57,w4,w9,w0,w1,w32,w6],[w57,w4,w0,w60,w3,w6],[w36,w33,w5,w4,w0,w2,w1,w3],[w36,w30,w5,w4,w0,w2,w1,w3],[w41,w5,w4,w9,w0,w2,w3],[w41,w4,w9,w0,w2,w32,w6],[w22,w17,w4,w2,w1,w3,w6],[w22,w5,w0,w2,w1,w3],[w22,w4,w9,w0,w2,w1,w3,w6],[w22,w4,w9,w2,w1,w3,w6],[w22,w4,w0,w77,w2,w1,w3,w6],[w22,w4,w0,w77,w2,w1,w6],[w22,w4,w0,w8,w3,w6],[w22,w4,w0,w2,w1,w78,w6],[w63,w4,w9,w0,w2,w1,w3,w6],[w63,w4,w0,w2,w1,w3,w6],[w17,w83,w4,w0,w2,w1,w6],[w17,w16,w5,w4,w0,w2,w1,w3],[w17,w16,w5,w4,w2,w1,w3],[w17,w55,w5,w0,w2,w1,w3],[w17,w43,w0,w2,w1,w3,w6],[w17,w5,w4,w9,w0,w2,w1],[w17,w5,w4,w0,w8,w1,w3],[w17,w5,w4,w10,w2,w1,w3],[w17,w5,w99,w0,w2,w1,w3],[w17,w5,w0,w15,w2,w1,w3],[w17,w5,w0,w2,w1,w20,w3],[w17,w5,w0,w2,w1,w3,w32],[w17,w4,0xbbbbaaaa00000000,w0,w2,w1,w3],[w17,w4,w135,w0,w2,w1,w3],[w17,w4,0xcc88cc88cc88cc88,w2,w1,w3,w6],[w17,w4,w9,w0,w8,w1,w6],[w17,w4,w0,w145,w2,w1,w3],[w17,w4,w0,w8,0xff33ff00ff33ff00,w3,w6],[w17,w4,w0,w8,w20,w3,w6],[w17,w4,w0,w8,w118,w3,w6],[w17,w4,w0,w8,w3,w91,w6],[w17,w4,w0,w2,w1,w199,w3],[w17,w4,w0,w2,w1,w3,w126],[w17,w4,w0,w2,w1,w3,w198],[w17,w4,w0,w2,w1,w18,w6],[w17,w100,w0,w2,w1,w3,w6],[w203,w4,w0,w2,w1,w3,w6],[0x3333222233330000,w5,w4,w0,w2,w1,w3],[w49,w14,w0,w2,w1,w3,w6],[w49,w5,w0,w2,w1,w3],[w49,w4,w9,w0,w2,w1,w3,w6],[w49,w4,w9,w0,w2,w1,w6],[w49,w4,w0,w2,w1,w18,w6],[w132,w4,w9,w0,w2,w1,w3,w6],[w132,w4,w9,w0,w2,w1,w6],[w132,w4,w0,w8,w3,w6],[w102,w4,w9,w0,w2,w1,w6],[w102,w4,w0,w2,w1,w3,w6],[w83,w4,w0,w2,w1,w3,w6],[w83,w4,w0,w2,w1,w51,w6],[w83,w4,w0,w2,w1,w6],[w83,w4,w2,w1,w3,w6],[w200,w4,w9,w0,w2,w1,w6],[w113,w5,w4,w0,w2,w1,w3],[0x44440000cccccccc,w4,w112,w0,w2,w1,w3],[0x44440000ffff0000,w4,w135,w0,w2,w1,w3],[w16,w12,w5,w4,w0,w2,w1,w3],[w16,w23,w5,w4,w2,w1,w3],[w16,w14,w5,w4,w0,w2,w1,w3],[w16,w5,w4,w53,w0,w2,w1,w3],[w16,w5,w4,w9,w2,w1,w3],[w16,w5,w4,w0,w10,w2,w1,w3],[w16,w5,w4,w0,w8,w1,w3],[w16,w5,w4,w0,w2,w1,w3,0xffff4444ffffcccc],[w16,w5,w4,w0,w2,w1,w3,w85],[w16,w5,w4,w0,w2,w1,w3,w51],[w16,w5,w0,w15,w2,w1,w3],[w16,w5,w0,w2,w1,w20,w3],[w16,w5,w0,w2,w1,w3,w32],[w16,w4,w0,w10,w2,w1,w3],[w76,w5,w4,w0,w2,w1,w3],[w13,w43,w0,w2,w1,w6],[w13,w0,w35,w2,w1,w3,w6],[w13,w0,w2,w1,w18,w6],[w12,w23,w5,w4,w0,w2,w1,w3],[w12,w52,w5,w4,w0,w2,w1,w3],[w12,w64,w5,w4,w0,w1,w3],[w12,w58,w5,w4,w0,w2,w3],[w12,w14,w5,w4,w0,w2,w1],[w12,w5,w4,w9,w0,w2,w1],[w12,w5,w4,w0,w116,w2,w1,w3],[w12,w5,w4,w0,w10,w2,w1,w3],[w12,w5,w4,w0,w8,w1,w3],[w12,w5,w4,w0,w2,w114,w3],[w12,w5,w4,w0,w115,w1,w3],[w12,w5,w0,w15,w2,w1,w3],[w12,w5,w0,w2,w1,w20,w3],[w12,w5,w0,w2,w1,w3,w32],[w12,w4,w0,w10,w2,w1,w3],[w201,w5,w4,w0,w2,w1,w3],[w144,w0,w2,w1,w3,w6],[w84,w0,w2,w1,w3,w6],[w66,w5,w4,w0,w2,w1,w3],[w66,w4,w0,w8,w1,w3,w6],[w66,w0,w15,w2,w1,w3,w6],[w73,w5,w4,w0,w2,w1,w3],[w166,w4,w0,w2,w1,w3,w6],[w119,w5,w4,w0,w2,w1,w3],[w119,w4,w0,w8,w1,w3,w6],[w33,w5,w4,w0,w8,w2,w1,w3],[w33,w5,w4,w0,w8,w1,w3],[w33,w5,w4,w0,w2,w1,w3,w51],[w33,w5,w0,w15,w2,w1,w3],[w33,w5,w0,w2,w1,w20,w3],[w33,w5,w0,w2,w1,w3,w32],[w33,w4,w0,w10,w2,w1,w3],[w23,w5,w4,w10,w2,w1,w3],[w23,w4,w0,w11,w2,w1,w6],[w23,w4,w0,w2,w1,w18,w6],[w23,w4,w35,w2,w1,w3,w6],[w55,w5,w4,w0,w2,w1,w3],[w55,w5,w0,w2,w1,w3],[w55,w4,w0,w8,w1,w3,w6],[w55,w0,w15,w2,w1,w3,w6],[w52,w5,w4,w0,w2,w1,w3],[w30,w5,w4,w182,w0,w2,w1,w3],[w30,w5,w4,w31,w0,w2,w1,w3],[w30,w5,w4,w0,w8,w2,w1,w3],[w30,w5,w4,w0,w8,w1,w3],[w30,w5,w0,w15,w2,w1,w3],[w30,w5,w0,w2,w1,w20,w3],[w30,w5,w0,w2,w1,w3,w32],[w30,w4,w0,w10,w2,w1,w3],[w14,w5,w4,w0,w10,w2,w1,w3],[w14,w0,w35,w2,w1,w3,w6],[w103,w43,w0,w2,w1,w3],[w103,w4,w0,w2,w1,w3],[w43,w5,w0,w2,w1,w3],[w43,w0,w8,w1,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 560) (nx := stop_x_6) (decHints stop_P 3269 [0xf01e12ecb0e01ebb,0x88118332df80432d,0xa3e80084008b8b33,0x80e5d1e01e33e44e,0x8c8c20e11f50ea1e,0x81e11f2acac21e1b,0x832df228f28c8c0e,0x11f511f11faa2c0f,0xb09920e11f53ea0e,0xe83e11f23c3c20e1,0xda32df2932df2990,0x8f0e8c002200aa2f,0x5e04e34e6932df02,0x94e02e3604e60e9,0xe20e9003b1e0222e,0xfa4f2a4fa4f32208,0xf26f2098f022832d,0xd32df2003b22a32d,0x4600662ed1f99a4f,0x990226f1e02e4b3b,0x8ff32df2e32df200,0xf002e4bb32df3b27,0xc32df22142df2226,0x200226f003b1ea4f,0x773e05ea4f58fa4f,0x707442dfd32df1e8,0x82ebb1e96e8c0e89,0xb0e8ce32df299008,0xe71e05e70e8990e1,0x4e0881e8a0df0e94,0xdf8a0df58f8a0df,0x2f02f83ea2e708a,0x22b2b20e94e07b7b,0xea1e098f22e01e6d,0x95e02e37b37b1df8,0x990e00e820b0b20e,0xe01099742df842df,0xf21903df112bc6f1,0xe2ac2770e353da0d,0xb2832df228f8b236,0x225ebf58c0c0c3b3,0x33b220ead0e1d255,0xf22e8c7733adad23,0xf8c2ee70df8c8ceb,0xe70df7c0df1b942d,0xa1afe1d1e5be70df,0xdf6fbab1e25e1d5e,0x3df1b42df12b2cd2,0x750111df206021a0,0x6e2ac21ead000ead,0x2a32df2932df8b20,0xf220225fcf593b3b,0x3b220ead0eca0d,0x99fcf22e91e5b002,0xdf1bc42df90e1b00,0x99e70dfe70df6c0,0x2be42df2b003e15e,0x52df100f42df032b,0xcaf9e0df18e0df5,0xdf0b52df017ebc0e,0xf852df952df00543,0x7f052df1c52df1ca,0x52df00452df5ebca,0xdf100fbfdaf7ebc2,0xebca52dfbcbc4e42,0xf1db1d1d3daf200a,0xcfbf3c3e93e0d52d,0xd0df1e04d0df33c3,0x12e0e52df03114,0xdb1d1d31900952df,0x2b5edb004e1f52df,0x92b2b852df2b102e,0x62df0edb1db8c1e,0x2df013e4d6e4dbdb,0xff52df00253df016,0xc90dfde41e2b062d,0x3e4d2ec90dfa52df,0x2df100e52dfd52df,0xec90df5e4d1e2bf4,0xe02e2b9011e07e31,0x3001e2bb52df2b1,0x2df202384e0162df,0x462df111f011f326,0x1e11f1e31e11f5e0,0x62df3c2e04e3c4e0,0xe0562df03103c3c3,0xdf1e1226e2b8ecb3,0xf1e9f0882dfabbd2,0xe2782df22cd1df7c,0xc0df7cf1122f8f62,0x26afdcf5c0df2005,0xb2e20e0a8f662df2,0x12e22e10e21e13ec,0xe0b0e81e07e3110,0x2003302e800333e0,0xe22b2b3e0119900e,0x3df0e11e2001e11,0xe17e2df112e0fc1c,0x6b6b017111e01e70,0xdf0e711771662df1,0x14e22e32e13e7962,0x21210e201e18e2df,0xf02e21102e122e12,0xb2b9011e03e3a80d,0xdf10e00e102e1212,0x980df114e08d1423,0xc0df7cf1011e01e3,0x3df10015f6e03e15,0x623df11ce0c0d152,0xdf2e1301dfdcf101,0xe0962df0300e1e42,0xf119016e52e20bf7,0x2e1001e1221033d,0xe10e21e02e32e23e,0x1e02e32e25e00e21,0xe014e03e81e10e2,0xd2e19900e87e00e1,0xe19e2df112e09e6,0x3e2b0e21e00e31e2,0xe02e2b9014e5c6e0,0x43df11ce70e06e80,0x62df2b0e01e2b019,0x1f42df110e70e2b9,0x3e83e077e7f4e70e,0xe02e2b017b110e0,0x71bf2e0800e11e5c,0xe02e6b7b119017e,0xe06e2b7e30e06e8,0x4e21e07e30e00e1,0x1e07e324e5b221e8,0xe07e3002101e14e2,0xba62df0b04e0b11,0xb11e07e3001e10b,0xe0be8b088108e12e,0xbb62df0b02e0b12,0xe03e20e02e1330b,0x200e26e03e3f1f11,0xb0bae00e102e11e,0xdf1eaf172df15e5b,0x2ecb0e0f62df5e0,0xb9f001c0faf0111e,0xf1572df1f62dfa9f,0x1e41eebd62dfc62d,0x3eebe62df00072df,0x93f0e0a9fb9f3e4,0x30b9f10105e53e41,0x9f2b18e00e5b1d1d,0x331ee70df002b2ba,0xe02e0b11e07e31e1,0x2e1330b0bfaf0b2,0x80e5b1d1d30013e,0x7f0e6d15e6d1e16e,0xd7f8ae5c6e46d6dd,0x7f83e5c02fe41e2b,0xe6b2b2b1054f008d,0x872df297e19e6b10,0xb942df8c0e1b0099,0xe09e399c42df90e1,0x8f20e03e0b995,0xe0de300331e01b1b,0xe81e0be30e0b6e81,0x1e01e0b7e5b0e0b6,0x81e0b5e5b6e10e8,0x86d004e800a72df0,0x1e05ecbd72df0b0b,0xdd0b0b72dfc72df,0x8abf300e72df89ea,0xb5e05e31e2b30b3,0xd12e0de0b0afe01e,0xe6d005e90e5d0df6,0xf0e6d3c3c1b1b991,0xc20e02e20e6df72d,0x20e8b20e31e3b1c1,0x1e3bac0e28b520e0,0xab09fc9f2277f1cf,0x85004e8113d3d82e,0xbab9b9b2e80eab1e,0x80e35eaccd022e0a,0xc0e28b021e08b8b8,0xea6f10020e05ea,0xcc6f3bf82dfcdab2,0xab2e0fdd1df6cab6,0x22cd4e60eab1121e,0x2002abab60eab66,0x23df843df0e6d9f6,0xfd9fab3b20cb0df2,0x1e3b23b0e21e1d,0xe29b1e2ac22003b2,0x87f292dfb32df261,0x82df5e2392df290f,0x1ff1f190f90fd8fa,0xcdcd3b36f9b9b2bf,0x7d0df2eab11c6f6c,0x6c1eab2e6cfcfc0e,0xc0dfb03df00c9f0e,0x6c6c1fc1fc9c0df9,0x46f3e1df0eab6cab,0xeab692dfabab6cab,0x82df6cab6c6c83f0,0xb06cab6c6c662dfa,0xd9fabbe1df23b3b0,0x2200220b0b023b3b,0xe2acab72fce1df,0x123bd0fabbcf120b,0xb333bf1ff1f0e3b1,0x223df003bab008b8,0xdab3bacac18d3b3b,0xbab0af2eab7cf3bc,0xf2eab5e6c0d0d11a,0x1cf8e0dfab092d,0x901df10d10d323df,0xdfa7fab052df0eab,0xc692df6c6cdcf292,0x6f22113bf1eab0e6,0xf2eab20021eab1ec,0xdf1212eafab192d,0xb24c392df24cab6e,0xbd62dfabc62dfaba,0xf1f13b11abd9f1ea,0x13b3b843df3b2e9b,0xe13b1130f4e156f1,0xb0e03b3b2e9b3b02,0x5533522b6fb6f3,0x2e9b3b2acac20025,0x92df0f1df3b63b3b,0xf23bb3fe92df7afd,0xf1e01dfe316fc92d,0x5e670df3e01e670d,0xe05e0b853df0bae0,0xb9e5b953df0b0af,0xb4b061120afe5b1e,0x2df660e3d8b1d1d4,0x22f01df1f2df169a,0xfde2dfae2dfee2df,0xaa2df023d020be2d,0xdf2355222e3212f,0xdf26f2df2ce0dfce,0x7220e9d0e1d22ae2,0xf2e2ca2dfec0df27,0xf220c0c2f1dfba2d,0x222e075f243f2d3,0xdf2be0dfbe0df205,0xca0df22be2df27f2,0xdf21e9d220e9d0e,0xfda2df2e2fa2dfdc,0x6f2e3f271f223f1d,0xdf07e2001e21e0e,0xe06060b2df6602cc,0x2110e29b0e299023,0x2df2e2b1f229901e,0x32df261e2fb2dfeb,0x8f9b2df66f8b2dfc,0xf10cf3b2df1e202b,0x16f2dfcb3b22011d,0xf3d0205c2df7f2df,0x2fe2df1f1f1022a2,0xe9b23fbd1bdcb010,0x39d2b2f0b0af1df0,0x11c9f0e6d0df5e02,0x13df75b2df5ce2df,0x6bfcfc0e71e02e7d,0x70773d1df2c2df6b,0xdf0e706f1df1e0fc,0x3b2df7040f3e7cb2,0x1120e790df4e04e7,0x13dfdd0df22de2df,0x20e9d1d1d2dd0dfe,0xf1df02e23c2df00e,0x324e30e02f3f3e08,0xdee2dfcbcb2e01df,0x289fe13df89f21e9,0xc2df30e2ca0dff4f,0xe318f39f1df32e24,0x3b113b00773282f1,0xe3590df06b2df2e0,0xdf1e08b8b3ba2df2,0x1dfa6f8d8d8b0da2,0x3d0e08d06e0df4d,0xcf1e0f0f6e08b2df,0xf5e0c2e30f2df111,0x7b2df2e08b0cea2d,0xf6c2df0d0d7e0df0,0xdae0df0ae0df5d1d,0x309b2df252df1e00,0x181df7e0cb2df0,0x55e0c2e31f2df112,0x3e27c2df1c00e20e,0xc0df3e0e62df0020,0xf3b0ea6f7c2df2bc,0xf003b3baa2df5c2d,0xfca2df4c2df0743d,0x2df9b9bfa2df3c2d,0xccfacfbf1dfa6f9a,0xfe81df6c2df1ea6f,0x214fc2f7c2df0b2d,0x237ffb2df2eb2df2,0x1c2dfd91df0c2df,0xe0da1df2c2df007f,0x1e32119b0e8d0df4,0x69f0e0110b0b5e0,0x6fe32e0ac2df1e,0x6ecb08fe5b1e0b5e,0xcc2df2b2b18001e1,0x8085e45eeb3e4dea,0xe3a80df110e03e20,0xe104e12100e21e05,0xb6b1017111e0ae71,0x1e31e14e70e1fc6,0xe03e29e18d1011e,0x53353b00296f96f2,0x2df2880df0e25005,0xf302df3d2df1e25d,0x17f2622f81df4d2d,0xe09e37bf2d2df3b2,0xa4f3e65e120b0b15,0x8b021e08b8b324e3,0xe80e085e0603e611,0xe71e0770e8353df0,0xe00e80fc6b6b8110,0x552b13df5f9f2e74,0xdf6fb24e2df50533,0xff9ffc115a0df5a0,0x5fca13df6c6cfcf9,0x2df00fc77fc1efb5,0x11fc170df170df2d,0xbaffb0efc3e2dffc,0xfd2dffbfbb91dffb,0x4bb42dffbe2f0efb,0xbd2df2ba71dffb4b,0xd2dffb0e3b116fb,0x3b8b008b8b333b,0x8d8d1f1ff1f3d2df,0x1fbfbc4f2efb66fb,0xd50055336c6c0d1,0x4d2df000d1d2dffb,0xfcaffbfb0d0d110d,0xf4efbfd2dffb5a0d,0x55335ab211281d,0x22112ad2dffb2e25,0x1efbf62dffb4c2fb,0xfc2df10e3b2b2b66,0x4e1d5f1e15d2df9b,0x1e12211cbcb1101f,0x10e62211f70df3e6,0xe85e163e169a2df6,0x80ebb1e12ebb1006,0xe12ebb5e05ecb12e,0xbbbb5e2dfbb0e00,0xe34e6004ebb2e11e,0x6f7e04ecb2e65e04,0x4b0e0980df0e12e9,0x2df1211e0211e02e,0x2e4bf8f882df18e,0x1e11ecb1e2401df0,0xdf7e2dfa80df1002,0xe02e73e11e05ea80,0xe70e11e7a0df4e71,0x7a0df7e2df7a0df3,0x2b001e12e707a0df,0xb21e09e2df20e03e,0x3b0e03b3b13b0e03,0x250055335221c1c,0xf2e3bfe2dfacac20,0x7f1f2df091df0f2d,0xa0df88fce2df23b2,0xef2df5cbcbda0dfd,0xf2df5115211df602,0xdfda0dfda0df602f,0x103df50533552c13,0xf11fc0e6b0033602,0xfc0e71e02e7c92d,0xe7077fc003df6b6b,0x2df0e70702df0fc1,0xb113b002e701e7af,0xd1e01e32a2df08d3,0x668d1e08d8d76f08,0x5e0cd92df110d7e0,0x203df00d3a2df00d,0xd0e0801df00d0d,0x27e0af2df03452df,0xdf00e25e5e92df11,0xf00203e2303dfbc2,0x9b86f9b5e500072d,0xa6f9bf92df9b3b0e,0x6902df802df676f6,0x3dfc1f203df0e76f,0xbbfdf2df1e2d2f30,0x76f76fe8f003df00,0xb2df76f0100e286f,0xe07e0b3e038b6060,0xe33b6403df60b0b0,0x13f1e01b2df6e01,0xfe01e31e0603dfce,0xf1e000fe9b0b0b05,0xb0b0afe01e3ee013,0xdf61e01cce041e00,0xb2df6e01e33b6703,0xe00efe704fe01e32,0x10fe6b0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w43,w0,w2,w1,w3,w126],[w43,w0,w2,w1,w18,w6],[w5,w4,w92,w0,w2,w1,w3],[w5,w4,w53,w0,w2,w1,w3],[w5,w4,w75,w0,w2,w1,w3],[w5,w4,w9,w0,w10,w2,w1,w3],[w5,w4,w9,w0,w8,w1,w3],[w5,w4,w9,w0,w2,w1,w85],[w5,w4,w9,w0,w2,w1,w51],[w5,w4,w9,w0,w2,w60,w3],[w5,w4,w9,w10,w2,w1,w3],[w5,w4,w54,w0,w2,w1,w3],[w5,w4,w168,w0,w2,w1,w3],[w5,w4,w168,w2,w1,w3],[w5,w4,0xcccc8888cccc0000,w0,w2,w1,w3],[w5,w4,w0,w169,w2,w1,w3],[w5,w4,w0,w35,w2,w1,w3],[w5,w4,w0,w11,w2,w1],[w5,w4,w0,w11,w2,w1,w3],[w5,w4,w0,w25,w2,w1],[w5,w4,w0,w25,w2,w1,w3],[w5,w4,w0,w116,w2,w1,w3],[w5,w4,w0,w93,w10,w1,w3],[w5,w4,w0,w56,w10,w2,w1,w3],[w5,w4,w0,w56,w2,w1,w3],[w5,w4,w0,w104,w2,w1,w3],[w5,w4,w0,w202,w2,w1,w3],[w5,w4,w0,w10,w8,w1,w3],[w5,w4,w0,w10,w2,w1,w3,w85],[w5,w4,w0,w2,w1,0xffff2222ffff0000],[w5,w4,w0,w2,w1,w18],[w5,w4,w169,w2,w1,w3],[w5,w9,w0,w81,w2,w1,w3],[w5,w9,w0,w15,w2,w1,w3],[w5,w9,w0,w2,w1,w20,w3],[w5,w9,w0,w2,w1,w3,w32],[w5,w9,w0,w2,w1,w32],[w5,w0,w35,w2,w1,w3],[w5,w0,w98,w2,w1,w3],[w5,w0,w10,w2,w1,w20,w3],[w5,w0,w10,w2,w1,w3,w32],[w5,w0,w8,w20,w3],[w5,w0,w2,w1,w3,w72],[w5,w0,w2,w1,w3,w18],[w5,w0,w2,w1,w18],[w4,w92,w0,w2,w1,w3],[w4,w112,w0,0xeeeeffffcccccccc,w2,w1,w3],[w4,0xbbbb333300000000,w0,w2,w1,w3],[w4,w136,w0,w2,w1,w3,w6],[w4,w9,w0,w35,w2,w1,w3,w6],[w4,w9,w0,0xccee00aaccee00aa,w2,w1,w3,w6],[w4,w9,w0,w98,w2,w1,w3,w6],[w4,w9,w0,w155,w2,w1,w6],[w4,w9,w0,w88,w2,w1,w6],[w4,w9,w0,0xeeeeaaaa00000000,w2,w1,w3],[w4,w9,w0,w145,w2,w1,w3],[w4,w9,w0,w8,w1,w51,w6],[w4,w9,w0,w8,w20,w3,w6],[w4,w9,w0,w8,w60,w3,w6],[w4,w9,w0,w8,w118,w3,w6],[w4,w9,w0,w8,w3,w91,w6],[w4,w9,w0,w8,w91,w6],[w4,w9,w0,0xf0c0f000f0c0f000,w60,w3,w6],[w4,w9,w0,w2,w1,w199,w3],[w4,w9,w0,w2,w1,w3,w198],[w4,w9,w0,w2,w1,w72,w6],[w4,w9,w0,w2,w1,w18,w6],[w4,w9,w0,w2,w70,w6],[w4,w9,w0,w28,w1,w3,w6],[w4,w54,w0,w35,w2,w1,w3,w6],[w4,w54,w0,w8,w1,w3,w6],[w4,0xccccaaaaccccaaaa,w0,w2,w1,w3,w6],[w4,w0,w35,w8,w1,w3,w6],[w4,w0,w137,w2,w1,w3,w6],[w4,w0,w77,w2,w1,w6],[w4,w0,w11,w88,w2,w1,w6],[w4,w0,w11,w8,w1,w3,w6],[w4,w0,w11,w8,w1,w6],[w4,w0,w11,w2,w1,w18,w6],[w4,w0,w11,w2,w1,w51,w6],[w4,w0,w11,w2,w62,w6],[w4,w0,w8,w1,w3,w126],[w4,w0,w8,w1,w18,w6],[w4,w0,w2,w1,w3,w146],[w4,w0,w2,w1,w3,0xffff777700000000],[w4,w0,w2,w1,w146,w18],[w4,w0,w2,w1,w78,w6],[w4,w0,w28,w1,w3,w6],[w100,w0,w2,w1,w3,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 560) (nx := stop_x_6) (decHints stop_P 2089 [0xe008fe5b9ea0afe3,0x9e5b2e0b603df0be,0x3b2e0b0afe5b1e0b,0xae01e33b9cf743df,0x13b1e0c02df00e0b,0x9e02e38b34f2df21,0x2843df0e20cb0df2,0xf223df00b260201e,0xe25bf323dfd02d,0x3b0e2500553359b0,0xf2a1f21b1dfb03df,0xeaf00e21e1eaf24a,0x3dfe02df423df02e,0x336c6c000e284f52,0xc03df20f2e250055,0xf1eb2df1e3b2b1df,0xfe1f312dfe1ff32d,0x1bd1bdcb542df1e1,0x13dffc6b6b133ad1,0xa82dff03dfc9ffc9,0xd32df2e73b2df770,0x3df1e7012df7758f,0x7d03df51e091e7a2,0x110e71e02e7f13df,0xb0b0093e711e7077,0xecf0142df205e20,0x20e0370df370df1e,0x3b10b0b1e010e03e,0x91e00e3b0ac2df0,0x23e1b72df02e3b1e,0x3b0298f21e06e20,0xdfad0df221e091e,0xead1d1d2db0dfdb,0x2e2b1f21e01000e1,0x8f2622fb2df1e23b,0x1e5fd23dfe1fe1f7,0xe2642df0e2e23df2,0x3df1001cbfe03df3,0x1f20b0b111b0dff0,0xb2df03b013df3b2f,0xe03b1e0a4f3b2e04,0x7e9b0b0b9e05e391,0x2df3b3e0d1f3b2e0,0x1e35e01e33e03b41,0x1e000fe9b0b0b8e0,0x4fe01e3ee0632df,0xb001c21e04e20b0b,0x9b0b0b9e01e33e03,0x1e1022df13e06e,0x35e01e34e0680df1,0x2d82df10b0b7e01e,0xf0e1122df2e1cd11,0xe39e04ecb1e0a80d,0x1123df120edc7e01,0xb332e2e82dfb82df,0xe32df2e9dc4e94b4,0x2e8c1e11e8c00ae9,0x3e9dc1df2e92c1df,0xa4f22e0dc07e202,0xe30e20023e0993e,0x118b021e08b8b32,0xfe9b0edc1e01e30,0xdf121dc1633df110,0xf112ecb532df6a33,0xb185f1214bf1833d,0x4b513df4b21e11ec,0x1413df122cf8b1df,0xf113df4c1df5c1df,0xdc23b1df4b11213d,0x260202dc733df7e2,0xf21238f933df0d1f,0x121012234f26a33d,0x20e8b20e322185f,0xa5f313df118b520e,0x2b15af124b25f4b2,0x2e10102f82df12b,0xcb20e144f1e11c11,0xb0e10109b9b2e13e,0xdf16c0e1411df2b2,0x422df1e10c2dfdf2,0xe1ea0df118b1ecb1,0x20df1e03df1135f1,0x9b151613df3e10eb,0x86f1522df1c2df3b,0xf00e21780df780df,0x2780df21168f613d,0x202d12df780df3e,0xf2148fc33df00b26,0x53350e1010e2d33d,0x11c5f713df115005,0x33df221e3b4a0df2,0x2e4a0df02e12dfe,0x351010e2c8ff33df,0xdf913df1e2500553,0xdf1e13e9b2b2b6b1,0x5f1e10b1100e1622,0x10021e11ecb22110,0xd11ab0e1fc2b2b0e,0x9f1e12c2df003dfb,0xf11bd106b1100e19,0x1bd0e1f2f0e1043d,0xbfbd117711f03df1,0x13df7110011bdbd8,0xdfa6fbd1cbcb1777,0x50e22b192f0b0922,0xee9b0b0b01002023,0x5fe01e3ee01c2e0,0x1e3c82df1160b0b,0x8e31c0e05e2df8e,0x9b0b0b05fe01e3ce,0x1e3ee02d1df2e0ee,0xf02022004e204fe0,0x21e08b8b322e3a4,0x91e01003b3b0118b,0x1f3b8de33df3b3e0,0xb008b2df0acac3be,0xb8b33b2e3742df03,0x1e03b118b03b1e08,0xdf33df0d3e093e01,0xdf292dfd23df1cf0,0xc2e3009b2df00501,0x262df2e00ead5e0,0xfbf0daf0011362df,0x97e0a23df0310e0,0x110e55e0c5e38e20,0x500b9f012e008f02,0xdf4c1e23df12e29e,0x9b80df2e91e8c392,0xfcf2e9ebf2e8c0e0,0x9f6e91e8c9872df9,0x1643df1dd2dfde9a,0x16e2dfa92df492df,0x980dfcdb92df1f1f,0x2df558f2df50051e,0x1723df2e1331e5ab,0x3df10e0112ecb0e0,0xe5133df510e0172,0x1ed2df1e02e980df,0x5e8bcd2e8b592df1,0xb0e0bb2df009f2df,0x8b2ecb00923df7e8,0x10d8b8b44ae8b07e,0x203df1a01df1ab0e,0x3dfc52df3e16c2df,0x8b0e133110c511d2,0x9e0df11001e100e1,0x43df1cb100c33df,0xf1ab0e12381df4e1,0xa6f1a6f7c2df303d,0x72df3e1e23df20e1,0x33df23e133115515,0xe0df11001e10010d,0x3dffd2df186f1e15,0xf41e9c692df39f04,0xb2df00af2df4201d,0x3dfa52df2e41e9cc,0x3e749c4962df00a2,0x143df0e2df42bf44,0xbf2df6e5792df8cf,0x6e5b23df6e53d6e5,0xf1e2df0bfe5b62df,0xdf6e5892df1c243d,0x3d3e5db2df2e5cf2,0xa62df2e5c23df7e5,0xdf2e2df11fe542e5,0x55335992df1c343,0xdf55603df503df50,0x500553359c2df8c2,0x443df5faf55c23df,0xb0b7e02efb0df0e5,0xdf3bee0032df1e00,0xe35f2df33b9cf743,0xf6e106fe01e35e01,0x18b50e12e80e9b45,0xa7e00e10022e1331,0x3fe09eade9b9e0a,0xe01e33e2b623df2b,0xdf00943df031e2b5,0xdf10e5b05b300723,0xd0df08bbd0df0823,0x23df910e5bbd0dfb,0x2e04e18b1d1dcb09,0x1e13e82e09e13e8,0xe08b8b320e33e27e,0xe00e20e01e28b021,0x1e08b8b320e33e2b,0x9e00e20e01e28b02,0xe7004e8e72df3e8,0x3c3ca23df3c8e09,0x6e7453df7a43df70,0xe3c11562df7462df,0x7e52df7d52df1e71,0x2f0e8de093e710e,0xb006e81e3c114e7b,0xe8553df0e8ae02e7,0x2e6d1e3c110e77b0,0xdf0e8de0903e6d00,0xe6b5c081170e8653,0x6fe91e6b0e05e88,0xf97b88b43df880e0,0xe904e7b1e3c9f72d,0xe06e3c7b2e3cd7f0,0x1e3c113e7b2e02f9,0xeadce302e7b006e8,0x10e03e20ead1e01,0xe5b1e01e5bce322e,0xe022e00e20e03e20,0x5b31e0bb23df0b2,0xbce010e0b115b1e,0x1e5b2e31e0bc23df,0xe5b1e0b110e5b1e0,0xe1b0e004fe93e014,0x42df7803fe3c2e8d,0x3dfcccc7ba43df74,0xe7b0e02f3e741fd0,0x8e8082df6b6b0e81,0x23df88b43df81e6d,0xae6b1e001fe70e0f,0xe3033df24e06e6b0,0x3df6bae03e0b5e07,0x1e05e6b0e13e6b13,0xb233df0b2e0ce6b,0x43df031e0b9e5b3e,0xb4e2b4e806fe900c,0xe2bde86e1bedbde1,0x70e8753df5e8ee06,0xec80df8110e71e07,0xc80dfdbdb0996e70,0xdb0e904e808fe91e,0xedb88053df881e2b,0xedb1ec80dfdb0e90,0xe0803df4e081e088,0x993e0433df533df2,0x1e05b5b3aaf2e310,0xbb0b0bbb115b06cf,0xe43df22e01e300,0xe02e34e87e10dcdc,0x2e80e007fe91e2b1,0x23e91e295e1b4e2b,0xe00cfe7990222b2b,0xdf6b04fe010fe6b0,0x12fe6b0e08e6b443,0xfe5b1e0b5e008fe3,0x5b9ea08fe30b0b08,0xb603df0bbe008fe,0x5fe5b5e0b5e5b8e,0x543df0b02fe00b0b,0xf0301e0bbe5b2e0b,0xf7800fe0b6e0253d,0xf0e7991df787d22d,0x23df1e77b77453d,0x3e6d710f6b7f13df,0x1e87b7b6d6d553df,0x2f6b6b772df6b6b,0x6bf6b6b884e7b02f,0xb3e7b6b653df6b6b,0x8fe5b9ea0afe31e6,0x0]) stop_cfg (stop_l_6) stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 389 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w127,w7,w4,w0,w2,w1,w3,w6],[w127,w4,w0,w2,w1,w3,w6],[0x888800008888,w4,w0,w2,w1,w3,w6],[0xaaaa00000000,w5,w4,w0,w2,w1,w3],[w19,w7,w4,w0,w2,w1,w3,w6],[w19,w17,w4,w0,w2,w1,w3,w6],[w19,w13,w0,w2,w1,w3,w6],[w19,w23,w4,w0,w2,w1,w3,w6],[w19,w14,w0,w2,w1,w3,w6],[w19,w5,w4,w0,w2,w1,w3],[w19,w5,w0,w2,w1,w3],[w19,w4,w9,w0,w2,w1,w3,w6],[w19,w4,w54,w0,w2,w1,w3,w6],[w19,w4,w0,w35,w2,w1,w3,w6],[w19,w4,w0,w8,w1,w3,w6],[w26,w153,w4,w0,w2,w1,w6],[w26,w7,w4,w0,w2,w1,w3,w6],[w26,w17,w4,w0,w2,w1,w3,w6],[w26,w17,w4,w0,w2,w1,w6],[w26,w17,w4,w2,w1,w3,w6],[w26,w13,w4,w0,w2,w1,w6],[w26,w43,w0,w2,w1,w3,w6],[w26,w5,w4,w0,w2,w1,w3],[w26,w4,w9,w2,w1,w3,w6],[w26,w4,w0,w8,w1,w3,w6],[w26,w4,w0,w2,w1,w3,w126],[w26,w4,w0,w2,w1,w32,w6],[w26,w4,w0,w2,w1,w51,w6],[w26,w4,w0,w2,w1,w91,w6],[w26,w100,w0,w2,w1,w3,w6],[w68,w4,w0,w2,w1,w3,w6],[w39,w4,w0,w2,w1,w3,w6],[w167,w4,w0,w2,w1,w3,w6],[w29,w17,w4,w0,w2,w1,w3,w6],[w29,w5,w0,w2,w1,w3],[w29,w4,w9,w0,w2,w1,w3,w6],[w154,w17,w4,w0,w2,w1,w3,w6],[w153,w4,w9,w0,w2,w1,w6],[w97,w7,w4,w0,w2,w1,w3,w6],[w97,w4,w0,w2,w1,w3,w6],[w42,w5,w4,w0,w2,w1,w3],[w7,w17,w4,w0,w2,w1,w3,w6],[w7,w21,w0,w2,w1,w3,w6],[w7,w13,w0,w2,w1,w3,w6],[w7,w23,w4,w0,w2,w1,w3,w6],[w7,w23,w0,w2,w1,w3,w6],[w7,w14,w4,w0,w2,w1,w3,w6],[w7,w14,w0,w2,w1,w3,w6],[w7,w5,w4,w0,w2,w1,w3],[w7,w5,w0,w2,w1,w3],[w7,w4,w9,w0,w2,w1,w3,w6],[w7,w4,w0,w11,w2,w1,w3,w6],[w7,w4,w0,w11,w2,w1,w6],[w7,w4,w0,w8,w1,w3,w6],[w7,w4,w0,w2,w1,w3,w18,w6],[w7,w4,w0,w2,w1,w3,w51,w6],[w7,w4,w0,w2,w1,w18,w6],[w34,w4,w9,w0,w2,w1,w3,w6],[w34,w4,w0,w2,w1,w3,w6],[w57,w4,w9,w0,w1,w3,w6],[w41,w4,w9,w0,w2,w3,w6],[w22,w4,w0,w2,w1,w3,w6],[w17,w21,w4,w0,w2,w1,w3,w6],[w17,w23,w4,w0,w2,w1,w3,w6],[w17,w55,w4,w0,w2,w1,w3,w6],[w17,w5,w4,w0,w2,w1,w3],[w17,w4,w99,w0,w2,w1,w3,w6],[w17,w4,w9,w0,w2,w1,w6],[w17,w4,w0,w15,w2,w1,w3,w6],[w17,w4,w0,w8,w1,w3,w6],[w17,w4,w0,w2,w1,0xff33ff00ff33ff00,w3,w6],[w17,w4,w0,w2,w1,w20,w3,w6],[w17,w4,w0,w2,w1,w118,w3,w6],[w17,w4,w0,w2,w1,w3,w32,w6],[w17,w4,w0,w2,w1,w3,w51,w6],[w17,w4,w0,w2,w1,w3,w91,w6],[w17,w4,w2,w1,w3,w51,w6],[w49,w4,w0,w2,w1,w3,w6],[w132,w4,w0,w2,w1,w3,w6],[w16,w5,w4,w0,w2,w1,w3],[w48,w4,w0,w2,w1,w3,w6],[w13,w4,w9,w0,w2,w1,w6],[w12,w5,w4,w0,w2,w1,w3],[w66,w23,w4,w0,w2,w1,w3,w6],[w66,w4,w0,w2,w1,w3,w6],[w119,w4,w0,w2,w1,w3,w6],[w33,w5,w4,w0,w2,w1,w3],[w23,w14,w4,w0,w2,w1,w3,w6],[w23,w5,w4,w0,w2,w1,w3],[w23,w4,w0,w8,w1,w3,w6],[w23,w4,w0,w2,w1,w3,w193,w6],[w23,w4,w0,w2,w1,w3,w51,w6],[w23,w0,w15,w2,w1,w3,w6],[w55,w4,w0,w2,w1,w3,w6],[w67,w4,w0,w2,w1,w3,w6],[w30,w5,w4,w0,w2,w1,w3],[w14,w5,w4,w0,w2,w1,w3],[w14,w4,w0,w8,w1,w3,w6],[w14,w0,w15,w2,w1,w3,w6],[w14,w0,w2,w1,w3,w32,w6],[w43,w4,w0,w2,w1,w3,w6],[w43,w0,w2,w1,w3,w6],[w190,w4,w0,w2,w1,w3,w6],[w5,w4,w9,w0,w2,w1,w3],[w5,w4,w0,w10,w2,w1,w3],[w5,w4,w0,w8,w1,w3],[w5,w4,w0,w2,w1,w3,w85],[w5,w4,w0,w2,w1,w3,w51],[w5,w0,w15,w2,w1,w3],[w5,w0,w2,w1,w20,w3],[w5,w0,w2,w1,w3,w32],[w4,w112,w0,w2,w1,w3],[w4,w74,w0,w2,w1,w3,w6],[w4,w135,w0,w2,w1,w3],[w4,w187,w0,w2,w1,w3,w6],[w4,0xcc44cc44cc44cc44,w0,w2,w1,w3,w6],[w4,0xcc88cc88cc88cc88,w0,w2,w1,w3,w6],[w4,w9,w0,w81,w2,w1,w3,w6],[w4,w9,w0,w15,w2,w1,w3,w6],[w4,w9,w0,w8,w1,w3,w6],[w4,w9,w0,w2,w1,w20,w3,w6],[w4,w9,w0,w2,w1,w60,w3,w6],[w4,w9,w0,w2,w1,w118,w3,w6],[w4,w9,w0,w2,w1,w3,w32,w6],[w4,w9,w0,w2,w1,w3,w51,w6],[w4,w9,w0,w2,w1,w3,w91,w6],[w4,w9,w0,w2,w1,w32,w6],[w4,w9,w0,w2,w1,w51,w6],[w4,w9,w0,w2,w1,w91,w6],[w4,w9,w0,w2,w60,w3,w6],[w4,w9,w2,w1,w3,w51,w6],[w4,w54,w0,w2,w1,w3,w6],[w4,w191,w0,w2,w1,w3,w6],[w4,0xcccccc00cccccc00,w0,w2,w1,w3,w6],[w4,w0,w35,w2,w1,w3,w6],[w4,w0,w98,w2,w1,w3,w6],[w4,w0,w155,w2,w1,w3,w6],[w4,w0,w11,w2,w1,w3,w6],[w4,w0,w11,w2,w1,w6],[w4,w0,w88,w2,w1,w3,w6],[w4,w0,w82,w2,w1,w3,w6],[w4,w0,w59,w2,w1,w3,w6],[w4,w0,w145,w2,w1,w3],[w4,w0,w8,w1,w3,w51,w6],[w4,w0,w8,w20,w3,w6],[w4,w0,w8,w118,w3,w6],[w4,w0,w8,w3,w91,w6],[w4,w0,w2,w1,0xff330000ff330000,w3,w6],[w4,w0,w2,w1,0xff550000ff550000,w3,w6],[w4,w0,w2,w1,0xffaa0000ffaa0000,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 389) (nx := stop_x_7) (decHints stop_P 6104 [0x313cf10bbf001b10,0xe02e34ebb1c2e01e,0xf2b1e04ebbb0f015,0x5b350df2e01e2b80,0xb02fe05e0b1c01fe,0x1e0b9e5b2e0b31f0,0xea760df0e008fe5b,0xb1e01c1c02fe5b3,0xe5b9ea0afe3aa2df,0x1e0d6f00e9b0008f,0x2df1e0572df562df,0x6e05e30e0362df26,0xc0f2e000fe9b0b0b,0x5dbb08fe01e3ee0,0xf100570df001b11e,0x3e02e31b1dfa013c,0xd4f0bb6e02e33ebb,0xbbbbddbb3e04ebb,0x1101b1b402df1b0e,0x1e07e30e0b7e5b88,0x41f20e02e0b0e1b,0x2df2e0331e01b1b0,0xb1afe0d12df00f2,0x8fe5b1e0b9e5b22f,0x1e0aa1e050f11e00,0xbb3e02e3aa0198f1,0xebb42f016e02e33e,0xbbb62fbb002ebb02,0xb10fe0a7f0042e0b,0x8fe5b1e0b9e5b2e0,0xf3e09b0e060f0e00,0x30e0162df0e0662d,0xf6e0f60b0b6e05e,0x62f0e4f6e00e361,0xeeb9e05e30e0dd0e,0x61f1e340df05fe05,0x83f31f0b72df72f0,0x1f52f44000e42e50,0x51e690df00ffd5,0x5d0f32f5b3f561f5,0x541f55a3f5005533,0x4e02e690df0e530f,0x880782df0d92df1b,0x3f26e00e0b096e5b,0xb0e5b1e01e5b6e3a,0x92df4e01b3e0b0e1,0xe0b92df0e0350dfb,0xb8e00e0b096e5b1,0x5e0b9e5b1e0b83f,0xdf0b92df3e0a7f1e,0xb8e00e0b8e5bab92,0x1e0b9e5b5e0b72f0,0xc92df0e0e92df5e0,0xe6b7b001e47e70e0,0x8e6b30f6b05fe08,0x6fe098e010fe6b0e,0xb16e6d0ffe05b5b0,0xbc1dfe7f0be5b2b2,0x1e3aa094f00440e0,0x3aa19fbb00e1c4e0,0xa0df82f071f6e03e,0xaa0df0d3f4e0a1ea,0x100aa0dfaa0df43f,0x8f1df088baf83e0,0x9f4e03e803e1df0e,0x1e07e35f1df200ee,0x1ea1e0be30e0b0e8,0xdfaa1e0b7e5b3e0b,0x1105fea702dffd1,0x2e2b1e02e800110e,0xfe3f7b0df1e05ecb,0x30081f89ea1e7b0d,0xf1b001e2b2e8b0df,0xfe08e1b0dfe3802d,0x900b7f8e0de0b0a,0xbe01afae0c2f01fe,0x70df1e01e3ce0d3f,0xe05e270df3e01e2,0x2eb6f02fe5b3ea4,0xba6e00afe3daf0b,0x852df1e00afe5b2e,0x2e0caf9b1e0382df,0x560df00452df2e04,0xf40f3b0b0b6e08e3,0x1e0b2f6e01e33b12,0x1e31e0f3fce043f,0xe37b7b07fe0e3f6e,0x2e00afe5bbe1b1cf,0xae77b00552df2e04,0xe0f9f6b4e07b2e04,0xe00efe77a2df6b1,0x14f03fe6b781f3e7,0xf2e0ea2df2e09e6b,0xdf00fe5b1ea00da,0xa6e00afe3270df27,0xe097e00afe5b2e0b,0xe0bf3f0b05fe01cd,0x5b1e0b5b04fbe5b2,0x10fe34001fea0cfe,0xe00afe5b2e0ba2e0,0xe012fe37b02fe095,0x301e0b5ba2f4e5b2,0xdf5e09e5b8e014f0,0x90df02fe5b3ea760,0xcfe3ea2df0b02e5,0xe40afe5b2e0ba6e0,0xe5ba0e0350df2e06,0x1f0b04fe02e0b04f,0x1e0be2fae5b2e0b0,0xe0f92df8e00afe5b,0x4fe02e0b04fe5ba0,0x4fae5b2e0b34f0b0,0x5b6e044f0301e0b2,0xe5ba0e07b8e000fe,0xf6e00afe32e0b04f,0xb6e03af0301e0b35,0xb11e08b11e000fe5,0x5c5c050f50f35e11,0xe02e5c2e01e2b4e0,0x2b0e03e2b017b111,0x2e49c43e02e2bf2f,0xe4082dfbe4c72df,0x3e9c92f05f73f45f,0xe9c63f0055f9c0e4,0xc449e9cf2f0053f5,0x1e08b882df3e09c9,0x5d5d30880f8f0ea,0xb0e0792df2e07b7b,0x3c53f3c8e00e3c01,0xe7b1e8c0df7b003c,0xe01e3c110e7b1e01,0x35e15b10e091e010,0x2b4e05c5c050f50f,0x1e2b015e5c2e01e,0xb7b6e90e01e12e80,0xe015fe9a82df4e97,0xe3c6e6d2e3cae1b0,0x2ecb01138f110e0e,0x3ebb16b1dfa5f1e1,0xb1b1064f01e13ecb,0x2bc4f2b18814ebb1,0x60df0e050f1b11e,0xe1b7b10e01b1b15e,0xb1b1b10b1b1b12d0,0xf2b0a1f25e05ecb9,0x81002e8680df680d,0x60df25f82b2b12e,0x2e9b5e680df1e09e,0xdf9b1440df440df,0xb18b9b3139b9b1b2,0x9f01e9b8b10109b9,0xb962dfa62df1e9bb,0xae9b47f3e9b1c9b9,0xcbb4f15af11a71df,0xbf12105f157f112e,0x12f121e12ecbfd60,0xf93f0ec7f4afc7f1,0xe1c7f122c7f4bc7,0x2e16ecb3e04111b,0x3e2b1b1b107f1df,0xdbdb330e138f1144,0xf2b188103e2ba1e1,0x8f0e102e130e2b3b,0xe12ecb0e4032df4b,0x2b181df80281df01,0xfcd4eafb1dfdea1e,0xd5e45eeb3e4dea9a,0x2e15eebe81df11ec,0x77f800e12df087f0,0x570dfbe4a2e41e3d,0x1002e8eb1df3d4e4,0x3d3d188d3f886af8,0xe01e3d5e45eeb3e4,0x10142df02e12ecb0,0xe11eeb002ebb58f8,0x1e16eeb2ebb100a1,0xf0ebbc1fbb11bb18,0xcb4e411b60dfb60d,0x5bf814bfe5f1e12e,0xdf2ea18fdea1e2b,0x9e290df84f8deab6,0x11eb60df2e2b6d18,0x30ebbabbbb3e01b0,0x5ebb1b0bb6e02e,0xe05e33ebb3e04e31,0x60df0ebbc8fbb446,0x94fbbbb00460df4,0x90df0e0a800760df,0x91df082e0df002e8,0xa2ebb991df80e0b,0xdf442e01e3a0880,0xe82e0df002e83e46,0x70df6bf80e460df2,0x4f15e460df1e09e5,0xe49eebc1f19b62eb,0xf00faf0f5f0a1f15,0x1c1c47cfdcf68f8b,0x4b2bf381df19bf16,0x1c1f17af0064002e,0x4dd0e4c8f5e4ceeb,0xe4101cbf1e11eeb4,0x91df2eb4f1e01e33,0x1e4bc1e860df0e40,0xcfc9f0cf09fc4fbc,0xa1df6a1df31f80f1,0x4fda1dfa8f091df5,0xbc1e860df74f1bfb,0xf7fc0fd8f48fbc44,0xfbc44bc0e860dfbc,0xabfbc3bf43f16fdb,0xbc4bc2e860df0ebc,0xb007b7b3382e0aa4,0xb7bf0892df0e8f27,0xbb00ea20b0b21b1,0xcbf6af81188000ea,0xdfba0dfdbfba0df,0xa0e4da0eebaa00ba,0xeba0df114d4da440,0x88f10014d0dfa331,0x1e2d2e08811001df,0xf0c5f1b1b1db00db,0x81edcb0f014a2d,0x1df8bb480bb0a8a8,0xfdc8bf77f81bb199,0x17bf001adcdc6a1d,0xd4d2df6f2e2d171f,0x4d4d15f4407b1df4,0xb2e2d2b1df1edc11,0x58f5bf11edc1db1d,0xd1c4a2df1cc5f991,0x5edcdb11e9db15e2,0xfbb181df0e915bf1,0x890df77f1bb1f81d,0xa1dfdc68fbb0e12e,0xecb171f17bf2edc5,0xf1db07f2e2d5e2b1,0xdb1edc0afdb18b1d,0xe2b2e2d0edb3b1df,0xd3e48e4d1e484f11,0xa2df02cf025f10e4,0x2df3b1df2b1df008,0x84f15ef9f3a2df2a,0xabff9f3e46bfce41,0x8f4d0e43e4d2ef9f,0xe4d44ae4d2e2b008,0x11e04e3e5f1ef9f3,0x4a2df0c5f0e064f0,0xf2e0e5f1e1c1b02d,0x94f0087f1e0b91d,0xe8f1c1c09f1c041e,0xc7e05e300100a100,0xe1c00ab1dfbb01e1,0x15a2df015e06ecb0,0x3e03e2b4113e01b1,0xe2b16f2b041e0bbf,0xe2b3e01e31e10e00,0xdf001142df4bf11,0xc5f5b11e05b15eb3,0xbf15e1c2d4a2df2d,0x2e01e3281df0e014,0xf5fbb87f0e0d91df,0x1e11ecb2e1c0cf1c,0xcfb30df2e2b01e8f,0xf2e1c1e09eb30df2,0xe5daa2e0221e1c8a,0xe1b00e927b007b1,0x9921ea000ea1ed1f,0xd1f5c1df2aaf1b1b,0xc1df5da2e5d00d1f,0xdf11fa0ac1df0aa1,0xa00a0ed1f0e1b2c1,0xa4bb002ea995d29f,0x1f1e011f11f5e5da,0xf1b009901b1b11f1,0xbb0aa5ed1f2d1b5c,0xb900901b2e01e3a0,0x1f4cfd1f4c1dfbb1,0xa11f00a1e5d2ed,0x5d9c1df5d1ed1f1b,0x5d3e7b5ed1f1e09e,0xdfa8b0ea00fe7b5d,0xdf1b1b1e7b3ea1c1,0xfacac6cf20e1bfc1,0xe7b0d1df7b4ea233,0xdf20e7c0df3e1b3,0x7e7b1ea2e1b3eaff,0xe7b02f02f3e7b1e2,0xea2c1dfa8b0ea02f,0x1b4d1df1b1b1e7b3,0x221facac3d1df20e,0xe7bbb0dfbb0df4ea,0xdf20e6c0df3e1b3,0x5e7b1ea2e1b3eaef,0x1b15e401feeb1e2,0x1df00ca2df0cd1df,0xb10a2df1bad1df9d,0xdf02fe49b2b1e3c9,0xe4d2eb90df39fb90,0xb5d1df1009cf8cf7,0xe4dbd1df4d4d41e2,0x32df111eb90df03f,0xcac1011e00e34e15,0xe9f6e06ecb5c0dfa,0x88106e1ce1df200e,0xacac881e18ecb1e0,0xe1a12e81e15ecbbb,0x11b110e01102e135,0xb1b1e13ecb1b1b0e,0xe1b1e17ecb0e96f1,0xe1df2122111e96f1,0xa52df29b0e102e12,0xe1df1a1f19b220f2,0xdf78f2e1df100407,0x8b15e360df001442,0xf560df49f28b11e0,0xe1df16e1df120ee9,0x21e360df1e1df0,0xbf136f111e2fa0df,0xe0f2f046f001e313,0x11ecb041f0ae1df0,0xdf0e3f0e049f21e,0xdf0efa0df5e1dffa,0xf0e13e1b1e02e360,0x1eeaf9011e03e350,0xecb7e1df20e010e0,0xeeaf00be1df26e07,0x143e1b9110e00e10,0x5ecb8e1b93e1ba1b,0xf0e0df2b149f21e1,0xb1159f80dfea0e0d,0x12e01e2b2e9b0dfc,0x113e01b1e1642df1,0xe2b011e01e3350df,0x4e2b36f2b0e03e11,0x50f3005c32b2b10,0x56f200e2f0e01b4e,0xe0125f1000ee9f00,0xdf8e5c001542df10,0x59f81e5c0045c0f1,0x3e71e14e190df17b,0x90df1e05c771f1df,0xe5c1e190df5e1df1,0x859f80e5c2f1df5,0x1dfae5c1e2b081f0,0xe5c3e01e6b4e5c3f,0x11e2b9017b111e04,0x5e5c0f1df5c5c0ee,0xe2b0e00e21e050f0,0xdf113e01b3e17e31,0x6f2b4e01e2b01682,0xd1df1e2bbcf1e2b4,0xc001f1df0300e2b5,0xf0e01b1e050f03e5,0xe9fe9f0066f20024,0x13e03e5c0e09ecb0,0x1e5c3e01e2b017b1,0xe5c2f1df5c5c04e1,0x35f0e01b3e050f05,0x119011e07e31e2b0,0xdf24e00e0b1d92df,0xf28e5b3e102e1ae1,0x5e30e9f0b006f1d,0x11e0be31e0b0ea1e,0x1e0ba9e5b4e0b1b0,0x19011e05c5c117e3,0x31e10ae11e0b7b1,0x50f03e5c003f1df,0x1e240ee1b5e0b3e,0x1feeb09fe0b12fe,0x1c0ff1df01b15e4,0xe0b9b1aef1dfccf0,0x3e4bf1dfce49b2b1,0xb2e0b0dfacf0b0df,0xe0ef1dfccf3e43ee,0x5eeb3e42e2b004f0,0x6fe5c8e41e0b5e4,0x1e0b9b1a102df69f,0x69f7e5c06fe49b2b,0xb2b10a2f0e0102df,0x202df5c5c410e0b2,0x2dfecf1e0b03fe5c,0x6fabcdcdb20dfa1,0x6c0e9b3e950df4ab,0xc1eab1e6c1ec6f6c,0x3b0412df13f3b6c6,0xb0ecd952df012df0,0xf9b9ba12dfecf9b9,0xab6c6cc6fc6f9b47,0x2df9b512df9b6cab,0xdf06fabe02df3bd0,0x6fab74f1bf2bf381,0x2fab812dfabab1ec,0x10f912dfab95fab9,0xc6cc6fc6f3bab00f,0x12df97f3b6cabab6,0xf6c1e1df0e1df3b6,0xc6f6c54f0e6c312d,0x7e0ab6cab6cc6f6c,0x1cee05e33ea760df,0xa3e0582df9b1e01c,0x37e01ea7e006fe3a,0xf4e92d1b3e95e05e,0xbde9992dfbe9b82d,0xb0e0ce96af1e91b1,0x1eb80df1002e8de1,0x1c20e05eb80df3e9,0xef60df0040c22df0,0x2b62df522df13f21,0x8b2742df022df20f,0x2df9d33eb3922df3,0x822df08b29c9d12,0x9b9c9d222df9d004,0x22df622df20e3d0e,0xd332d02dfa71df2d,0x9b0e09b9b9d009d9,0xf7f7afa22df079f0,0x63f0b22df001e30,0xe4f0c22df0322df0,0x9d9d339d0d0f32f,0xd2b2f00422df29d0,0x3009d75f0e9d99f9,0xacac881e1aecb4e0,0xa1e12e81118f11bb,0xe01b1bbe1a11ea0a,0xdf41b1b11e050f10,0x7b10e01b1b15e260,0xf119b1b1b10b3e1b,0xb2e01e3118f1332d,0xf0132df21b42f0e1,0x1e1b1002e80e880d,0xf8880df880df121a,0xdf1e09e260df232d,0xaeb34ea5daa5e880,0xbaa00401ea7b7b1e,0xea9b0ea0b3e1b7b7,0x32df290093e01e33,0xea990df990dfbb06,0xe07ea90df0028f8d,0xfb4f2e9b5e990df1,0x30e9b950df9b9bb4,0xb0e9b00e9b8b0e9b,0xb432df0e9b00e9b8,0x32df9b9bb60df9b9,0xdf6b32dffb6de9be,0xdffbfb2e5a0df091,0x2dffb2fb45ffbc32,0x1df4b4b3b252f6d3,0xdf21d1dffbfb3bcc,0x932df832df23ba32,0xb27f4b2e6f4bfbfb,0x13e0a88fbd2ffb24,0x3e3570dfbbbb1b0,0x4e31005ebb1b016e,0xf4e00ebb02ebb3e0,0xdf4c1f19b13e440d,0x632df65e48eeb860,0xfb60df4132df11e0,0xdf3b1f32df16b60d,0x79f0064002e4be02,0xeb462fde4c1f4400,0x1e33e41003b1e11e,0xe48eed1e484f11e0,0xdf10e0828f80eed3,0xf44004e170df8232,0x3eedbe41eed3e484,0xdf170df12e8ed0e4,0xdf3eed44aeed170,0xe13ea1e05ecb1e17,0xe01e303fe1a1a1b0,0xdf115e05ecb08083,0x31e10e09e1a1a532,0xdf4a11e08083e01e,0x1f2ea332dfaea032,0xb08fe49ea2eeba1f,0x1b1b11ef1f5e45ee,0x5e50f1e0350df141,0x1e01b1b7b11e07b1,0x1642df115e96f1b1,0xb0e01b2e01e3138f,0x6f442df96f78fbb1,0x6f001b1e11ecb2e9,0x9e50f542df50f2e9,0x9eeba6e45e96f1e0,0xb0ea1b10e00ea5e4,0xfeeb0ea2e49b0ea0,0xeeb3e41ea1b6ea04,0xdf9b9b1e08085e45,0x72df0e9b340df340,0xe30e9bb12df0e9b0,0x8b9b0e00e9b8b9b0,0x9b0ed6ff60df9b9b,0x9b0e0ae9bf42df9b,0x2e348f6c42df069b,0x42df0e055f0fcf00,0x1df33842df061f0e,0x22d1df00942dfdc,0x37f300b42dfebf20,0xdf2e02ed6f2e01e3,0xa1f0e0632df0690,0xdf680df8e05e30e,0xe3295f2052df268,0xe0c8f1e0322df6e0,0xe028f08fe01e300f,0xb001e49e70e025f0,0xbf1e04e490df1e07,0xf2e70e009fe72e06,0xfe0a007fe71e490d,0x2e3570df02e76f01,0xe30efe00e76f85e0,0x2e0b0f22df08fe05,0xe5b1e0bbf1dfee5b,0xe08e340e0a1e019f,0x1c1e0caf9b4e01c9,0x30e094f0e0a0e01c,0x2dfb6f00b7fee05e,0xb6f5e01e35eb6f45,0x94f0a5e05e37e01e,0xfb7f00fbf3e01e30,0x60df1eb6f252dfb6,0x3e1df00a5b00a1e7,0xe5b552df5b1eb6f,0x5eb6f1e06e760df,0x9bde08e31b0e041e,0x3fe0bbf3e00b0e0,0xe37e010b185e01e3,0x2df29b20ee1f5e05,0xfb52df213f29b2f6,0xdad33297f3b2062d,0xdf22d52df22ad00a,0xf4d7f00632df2422,0x4cf5c1df4c1dfaa,0xdbfcbf772df03b0,0xe053f0872df001e3,0x90a3f0a72df08f90,0xcf3e560df38b20e0,0x52df08b29c560df6,0x9cad3d1dfad0040f,0x1e560df360df49f2,0x20e0e52df0ad003b,0xdf0eadc52dfad49f,0xef1f9009002e560,0xecf9b9be32df9b9b,0x2df950dfecfa12df,0xbbd119b1eb20dfa1,0x622df9ba9ff42df9,0x160f1f32df1d22df,0x60f11da1dfa8f9bf,0x1d72df111ecb016e,0xfe72df1052df173f,0x11ecb9b9b1151fe0,0x40f1062dfb52df1e,0xc9cc62dfcb6e1df1,0x11eb20df65fcb319,0xdfd62df8b101018b,0xdf20f1017f01e62,0xbd5eb20df172dfb2,0x932dff9ff9f41bd1,0xe9c312df4af172df,0x99f00b42df9c0e43,0xf441e9c2e4abf1e4,0x43e9c430f5e4f72d,0x5e1df00c52df9c0e,0x20b0b09c9c446e9c,0x2e00e32512df2a9f,0xd8f2e0f60df3e09b,0xf40df3e0b3f00fe0,0x2e0d52df2e03e32e,0x8e0af1df2e0462df,0x1a32df0b0b8e09e3,0xe09b6e01e3612df1,0x4fe016f1e0e22df2,0x2e01e30031f0e040,0x9e0360df3e0e52df,0xaf60fb32df7e09e3,0xe42eeb950df406f5,0xdf4a22df00c42df1,0x772df1e42eeb860,0x1e34e401fde436f0,0x57fd72dfc32df1e0,0x4101df45e9c812df,0xe45e9cb22df00fcf,0xc446f00872df39f2,0x3eeb7e9cf72df9c9,0x72dfd32df434f7e4,0x1e41eeb912df0bfe,0xdf4c22df00e42df,0x72df08f1e42eebf6,0xcf2e4ae1dff3f00a,0x4690df2e4be53e4a,0x9b422fae4eb1df8e,0x339bb02df9b482df,0xeeb1b001b4008b8b,0x1e33e41b001b1e41,0xb1b04fe0fb1dfde0,0xb1b8e07e31b1b001,0xe1b2e02e31b1b001,0xe34e00ecb0df2000,0xdfaae49af7e4ae07,0x9b1e41eeb0e950,0xf00a1e41eebc02df,0xfe41e01e33e4ce1d,0xb9b10e3c09fe5b0f,0x1fe408fe5b1eade5,0xea1b10e001fe8b1,0x8b5ea7e8b9b10e3c,0xe419feeb080804fe,0xe3c0ea1b10e00ea5,0xeabcf2ea7eed9b10,0xe0aa0080804feed1,0x1e0d7f2990e02e81,0x1e08b8b3a2e35d0a,0xea0e4a0dfa118b0a,0x990e094e01e31002,0xe0e1fe1f00c82df2,0xfe1f995e0a3e0aa3,0xdf0a00e1fe1f772d,0xa1e08b8b3a2e3bc1,0xf11e0a1ee1f118b0,0xe05d3007b30b1fb1,0xf00d82df2990e095,0x29f0028f81e00ee1,0x3e7088f08009c1df,0xf9009007b77f82df,0x1e070dfc52df070d,0xdf7ba92df0e7b0e0,0x47b092df6e7bda2,0x70df5c59f81e7b0,0xe7b192df5e7b5e,0xdf859f80e0e82df,0x2df292dfde7b0e07,0xf3cae01e6b5e7b39,0x1e7b4e33c3c872d,0xd1df3e0a020e7b1e,0xa0a1e3c11ed1df0d,0xf0310e09cf08cf00,0x4e05d03e7b00f82d,0xe3c592df0e3c0e09,0xfe01e0df1e0df0,0x3e7b0e03e7b2e02f,0x7b7b1006ea1e3c11,0x2f02f1e7b092df,0x3c0e092e05d01e7b,0xbe04e3c7b7b0e02e,0x7bbb0dfbb0df0e6d,0xc110e5b0e7b1e01e,0xdf7b7b1006e6d1e3,0xe091e05d05e7b192,0x21e96e02e3c0e092,0xe5b1e01e5b6e308f,0x16e0b402df01b110,0xb00fe5b00ccf00a,0x30e1f0e0b692df3e,0x10e5b1e01e5b07fe,0xb8e5b0e0b8baf881,0xe0b02fe5b1e0b2e1,0xe7b1e01e7b05fe35,0x3e5b2e3c5c01b110,0x292df0369f00a1,0xb2e3c2e05d07e7b,0x72df370df05fe97e,0xf2e8c0e02e370dfa,0x2df94d1df2e9fc1d,0xe91e8c1e370df930,0x7e91e370dfef1df6,0x3e01e35ea8e96e8c,0xdfe52dfab0df9009,0x702dfd5feea1eab0,0xe82df81ea1bbea,0x2b9009006e3a0df3,0xdf7b7b0e00cfe95e,0xe7b0e91e7b0e3d0,0x93e7b1e3c9902df9,0xc102df0e907b7b0e,0x7e7b392df7b7b2e3,0xac1dfa00ea00fe3c,0x290093e01e02f3ea,0xdfc70df3c0f52df,0x1df7ba2e02f4eac7,0xec70df3e1b1e7b0d,0x492df83ea0e07ea2,0xe22e3c009009e02f,0x802df09e1b0dfe31,0x5da00ea17fe5b1e2,0x93e01e3a1b1df3ea,0xdf162dfc50df900,0xe5b0e30ea0e01ec5,0xba0e00ea5b5b1e01,0xdfc50df0e0b0ea1,0xc50df0ea0e07eac5,0x6a0df300c92df81e,0xfeeb5ec50df1e06e,0xea1b10e00ea5e419,0xa3e43eeb9b10e0b0,0xe45eeb3e42ea0e0a,0xe48e7b11fe41e0b5,0x10e0b0ea1b15e7b3,0xea0e01ea0e04ea9b,0x1e0b04fe7b10e0b0,0x50f113cf1198f1,0xf0e0a7f2e03e31b1,0xdf662df740dfd12d,0x2e740dfb72df740,0x1782df1e11ecb0e,0xdf1e740df2b2b10e,0xdf7b11e07b15e350,0x740df1b11e07b782,0xdf0e5be92df5b5e,0xe45e740df1e06e35,0xdfc72dfc60df0af,0xf8f7e8b0e02ec6,0x8b11e01bee8b2e2b,0xb44de8b4ec60df8b,0xb0ffe41ec60df3e8,0x1e2b3e5ba82df8e5,0xc9b3e5b04fed30df,0x1b02d080cfe5b1e3,0xb1b2e03e35d1b00e,0xedc0dcf290d4f091,0xdb002e81e040e1b0,0x1b82f1b5a2df0e1b,0x7b7b1b6e2d1edc1b,0x7b7b1b1b00401e1b,0x2d2a2df82edc3e1b,0xedc90db091b1b0de,0xc95cf91b92d958f9,0xb1edc7cfdc1e91e8,0xb1e2d1b82f1a2df1,0xc3f2e2d1edcdb99d,0xdcf0fdb96a2df91b,0xe2d0edb3a2dfdb1e,0xf81e115feeb1edc2,0x2b1b1c2f001bb82d,0xd1a2df85e45eeb1e,0x9b81b10c2f0e02d2,0x5eeb3e49b10b80b1,0x1b1b10fe08085e4,0xdf21b6e01e31b1e,0xe780df8e06e30e78,0x1b1b18fe06e37e04,0xde06e31e2b7e01e3,0x5e05e39e00b0e09b,0x1eeb9b0e60f04fe4,0xeeb56f00d82df1e4,0xe33e485f009b1e41,0xdf770e014fe71e01,0xf411fe6b5c3e7e82,0xdfee4ce6b7ed30d,0x2c2e580dff72df58,0xf82dfbd1df2e41e,0x2c41e580df1f1df0,0xf4e444f44005e2c4,0xf4e2c06fe41e580d,0x9a0df2f1df00192d,0xaf44005e2c42c41e,0x6fe41e9a0df2e43,0x392df292df1e2c,0x202df2e43f1df14f,0x4e2c43e2c1e4c0df,0x2e07e5c0efe05e6b,0xfe5c23c3c2002e1b,0x1b1b001b1b1e016,0xb1e019fe8b01e1b0,0x9fe8b23c3c2002e1,0xb001b1b01fe00e40,0x12fe301e1b001b1,0xe00e1b1e01b1b2e,0xe0de34e023c3c21b,0x2e01b1b001b1b03f]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w0,w2,w1,w199,w3],[w4,w0,w2,w1,0xffcc0000ffcc0000,w3,w6],[w4,w0,w2,w1,w3,w72,w6],[w4,w0,w2,w1,w3,0xffff00ccffff00cc,w6],[w4,w0,w2,w1,w3,w18,w6],[w4,w0,w2,w1,w3,w126],[w4,w0,w2,w1,w3,0xffff4444ffff4444,w6],[w4,w0,w2,w1,w3,w193,w6],[w4,w0,w2,w1,w3,w198],[w4,w0,w2,w1,w18,w6],[w4,w0,w2,w70,w3,w6],[w4,w0,w2,w60,w3,w6],[w100,w0,w2,w1,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 389) (nx := stop_x_7) (decHints stop_P 314 [0xb3c3c9b1e408feeb,0x4fe9c66f00592df9,0x9e7b0efe03c009b0,0xc3c21b0e00e1b0e0,0x1fe01e408fe7b23,0xb0ffe01b1b001b1b,0xdf6e5b2e0b082df0,0x9f1df2e0a2e5b792,0xe3ae0b1afe5b1e0b,0xdf2e0a5b5b2e012f,0xfe5b1e0b1b02ed30,0xe12df04fe0ae0b1a,0xc9f0b6e0760df0e0,0xe5b892df6e5b2e0b,0xe0b42e0a5b7f1df2,0x9a2df7e0b20fe5b1,0xe3019f0a0e1c2e0b,0xa0f0b0caf9b5e01,0xdf00a5b005b5b33a,0x2df5b0e640dfa5f1,0x1e06e2a0df0e5b7a,0x12fe31e0b00b09b,0x1e0b1b2e0a2e0a2e,0x12fe34e0b20fe5b,0x1e0b1b2e042e0a2e,0x8feeb4e0b1cfe5b,0xb6f1df00692df1e4,0xe45eeb3e49b0b0b9,0x2e31c0142df1e0b5,0x1ce12df0e0fbf2e0,0x30df2e1c1cf1cfaf,0x5b892df5b005b1eb,0xb30df1e1cff1df5b,0xc1e09eb30df8a2df,0xfeeb1e1cba2df2e1,0xaf00992df1b1e408,0xeeb3e41e790df1b1,0x4fe41e790df5e45,0xdf1b00a1e41e02f,0xf5e45e02f3e41ec7,0xa1e40afeeb1ec70d,0xe41e590df8f1df00,0x1e0b5e45eeb3]) stop_cfg (stop_l_7) stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 163 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w19,w4,w0,w2,w1,w3,w6],[w26,w4,w0,w2,w1,w3,w6],[w29,w4,w0,w2,w1,w3,w6],[w154,w4,w0,w2,w1,w3,w6],[w153,w4,w0,w2,w1,w3,w6],[w7,w4,w0,w2,w1,w3,w6],[w17,w4,w0,w2,w1,w3,w6],[w21,w4,w0,w2,w1,w3,w6],[w13,w4,w0,w2,w1,w3,w6],[w23,w4,w0,w2,w1,w3,w6],[w14,w4,w0,w2,w1,w3,w6],[w5,w4,w0,w2,w1,w3],[w4,w9,w0,w2,w1,w3,w6],[w4,w0,w15,w2,w1,w3,w6],[w4,w0,w8,w1,w3,w6],[w4,w0,w2,w1,w20,w3,w6],[w4,w0,w2,w1,w118,w3,w6],[w4,w0,w2,w1,w3,w32,w6],[w4,w0,w2,w1,w3,w51,w6],[w4,w0,w2,w1,w3,w91,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 163) (nx := stop_x_8) (decHints stop_P 1118 [0xe8fd0f80f0d6fdd0,0xf7b0da1dfe4f21f0,0x7b01e47b03e850d,0xb0f0fd4e340df044,0xc0f0e40dd2e01e30,0x10f340df41f340df,0x5b1e850df2e340df,0xdfa0f5b5b00f5b00,0xdf0e5b32f5b1e340,0x5e340df1e06e850,0x40cc1df4d3f080f,0x1faf81dfe81df83f,0x3e750df7b0b40df5,0xdf22f07b040407b0,0xdfb3f5e640df0940,0xe3052f0a5c1df640,0x40dfa3f00d4f3e01,0x750df1e640df72f6,0xf22f051fa5b00a1e,0xb1e640dfe0f61f62,0x6e750df0e5b30f5,0x5e640df42f0012f0,0xd91df0e41b1df3e4,0x2e44e2c70f70f1e4,0xe4eb1df0e42c1df,0xf03fe4b70df4401c,0x2c2eb70df04fb70d,0xeb70df81f00a2f5e,0xb70df3e2c44de2c1,0x70f70f41e2c7e41e,0x3cf0e4aaf2e44e2c,0xfe40a0df4401c0e4,0xf00a2c2c444e2c04,0xf04fe2c1e0a0dfb2,0xe42b1df8e41e0a0d,0xe2c70f70f1e494f0,0xdf4401c4407b1e44,0xf1b5e2c04fe4f90,0xc1ef90df1b42f004,0xef90df2e2c0e4ee2,0xdf0e470f01fe2f1,0xf4d4d1e44d4d5e15,0x4c1df63ff2f82ff3,0xaf35f21f33f9c1df,0x2f5eb4fa5f3b1df3,0xe41eeb1af1e401fe,0xf17f4b0f4d2f27f1,0x2eb4f34fb4f24fb4,0x44f4d444d1e150df,0x4d1eb4f14f52f92f,0x4d6e150df0e4d05f,0x7f82f1b5eb4f44d4,0x1ff0f6af75f41b43,0xc5c5ea40df940dfa,0xf1b5c5c41b407f5,0xf4ee40df1bb40df2,0xa40df93f14f85f54,0xaf1b5c81fc3f5c1e,0xdfe6fe40df1ba0f0,0x5f5c1ea40df1ee40,0x1ff0f20f1b5cb2f1,0xee40dfe0f61f62fa,0xea40df0e5cf6f5c1,0xee40df1b5cc4f1b6,0xcf5e48eeb70f2e45,0x460f1c1e46bf0e44,0xf3e4b91df950df1e,0xa1e41eeb00fe41a,0xeb3e41e950df93f0,0xf3e41e950df5e45e,0xf70f1e477f0e4c5,0xac1df2e42c2c1e47,0xf1c1e4d6f402c2e4,0x4991dff60df1e460,0xeb3e4c0fce417f1e,0xba3f004af1b1e41e,0x45eeb3e41ef60df1,0xf01fe2f1ef60df5e,0xeded5e70f0e4150d,0x9f2bfe7faeded1e4,0x40dfa0bf57f80fa2,0x4401fe2f74f444e4,0x4fd4181df1e41eeb,0xe440df281df440df,0xa1bfaed44a1e70f1,0x1dfed0e440dfa54f,0xed4ed6e70f0eed38,0x850dfdd05e440df4,0x82f1b7b1df0e7f1b,0xb00eeb07b3a71df0,0xf1b4407b01e47b07,0x27fb8f0181df4ed6,0xd018f42e01e30d2f,0xdf1ed6f7afd6f40d,0xfd0df2d0df332d0,0xed6f1b001bfd0df0,0xa0df300f7f2d0df1,0xe60f5ed6f1e06e1,0xeb9c47fc2f5bf3bf,0xe5f87f9c449c9ceb,0xf38f4281df5af31f,0x448f441eeb434f24,0xf41fc8f47af404f,0x9c449c9cebeb9c41,0x4f9ce6f72f4bfc1f,0xc49c2e6b0df0e9c8,0x55f45f4cbfe7fa49,0x5d5d7ba44f68fa4a,0xdf1b7ba2ff5f7b7b,0xdf4af1b00fabf5a1,0x1fa1eb40dfc1fb40,0x50df5d7b7b750df5,0xb7b2ce50df53f3ee,0xb4abc1df416f9bf7,0xdf20f1b2c7b73f7,0x1ee50df5eb40dfa4,0xf09f6a1df7badbfa,0xb40df20f1b51fa0c,0xe50df0e7b8bf7b1e,0xf1b7bd8fa8f1b6e,0xde474f445eb40df4,0xe60f38f60f3e4b8f,0x8f1e42eeb150df42,0xc2c441e60f85f006,0x1df8e470f70f1e42,0xdf60f1e443f0e46b,0x45eeb3e45e60f8b1,0x5f4381df1e60f5e,0x7f0e2cab1df3e2c4,0xdf84f480df432f4f,0xe2c19f3e2c1e480,0x80dff6f30f2cf8bf,0xdf4e2c8afae2c1e4,0xf050df06fe41e480,0xbf45e2c2e050df48,0xfc3f00f5f65f2e4b,0xcab1df0e2c1e050d,0xdf7e47e2c70f4ce2,0x50df1e471f0e4fb1,0xcfe49e050df9af0,0xdbf7b7b1e45e2c,0x9f0e2c1ea70df15f,0x2e47e2c70f4ce2c1,0xe3f4401c1df03e2c,0x18fbe48ea70df0e4,0xf40dfc8ff40df6e4,0xbf5a1df1e41eeb2e,0x2e47bf40afd4f00a,0xeeb3e41ef40df25f,0xf42e0b4850dfee4d,0xbf5ef40df5cff40d,0x91df6e01e3092f01,0xbf940df4021f0400,0x5b5b335b1e940df4,0xb0cf09f6a1df5b00,0xdff0fa1ff0f22f5,0xcf5b1e940dfa1fa4,0xb2e0eea60df0e5b2,0x1e940df407b0407,0x49e940df22f750df,0xa8f2c0e43e2c0efe,0x488f4c4f12f00d8f,0xe2c1e650df64f2e,0xe2c70f401fe2c8af,0x7b7b02e650df2e47,0x9e650df]) stop_cfg (stop_l_8) stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 20 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w4,w0,w2,w1,w3,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 20) (nx := stop_x_9) (decHints stop_P 49 [0x70f2cfda0fd0f41f,0xf2c80f42f2c2c70f,0xf380dfdd33f62f10,0xf70f2c1e380df00,0xe4f2c31f52f2c2c7,0x1e380dfc0f21f61f,0x6ee90df0e2c32f2c,0xf60f2cb0f2ce0f2c,0x2e380df60]) stop_cfg (stop_l_9) stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 13373985551614735138
def wit : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 10) (p2 := 14) (p3 := 30) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128068__k13

theorem PEqualNP.Outside.V_meta_128068__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13373985551614735138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13373985551614735138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128068__k13.upper, PEqualNP.Outside.V_meta_128068__k13.lower⟩

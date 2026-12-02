import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128113__k13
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

def w0 : Nat := 0xa0a0a0a

def w1 : Nat := 0xf0f0000

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xf0f0f0f0

def w4 : Nat := 0xf5f5f0f0

def w5 : Nat := 0xffaaffaa

def w6 : Nat := 0xffff0000

def w7 : Nat := 0xffffaaaa

def w8 : Nat := 0xfffff0f0

def w9 : Nat := 0xffffff00

def w10 : Nat := 0xff000000f0

def w11 : Nat := 0xaaaa0000aaaa

def w12 : Nat := 0xaaee0000aaee

def w13 : Nat := 0xcccc0000cccc

def w14 : Nat := 0xf0f00000f0f0

def w15 : Nat := 0xffaa0000ffaa

def w16 : Nat := 0xffff0000aaaa

def w17 : Nat := 0xffff0000f0f0

def w18 : Nat := 0xaa00a000aa00a0

def w19 : Nat := 0xaa00aa00aa00aa

def w20 : Nat := 0xcc00cc00cc00cc

def w21 : Nat := 0xcc00ccaaeeaaee

def w22 : Nat := 0xccaaee00ccaaee

def w23 : Nat := 0xee00e000ee00e0

def w24 : Nat := 0xee00ee00ee00ee

def w25 : Nat := 0xf000f000f000f0

def w26 : Nat := 0xfa00fa00fa00fa

def w27 : Nat := 0xff000000ff0000

def w28 : Nat := 0xff00aa00ff00aa

def w29 : Nat := 0xff00f000ff00f0

def w30 : Nat := 0xff00ff00aa00aa

def w31 : Nat := 0xff00ff00f000f0

def w32 : Nat := 0xff00ff00ff0000

def w33 : Nat := 0xff00ff00ff00f0

def w34 : Nat := 0x202020202020202

def w35 : Nat := 0x808080808080808

def w36 : Nat := 0xa000a000a000a00

def w37 : Nat := 0xa0a0a0a0a0a0a0a

def w38 : Nat := 0xa0e0a0e0a0e0a0e

def w39 : Nat := 0xaaa0aaa0aaa0aaa

def w40 : Nat := 0xc0c0c0c0c0c0c0c

def w41 : Nat := 0xc0ccccc0c0ccccc

def w42 : Nat := 0xe0e0e0e0e0e0e0e

def w43 : Nat := 0xf000f000f000f00

def w44 : Nat := 0xf0f00000f0f0000

def w45 : Nat := 0xf0f0a0a0f0f0a0a

def w46 : Nat := 0xf0f0f0f0a0a0a0a

def w47 : Nat := 0xf0f0f0f0f0f0000

def w48 : Nat := 0x2222222222222222

def w49 : Nat := 0x22222a2a22222a2a

def w50 : Nat := 0x2a2a2a2a2a2a2a2a

def w51 : Nat := 0x3030303030303030

def w52 : Nat := 0x3030f0f03030f0f0

def w53 : Nat := 0x3232323232323232

def w54 : Nat := 0x3c3c3c3c3c3c3c3c

def w55 : Nat := 0x3f3f00003f3f0000

def w56 : Nat := 0x4444444444444444

def w57 : Nat := 0x44cc44cc44cc44cc

def w58 : Nat := 0x4c4c4c4c4c4c4c4c

def w59 : Nat := 0x5050505050505050

def w60 : Nat := 0x50f050f050f050f0

def w61 : Nat := 0x5500550055005500

def w62 : Nat := 0x5550555055505550

def w63 : Nat := 0x5555000055550000

def w64 : Nat := 0x55550000f5f5f0f0

def w65 : Nat := 0x5555505055555050

def w66 : Nat := 0x5555550055555500

def w67 : Nat := 0x555555005f5f5f00

def w68 : Nat := 0x5555555550505050

def w69 : Nat := 0x5555555555550000

def w70 : Nat := 0x5555555555555050

def w71 : Nat := 0x5f005f005f005f00

def w72 : Nat := 0x6666666666666666

def w73 : Nat := 0x8080808080808080

def w74 : Nat := 0x8888888888888888

def w75 : Nat := 0x8a8a8a8a8a8a8a8a

def w76 : Nat := 0x9898989898989898

def w77 : Nat := 0xa000a000a000a000

def w78 : Nat := 0xa0a0a0a0a0a0a0a0

def w79 : Nat := 0xa0aaa0aaa0aaa0aa

def w80 : Nat := 0xa0f0a0f0a0f0a0f0

def w81 : Nat := 0xa2a2a2a2a2a2a2a2

def w82 : Nat := 0xa8a8a8a8a8a8a8a8

def w83 : Nat := 0xaa00aa00aa00aa00

def w84 : Nat := 0xaaa0aaa0aaa0aaa0

def w85 : Nat := 0xaaaa0000aaaa0000

def w86 : Nat := 0xaaaaaa00aaaaaa00

def w87 : Nat := 0xaaaaaaaaa0a0a0a0

def w88 : Nat := 0xaaaaaaaaaaaa0000

def w89 : Nat := 0xaaaaaaaaaaaaa0a0

def w90 : Nat := 0xaaaaaaaaaaaaaaaa

def w91 : Nat := 0xaaaaaaaaffffaaaa

def w92 : Nat := 0xaaaaaaffa0a0a0f0

def w93 : Nat := 0xaaaaffffa0a0f0f0

def w94 : Nat := 0xaaeeaa00aaeeaa00

def w95 : Nat := 0xaaeeaaccaaeeaacc

def w96 : Nat := 0xaaeeaaeea0eca0ec

def w97 : Nat := 0xaaeeaaeeaaeeaaee

def w98 : Nat := 0xaaffaaaaaaffaaaa

def w99 : Nat := 0xaeaeaeaeaeaeaeae

def w100 : Nat := 0xafafaaaaafafaaaa

def w101 : Nat := 0xb0b0b0b0b0b0b0b0

def w102 : Nat := 0xc0c00000c0c00000

def w103 : Nat := 0xc0c0c0c0c0c0c0c0

def w104 : Nat := 0xc0c0ccccc0c0cccc

def w105 : Nat := 0xc0ccc0ccc0ccc0cc

def w106 : Nat := 0xc0f0c0f0c0f0c0f0

def w107 : Nat := 0xc8c8c8c8c8c8c8c8

def w108 : Nat := 0xcccc0000cccc0000

def w109 : Nat := 0xcccc0c0ccccc0c0c

def w110 : Nat := 0xccccc0c0ccccc0c0

def w111 : Nat := 0xcccccccccccccccc

def w112 : Nat := 0xcfcccfcccfcccfcc

def w113 : Nat := 0xdcdcdcdcdcdcdcdc

def w114 : Nat := 0xddddd0d0ddddd0d0

def w115 : Nat := 0xe0e0e0e0e0e0e0e0

def w116 : Nat := 0xeaeaeaeaeaeaeaea

def w117 : Nat := 0xecececececececec

def w118 : Nat := 0xeecceecceecceecc

def w119 : Nat := 0xeeeeeeeeeeeee0e0

def w120 : Nat := 0xeeeeeeeeeeeeeeee

def w121 : Nat := 0xf000f000f000f000

def w122 : Nat := 0xf0f00000f0f00000

def w123 : Nat := 0xf0f03030f0f03030

def w124 : Nat := 0xf0f0f0f0f0f0f0f0

def w125 : Nat := 0xf0f0f0f0fffff0f0

def w126 : Nat := 0xf2f2f2f2f2f2f2f2

def w127 : Nat := 0xf3f30000f3f30000

def w128 : Nat := 0xf500f500f500f500

def w129 : Nat := 0xf5f0f5f0f5f0f5f0

def w130 : Nat := 0xf5f5f0f0f5f5f0f0

def w131 : Nat := 0xf5f5f5f0f5f5f5f0

def w132 : Nat := 0xf5f5f5f5f5f5f0f0

def w133 : Nat := 0xf8f8f8f8f8f8f8f8

def w134 : Nat := 0xfa00fa00fa00fa00

def w135 : Nat := 0xfaaafaaafaaafaaa

def w136 : Nat := 0xfaf0faf0faf0faf0

def w137 : Nat := 0xfafafafafafafafa

def w138 : Nat := 0xfcfcfcfcfcfcfcfc

def w139 : Nat := 0xfefefefefefefefe

def w140 : Nat := 0xff00ff00ff00ff00

def w141 : Nat := 0xff00ff00ff0aff0a

def w142 : Nat := 0xff00ff00ffaaffaa

def w143 : Nat := 0xff00ff00ffffff00

def w144 : Nat := 0xff00ffaaff00ffaa

def w145 : Nat := 0xff00ffccff00ffcc

def w146 : Nat := 0xff0cff0cff0cff0c

def w147 : Nat := 0xff55ff00ff55ff00

def w148 : Nat := 0xff55ff55f050f050

def w149 : Nat := 0xff55ff55ff50ff50

def w150 : Nat := 0xff88ff88ff88ff88

def w151 : Nat := 0xffaaff00ffaaff00

def w152 : Nat := 0xffaaffaaf0a0f0a0

def w153 : Nat := 0xffaaffaaffa0ffa0

def w154 : Nat := 0xffaaffaaffaaffaa

def w155 : Nat := 0xffc0ff00ffc0ff00

def w156 : Nat := 0xffc0ffc0ffc0ffc0

def w157 : Nat := 0xffc0ffccffc0ffcc

def w158 : Nat := 0xffccffccffccffcc

def w159 : Nat := 0xffeeffccffeeffcc

def w160 : Nat := 0xffeeffeeffeeffee

def w161 : Nat := 0xfff0fff0fff0fff0

def w162 : Nat := 0xffff0000f0f00000

def w163 : Nat := 0xffff0000ffff0000

def w164 : Nat := 0xffff0000ffffaaaa

def w165 : Nat := 0xffff0055f0f00050

def w166 : Nat := 0xffff00aaf0f000a0

def w167 : Nat := 0xffff00aaffff00aa

def w168 : Nat := 0xffff0a0affff0a0a

def w169 : Nat := 0xffff5555f0f05050

def w170 : Nat := 0xffff5555ffff5050

def w171 : Nat := 0xffffaaaaf0f0a0a0

def w172 : Nat := 0xffffaaaaffffa0a0

def w173 : Nat := 0xffffaaaaffffaaaa

def w174 : Nat := 0xfffff0f0fffff0f0

def w175 : Nat := 0xfffffafafffffafa

def w176 : Nat := 0xffffff0055555500

def w177 : Nat := 0xffffff00aaaaaa00

def w178 : Nat := 0xffffff00f0f0f000

def w179 : Nat := 0xffffff00fff0ff00

def w180 : Nat := 0xffffff00ffffff00

def w181 : Nat := 0xffffffaaffffffaa

def w182 : Nat := 0xffffffcceeeeeecc

def w183 : Nat := 0xffffffff00000000

def w184 : Nat := 0xffffffff0000aaaa

def w185 : Nat := 0xffffffff00aa00aa

def w186 : Nat := 0xffffffff00ff0000

def w187 : Nat := 0xffffffff0a0a0a0a

def w188 : Nat := 0xffffffff0f0f0000

def w189 : Nat := 0xffffffff55550000

def w190 : Nat := 0xffffffffaaaa0000

def w191 : Nat := 0xffffffffaaaaaaaa

def w192 : Nat := 0xfffffffff0f0f0f0

def w193 : Nat := 0xfffffffff5f5f0f0

def w194 : Nat := 0xfffffffffafafafa

def w195 : Nat := 0xffffffffff00ff00

def w196 : Nat := 0xffffffffffaaffaa

def w197 : Nat := 0xfffffffffff0fff0

def w198 : Nat := 0xffffffffffff0000

def w199 : Nat := 0xffffffffffffaaaa

def w200 : Nat := 0xfffffffffffff0f0

def w201 : Nat := 0xffffffffffffff00

def n10_T : Nat := 0xacacacacacacacac
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,32,0x80]
def n10_QM : List Nat := [1,2,16,64]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d2_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)

def n11_T : Nat := 0xaac8aac8aac8aac8
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0xe8e8e8e8e8e8e8e8
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,32,64,0x80]
def n12_QM : List Nat := [1,2,4,16]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0xaae8aae8aae8aae8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[3,5,6,7,9,11,13,15],[0,1,2,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n13_QM : List Nat := [1,2,4,16,0x100,0x400,0x1000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d3_0 : List (List Nat) := [[w90,w111,w133,w140],[w58,w90,w124,w140],[w90,w111,w124,w150],[w90,w107,w124,w140],[w42,w90,w111,w140],[w24,w90,w111,w124],[w90,w103,w138,w140],[w90,w111,w124,w146]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 8 = n13_d3.length := by decide +kernel
def n13_d4_0 : List (List Nat) := [[w74,w90,w111,w124,w140],[w90,w111,w120,w124,w140],[w37,w90,w111,w124,w140],[w56,w90,w111,w124,w140],[w90,w103,w111,w124,w140],[w90,w111,w124,w138,w140],[w40,w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 :=
  levelStep_fast (nl := 8) (nx := n13_x3) (hintWords 16 16 [0x877605c03a1]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 7 = n13_d4.length := by decide +kernel
def n13_d5_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 :=
  levelStep_fast (nl := 7) (nx := n13_x4) (hintWords 16 16 [0xe7650000b3984a21,0]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)

def n15_T : Nat := 0xaaecaaecaaecaaec
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0xeae8eae8eae8eae8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n16_B n12_B n12_L (by decide +kernel)
def n16_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n16_QM : List Nat := [1,2,4,16,0x100,0x400,0x1000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n19_T : Nat := 0x1a1a1a1a1a1a1a1a
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16]
def n19_QM : List Nat := [1,4,32,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 31 3 5 32 0x421 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w90,w101],[w116,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 2 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w90,w120,w124],[w56,w90,w124],[w90,w103,w124],[w51,w90,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 2) (nx := n19_x1) (hintWords 2 64 [2]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 4 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 4) (nx := n19_x2) (hintWords 4 32 [0xe4]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0x1e1e1e1e1e1e1e1e
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16]
def n20_QM : List Nat := [1,32,64,0x80]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 15 4 4 16 0x1111 0xffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w120,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w90,w120,w124],[w120,w124],[w48,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 3 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 3) (nx := n20_x2) (hintWords 8 21 [0x5458]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n22_T : Nat := 0x256025602560256
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n22_B n19_B n19_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,16,64,0x200]
def n22_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0x2828282828282828
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,32]
def n23_QM : List Nat := [1,2,4,16,64,0x80]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 63 2 6 64 65 0xfff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d1_0 : List (List Nat) := [[w74,w78],[w37,w48]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l1_0 : LevelN true n23_T 1 n23_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 0) rfl rfl (by decide +kernel)
def n23_d1 : List (List Nat) := n23_d1_0
theorem n23_l1 : LevelN true n23_T 1 n23_d1 := n23_l1_0
def n23_x1 := toC16 n23_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len1 : 2 = n23_d1.length := by decide +kernel
def n23_d2_0 : List (List Nat) := [[w74,w90,w124],[w37,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 2) (nx := n23_x1) (hintWords 2 64 [2]) n23_cfg n23_l1 n23_len1 rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 2 = n23_d2.length := by decide +kernel
def n23_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 2) (nx := n23_x2) (hintWords 4 32 [0x6c]) n23_cfg n23_l2 n23_len2 rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0x2c2c2c2c2c2c2c2c
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32]
def n24_QM : List Nat := [1,2,16,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 31 3 5 32 0x421 0x7fff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d1_0 : List (List Nat) := [[w111,w115],[w113,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1_0 : LevelN true n24_T 1 n24_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_d1 : List (List Nat) := n24_d1_0
theorem n24_l1 : LevelN true n24_T 1 n24_d1 := n24_l1_0
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 2 = n24_d1.length := by decide +kernel
def n24_d2_0 : List (List Nat) := [[w111,w120,w124],[w48,w111,w124],[w78,w111,w124],[w59,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 2) (nx := n24_x1) (hintWords 2 64 [2]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 4 = n24_d2.length := by decide +kernel
def n24_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 4) (nx := n24_x2) (hintWords 4 32 [0xe4]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xae00ae00ae00ae0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n25_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n25_s0
  · exact n25_s1
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[(3,0,2),(1,1,3)]),(1,[(3,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[5,6,7,9,11],[0,1,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [32,64,0x80,0x200,0x800]
def n25_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w90,w111,w124,w134],[w26,w90,w111,w124],[w90,w111,w129,w140],[w80,w90,w111,w140],[w111,w124,w135,w140],[w39,w111,w124,w140],[w84,w111,w124,w140],[w62,w111,w124,w140],[w25,w43,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xa4]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 9 = n25_d3.length := by decide +kernel
def n25_d4_0 : List (List Nat) := [[w78,w90,w111,w124,w140],[w90,w111,w124,w137,w140],[w37,w90,w111,w124,w140],[w59,w90,w111,w124,w140],[w83,w90,w111,w124,w140],[w90,w111,w124,w140,w154],[w19,w90,w111,w124,w140],[w61,w90,w111,w124,w140],[w90,w111,w121,w124,w140],[w90,w111,w124,w140,w161],[w25,w90,w111,w124,w140],[w43,w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 9) (nx := n25_x3) (hintWords 32 12 [0x314206b00118820,0x24200810708001,0x672082305bdc1,0x28105001]) n25_cfg n25_l3 n25_len3 rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 12 = n25_d4.length := by decide +kernel
def n25_d5_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5_0 : LevelN true n25_T 5 n25_d5_0 :=
  levelStep_fast (nl := 12) (nx := n25_x4) (hintWords 32 12 [0x8c1ee6b02000000,0x8272,0x2f6ad001]) n25_cfg n25_l4 n25_len4 rfl (by decide +kernel)
def n25_d5 : List (List Nat) := n25_d5_0
theorem n25_l5 : LevelN true n25_T 5 n25_d5 := n25_l5_0
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)

def n26_T : Nat := 0x288028802880288
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n19_B n19_L (by decide +kernel)
def n26_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x80,0x200]
def n26_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x6868686868686868
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,32,64]
def n27_QM : List Nat := [1,2,4,16,0x80]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 31 3 5 32 0x421 0x7fff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d1_0 : List (List Nat) := [[w74,w115],[w42,w72],[w76,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1_0 : LevelN true n27_T 1 n27_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_d1 : List (List Nat) := n27_d1_0
theorem n27_l1 : LevelN true n27_T 1 n27_d1 := n27_l1_0
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 3 = n27_d1.length := by decide +kernel
def n27_d2_0 : List (List Nat) := [[w90,w111,w124],[w74,w120,w124],[w82,w111,w124],[w42,w90,w111],[w74,w116,w124],[w54,w90,w111],[w74,w90,w115],[w54,w90,w103],[w54,w90,w138],[w74,w115,w120],[w74,w115,w124],[w74,w115]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 3) (nx := n27_x1) (hintWords 16 16 [0xa090]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2_1 : List (List Nat) := [[w42,w74,w120],[w34,w90,w103],[w74,w78,w103],[w37,w90,w107],[w37,w99,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_1 : LevelN true n27_T 2 n27_d2_1 :=
  levelStep_fast (nl := 3) (nx := n27_x1) (hintWords 16 16 [0x53039b910]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_d2 : List (List Nat) := (n27_d2_0 ++ n27_d2_1)
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := (LevelN_append n27_l2_0 n27_l2_1)
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 17 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w74,w90,w111,w124],[w90,w111,w120,w124],[w37,w90,w111,w124],[w37,w78,w111,w124],[w73,w90,w111,w124],[w90,w111,w116,w124],[w35,w90,w111,w124],[w50,w90,w111,w124],[w74,w90,w120,w124],[w74,w120,w124],[w74,w78,w111,w124],[w37,w90,w103,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 17) (nx := n27_x2) (hintWords 128 9 [0x242a109000718081,0xc16284cc961ad46,0x68e4d64151]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_1 : List (List Nat) := [[w37,w90,w111,w137],[w82,w111,w124,w138],[w82,w90,w111,w124],[w82,w111,w124],[w90,w111,w124,w139],[w42,w90,w111,w120],[w42,w90,w111,w124],[w42,w90,w111],[w34,w90,w111,w124],[w90,w99,w111,w124],[w75,w90,w111,w124],[w37,w59,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_1 : LevelN true n27_T 3 n27_d3_1 :=
  levelStep_fast (nl := 17) (nx := n27_x2) (hintWords 128 9 [0x397ac723c6c3c012,0xc8c0ca36c8c5f4a,0x270640682]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3_2 : List (List Nat) := [[w37,w40,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_2 : LevelN true n27_T 3 n27_d3_2 :=
  levelStep_fast (nl := 17) (nx := n27_x2) (hintWords 64 10 [0x10c83]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := (n27_d3_0 ++ (n27_d3_1 ++ n27_d3_2))
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := (LevelN_append n27_l3_0 (LevelN_append n27_l3_1 n27_l3_2))
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 25 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w74,w90,w111,w124],[w90,w111,w120,w124],[w37,w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 25) (nx := n27_x3) (hintWords 256 8 [0x6b0669044d4e1b1c,0x3c6f0a4e1c093a08,0x574d5725093a0888,0x121110737271251b,0x6114470619037813,0x180b7b170c031a0c]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 3 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 3) (nx := n27_x4) (hintWords 32 12 [0x8a1497088359420]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)

def n28_T : Nat := 0x1ae01ae01ae01ae0
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n28_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,6,[0,2,3],false) :=
  mkSlice (w := 0) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n28_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n28_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s4 : SliceProp true n28_R n28_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n28_B n19_B n19_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,6,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
  · exact n28_s4
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(4,[]),(1,[]),(1,[(3,0,1)]),(1,[(3,0,2)]),(1,[(0,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[5,6,7,9,11,12],[0,1,2,3,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [32,64,0x80,0x200,0x800,0x1000]
def n28_QM : List Nat := [1,2,4,8,16,0x100,0x400,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d6_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x481293366a464101,0x9be1b]) n28_cfg (LevelN_nil true n28_T 5) rfl rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x3a803a803a803a8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n20_B n20_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,32,0x80,0x100,0x200]
def n29_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4_0 : LevelN true n29_T 4 n29_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3805]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_d4 : List (List Nat) := n29_d4_0
theorem n29_l4 : LevelN true n29_T 4 n29_d4 := n29_l4_0
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)

def n30_T : Nat := 0x2cc02cc02cc02cc
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n19_B n19_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,64,0x80,0x200]
def n30_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)

def n34_T : Nat := 0xaee0aee0aee0aee
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n34_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0x9898989898989898
def n35_R : List Nat := [0,1,2]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,16,0x80]
def n35_QM : List Nat := [1,2,4,32,64]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 31 3 5 32 0x421 0x7fff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d1_0 : List (List Nat) := [[w53,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l1_0 : LevelN true n35_T 1 n35_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 0) rfl rfl (by decide +kernel)
def n35_d1 : List (List Nat) := n35_d1_0
theorem n35_l1 : LevelN true n35_T 1 n35_d1 := n35_l1_0
def n35_x1 := toC16 n35_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len1 : 1 = n35_d1.length := by decide +kernel
def n35_d2_0 : List (List Nat) := [[w90,w111,w137],[w51,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 1) (nx := n35_x1) (hintWords 2 64 [0]) n35_cfg n35_l1 n35_len1 rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 2 = n35_d2.length := by decide +kernel
def n35_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 2) (nx := n35_x2) (hintWords 4 32 [0x6c]) n35_cfg n35_l2 n35_len2 rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0xaad8aad8aad8aad8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n36_B n10_B n10_L (by decide +kernel)
def n36_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xff,3,[1,2,0],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n36_s0
  · exact n36_s1
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n36_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x4000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff90]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n37_T : Nat := 0x6e6e6e6e6e6e6e6e
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,8,32,64]
def n37_QM : List Nat := [1,16,0x80]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 7 5 3 8 0x1249 0x7fff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w81,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 1 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w78,w90,w111],[w37,w90,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 1) (nx := n37_x1) (hintWords 2 64 [1]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0xe4]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x78a078a078a078a
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n38_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n38_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w74,w90,w133,w140],[w19,w74,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w74,w90,w124,w140],[w83,w90,w111,w124,w140],[w19,w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 8 21 [0x5a10501]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 3 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 3) (nx := n38_x4) (hintWords 8 21 [0x125b6c61430c1221,0x36d9]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n39_T : Nat := 0x1af21af21af21af2
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n39_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n39_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n39_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n39_B n19_B n19_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(2,[(2,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(2,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(3,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,4,5,6,7,9,11,12],[0,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,16,32,64,0x80,0x200,0x800,0x1000]
def n39_QM : List Nat := [1,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 11 11 255 8 8 256 0x101010101010101 0xffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w37,w60,w111,w140],[w90,w111,w121,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 2 = n39_d3.length := by decide +kernel
def n39_d4_0 : List (List Nat) := [[w37,w78,w111,w124,w140],[w78,w90,w117,w124,w140],[w58,w78,w90,w124,w140],[w77,w90,w111,w124,w140],[w71,w90,w111,w124,w140],[w36,w90,w111,w124,w140],[w90,w111,w124,w128,w140],[w37,w83,w111,w124,w140],[w83,w90,w118,w124,w140],[w57,w83,w90,w124,w140],[w90,w111,w124,w136,w140],[w60,w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 2) (nx := n39_x3) (hintWords 16 16 [0x1c60b42030350440,0xb2]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4_1 : List (List Nat) := [[w83,w90,w111,w121,w124],[w39,w90,w111,w124,w140],[w43,w90,w111,w121,w124],[w79,w90,w111,w124,w140],[w43,w90,w112,w124,w140],[w43,w90,w105,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_1 : LevelN true n39_T 4 n39_d4_1 :=
  levelStep_fast (nl := 2) (nx := n39_x3) (hintWords 16 16 [0x9a009c19]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := (n39_d4_0 ++ n39_d4_1)
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := (LevelN_append n39_l4_0 n39_l4_1)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 18 = n39_d4.length := by decide +kernel
def n39_d5_0 : List (List Nat) := [[w78,w90,w111,w124,w140],[w37,w90,w111,w124,w140],[w83,w90,w111,w124,w140],[w90,w111,w121,w124,w140],[w43,w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 18) (nx := n39_x4) (hintWords 32 12 [0x840068c636002b,0x1802b0ac217884e,0xac818885008403,0xa0c63980220c821,0x904e1086d0ab800,0xe02e15d0808821,0x164424a46018057,0x18f60d0430c8842,0x108591644200383]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 5 = n39_d5.length := by decide +kernel
def n39_d6_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 :=
  levelStep_fast (nl := 5) (nx := n39_x5) (hintWords 16 16 [0x3030121d1c1b0310,0xf22e3020]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)

def n40_T : Nat := 0xa8eca8eca8eca8ec
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n41_T : Nat := 0x1efe1efe1efe1efe
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n37_B n37_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n41_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)

def n43_T : Nat := 0x3e3e3e3e3e3e3e3e
def n43_R : List Nat := [0,1,2]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,16,32]
def n43_QM : List Nat := [1,64,0x80]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 7 5 3 8 0x1249 0x7fff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d1_0 : List (List Nat) := [[w111,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l1_0 : LevelN true n43_T 1 n43_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n43_cfg (LevelN_nil true n43_T 0) rfl rfl (by decide +kernel)
def n43_d1 : List (List Nat) := n43_d1_0
theorem n43_l1 : LevelN true n43_T 1 n43_d1 := n43_l1_0
def n43_x1 := toC16 n43_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len1 : 1 = n43_d1.length := by decide +kernel
def n43_d2_0 : List (List Nat) := [[w111,w120,w124],[w37,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2_0 : LevelN true n43_T 2 n43_d2_0 :=
  levelStep_fast (nl := 1) (nx := n43_x1) (hintWords 2 64 [1]) n43_cfg n43_l1 n43_len1 rfl (by decide +kernel)
def n43_d2 : List (List Nat) := n43_d2_0
theorem n43_l2 : LevelN true n43_T 2 n43_d2 := n43_l2_0
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 2 = n43_d2.length := by decide +kernel
def n43_d3_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3_0 : LevelN true n43_T 3 n43_d3_0 :=
  levelStep_fast (nl := 2) (nx := n43_x2) (hintWords 4 32 [0x6c]) n43_cfg n43_l2 n43_len2 rfl (by decide +kernel)
def n43_d3 : List (List Nat) := n43_d3_0
theorem n43_l3 : LevelN true n43_T 3 n43_d3 := n43_l3_0
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 4 :=
  lowSearch n43_B n43_l3 (by decide +kernel)

def n44_T : Nat := 0xaa80aa80aa80aa8
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n43_B n43_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [8,32,0x80,0x200,0x800]
def n44_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n45_T : Nat := 0xff20ff20ff20ff2
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n45_B n35_B n35_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n45_QM : List Nat := [1,4,8,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)

def n46_T : Nat := 0x3ce83ce83ce83ce8
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,6,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n46_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n46_B n12_B n12_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(0,[]),(3,[]),(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[3,5,6,7,10,11,12,13],[0,1,2,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n46_QM : List Nat := [1,2,4,16,0x100,0x200,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d6_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6_0 : LevelN true n46_T 6 n46_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x64145436c830b28b,0xf00]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_d6 : List (List Nat) := n46_d6_0
theorem n46_l6 : LevelN true n46_T 6 n46_d6 := n46_l6_0
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)

def n48_T : Nat := 0x3fe03fe03fe03fe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n48_B n43_B n43_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n48_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n50_T : Nat := 0x2e2e2e2e2e2e2e2e
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,4,8,32]
def n50_QM : List Nat := [1,16,64,0x80]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 15 4 4 16 0x1111 0xffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d2_0 : List (List Nat) := [[w90,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2_0 : LevelN true n50_T 2 n50_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 1) rfl rfl (by decide +kernel)
def n50_d2 : List (List Nat) := n50_d2_0
theorem n50_l2 : LevelN true n50_T 2 n50_d2 := n50_l2_0
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 1 = n50_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 3 :=
  lowSearch n50_B n50_l2 (by decide +kernel)

def n51_T : Nat := 0x2e002e002e002e
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,32]
def n51_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0xafc0afc0afc0afc
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n52_B n10_B n10_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n52_s0
  · exact n52_s1
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800]
def n52_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe050]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n54_T : Nat := 0xefa0efa0efa0efa
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n54_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n43_B n43_L (by decide +kernel)
def n54_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n54_s0
  · exact n54_s1
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n54_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n56_T : Nat := 0x2ee02ee02ee02ee0
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n56_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n56_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n56_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n56_B n50_B n50_L (by decide +kernel)
def n56_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n56_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d3_0 : List (List Nat) := [[w90,w106,w111,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3_0 : LevelN true n56_T 3 n56_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_d3 : List (List Nat) := n56_d3_0
theorem n56_l3 : LevelN true n56_T 3 n56_d3 := n56_l3_0
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 1 = n56_d3.length := by decide +kernel
def n56_d4_0 : List (List Nat) := [[w90,w103,w111,w124,w140],[w51,w90,w111,w124,w140],[w90,w111,w121,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 1) (nx := n56_x3) (hintWords 16 16 [0x2683410]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 3 = n56_d4.length := by decide +kernel
def n56_d5_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 3) (nx := n56_x4) (hintWords 16 16 [0x2703300220010000,0x2329b33a82]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := n56_d5_0
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := n56_l5_0
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 1 = n56_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 6 :=
  lowSearch n56_B n56_l5 (by decide +kernel)

def n58_T : Nat := 0x3ee03ee03ee03ee
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n58_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n58_B n43_B n43_L (by decide +kernel)
def n58_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n58_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n60_T : Nat := 0xaaeee000aaeee0
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n60_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n60_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n60_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n60_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n60_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s5 : SliceProp true n60_R n60_T (0xff00ff,4,[0,2,1,4],false) :=
  mkSlice (w := 0) n60_B n11_B n11_L (by decide +kernel)
def n60_Z : List SliceD := [(0x22222222,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,2,1,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
  · exact n60_s5
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(0,[]),(5,[]),(3,[]),(3,[(1,2,3)]),(3,[(3,2,3)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[5,6,7,9,10,11,13,14,15,17,19,21,23],[0,1,2,3,4,8,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n60_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d6_0 : List (List Nat) := [[w90,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_0 : LevelN true n60_T 6 n60_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x121b6e37192c0080,0x5a69b69800400000,0x3cd0d]) n60_cfg (LevelN_nil true n60_T 5) rfl rfl (by decide +kernel)
def n60_d6 : List (List Nat) := n60_d6_0
theorem n60_l6 : LevelN true n60_T 6 n60_d6 := n60_l6_0
def n60_x6 := toC16 n60_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len6 : 1 = n60_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 7 :=
  lowSearch n60_B n60_l6 (by decide +kernel)

def n61_T : Nat := 0x2ce02ce02ce02ce
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n61_B n10_B n10_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n61_s0
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,4,8,64,0x80,0x200]
def n61_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w90,w111,w124,w140]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 1 = n61_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 4 :=
  lowSearch n61_B n61_l3 (by decide +kernel)

def n62_T : Nat := 0xff2f2000ff2f2
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xf0f0f0f,4,[0,4,1,3],false) :=
  mkSlice (w := 0) n62_B n61_B n61_L (by decide +kernel)
def n62_Z : List SliceD := [(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,4,1,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n62_s0
  · exact n62_s1
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,4,5,6,7,9,12,13,14,15,16,17,18,19],[0,2,3,8,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,16,32,64,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n62_QM : List Nat := [1,4,8,0x100,0x400,0x800,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w90,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x584804b448000]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n63_T : Nat := 0x2ec0e0002ec0e0
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n63_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n63_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0x44444444,4,[2,3,4],false) :=
  mkSlice (w := 2) n63_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n63_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n63_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n63_B n51_B n51_L (by decide +kernel)
def n63_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x44444444,4,[2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(5,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,1,3)]),(1,[(3,1,3)]),(1,[(0,0,3)]),(4,[(2,0,1)]),(2,[]),(4,[]),(0,[(0,0,1)]),(4,[(0,1,2)]),(1,[(0,0,1),(1,2,4)]),(2,[(1,0,1)]),(1,[(0,0,1),(2,2,4)]),(1,[(3,1,3),(2,0,4)]),(0,[(0,0,1),(0,0,3)]),(1,[(0,0,1),(1,0,3)]),(1,[(2,0,3),(0,0,1)]),(4,[(2,1,2)]),(1,[(3,0,1)]),(0,[(2,0,1)]),(4,[(0,1,3)]),(0,[(0,0,3)]),(1,[(2,0,1),(2,3,4)]),(4,[(2,1,3)]),(1,[(2,1,3),(1,2,4)]),(2,[(3,1,2)]),(1,[(2,1,3)]),(0,[(2,0,3)]),(4,[(0,2,3)]),(1,[(1,0,3)]),(4,[(1,2,3)]),(1,[(1,0,3),(0,1,4)]),(4,[(1,2,3),(0,1,4)]),(1,[(1,0,3),(3,2,4)]),(4,[(2,2,3)]),(1,[(2,0,3)]),(1,[(3,0,3),(2,1,4)]),(4,[(3,2,3)]),(1,[(3,0,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[5,6,7,14,15,17,18,19,21],[0,1,2,3,4,8,9,10,11,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [32,64,0x80,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n63_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 43 43 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d2_0 : List (List Nat) := [[w23,w103,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_0 : LevelN true n63_T 2 n63_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n63_cfg (LevelN_nil true n63_T 1) rfl rfl (by decide +kernel)
def n63_d2 : List (List Nat) := n63_d2_0
theorem n63_l2 : LevelN true n63_T 2 n63_d2 := n63_l2_0
def n63_x2 := toC16 n63_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len2 : 1 = n63_d2.length := by decide +kernel
def n63_d3_0 : List (List Nat) := [[w29,w90,w103,w108],[w29,w103,w120,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 1) (nx := n63_x2) (hintWords 64 10 [43]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3 : List (List Nat) := n63_d3_0
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := n63_l3_0
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 2 = n63_d3.length := by decide +kernel
def n63_d4_0 : List (List Nat) := [[w41,w48,w124,w140,w163],[w111,w114,w124,w140,w163],[w48,w110,w124,w140,w163],[w29,w48,w111,w124,w163],[w90,w111,w156,w163,w174],[w14,w90,w111,w156,w163],[w90,w111,w124,w155,w163],[w14,w55,w90,w111,w140],[w90,w103,w108,w140,w174],[w29,w90,w103,w111,w163],[w44,w52,w90,w111,w140],[w29,w90,w108,w111,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 2) (nx := n63_x3) (hintWords 64 10 [0x2baecad2]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_1 : List (List Nat) := [[w49,w110,w124,w140,w163],[w18,w29,w111,w124,w163],[w90,w111,w124,w157,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_1 : LevelN true n63_T 4 n63_d4_1 :=
  levelStep_fast (nl := 2) (nx := n63_x3) (hintWords 2 64 []) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4 : List (List Nat) := (n63_d4_0 ++ n63_d4_1)
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := (LevelN_append n63_l4_0 n63_l4_1)
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 15 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w48,w111,w122,w124,w140,w163],[w48,w111,w124,w140,w163,w174],[w14,w48,w111,w124,w140,w163],[w44,w48,w111,w124,w140,w163],[w90,w103,w111,w124,w156,w163],[w90,w111,w124,w156,w163],[w90,w102,w111,w124,w140,w163],[w55,w90,w111,w124,w140,w163],[w90,w103,w108,w124,w140,w163],[w90,w103,w111,w140,w163,w174],[w14,w90,w103,w111,w140,w163],[w90,w111,w124,w127,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 15) (nx := n63_x4) (hintWords 64 10 [0x3ceb892adb00aca,0x1c2f3ce3ce40e,0xbcc4f3084c912f1,0xb2c144742b3]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_1 : List (List Nat) := [[w14,w40,w90,w111,w140,w163],[w52,w90,w111,w124,w140,w163],[w90,w108,w111,w124,w140,w174],[w44,w90,w108,w111,w124,w140],[w90,w111,w123,w124,w140,w163],[w90,w111,w124,w145,w163],[w13,w44,w90,w111,w124,w140],[w41,w90,w111,w124,w140,w163],[w90,w110,w111,w124,w140,w163],[w90,w110,w124,w140,w163],[w29,w90,w111,w124,w163],[w90,w109,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_1 : LevelN true n63_T 5 n63_d5_1 :=
  levelStep_fast (nl := 15) (nx := n63_x4) (hintWords 64 10 [0x703d5ad8acd9d5a,0xb63001ac005d71d,0xba5978902923de3,0x10820f60b4]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_2 : List (List Nat) := [[w90,w104,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_2 : LevelN true n63_T 5 n63_d5_2 :=
  levelStep_fast (nl := 15) (nx := n63_x4) (hintWords 64 10 [0xbe68001]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := (n63_d5_0 ++ (n63_d5_1 ++ n63_d5_2))
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := (LevelN_append n63_l5_0 (LevelN_append n63_l5_1 n63_l5_2))
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 25 = n63_d5.length := by decide +kernel
def n63_d6_0 : List (List Nat) := [[w48,w111,w124,w140,w163],[w90,w103,w111,w124,w140,w163],[w40,w90,w111,w124,w140,w163],[w90,w108,w111,w124,w140,w163],[w13,w90,w111,w124,w140,w163],[w90,w111,w122,w124,w140,w163],[w90,w111,w124,w140,w163,w174],[w14,w90,w111,w124,w140,w163],[w44,w90,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 25) (nx := n63_x5) (hintWords 128 9 [0x4000,0xa00000000000009,0xa1424489122850a,0x2d58ac489122450a,0x1080400912244ae,0x414102040200500,0xb0a281021a1060c,0x3622c58d1ac06af,0x331a345020429903,0x10208135683468a,0x204082020000102,0xa2cd8103042c115,0x204281022a58117,0xa000430100dc115,0x33264c061418080,0xb30605b80409883,0x39140c18a14cc38a,0x306040830660c3a,0x376081030c0c000,0x3062c58306f0d83,0x3366c19f367851e,0x2b106c1bd060c503,0x3e14c50080200080,0x2042d020160c18a,0x215885020040c182,0x104041020008022,0x2050013f06e4134,0x2040c122042810a,0x2440810b042c102,0xa060018106081c1,0x2160d303100e103,0x264cddaa64eb5382,0x202093030608103,0x2904081430428100,0x3a52a972a1008582,0x3040813d]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 9 = n63_d6.length := by decide +kernel
def n63_d7_0 : List (List Nat) := [[w90,w111,w124,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_0 : LevelN true n63_T 7 n63_d7_0 :=
  levelStep_fast (nl := 9) (nx := n63_x6) (hintWords 64 10 [0x4004006b001040,0x4004004b001040,0x2ae2cb2cb2ad2ac,0xcf2c702cb2cb2af,0x2cb2cb]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7 : List (List Nat) := n63_d7_0
theorem n63_l7 : LevelN true n63_T 7 n63_d7 := n63_l7_0
def n63_x7 := toC16 n63_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len7 : 1 = n63_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 8 :=
  lowSearch n63_B n63_l7 (by decide +kernel)

def n114_T : Nat := 0x555555ee0a4e00e0
def n114_R : List Nat := [0,1,2,3,4,5]
def n114_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,5,13),(4,1,17),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_B : baseOK n114_T n114_R n114_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s0 : SliceProp true n114_R n114_T (0x2222222222222222,5,[4,2,5,3],false) :=
  mkSlice (w := 1) n114_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s1 : SliceProp true n114_R n114_T (0x3300330033003300,5,[4,5,2,0],false) :=
  mkSlice (w := 8) n114_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s2 : SliceProp true n114_R n114_T (0xffff0000ffff,7,[5,2,1,0,3],false) :=
  mkSlice (w := 0) n114_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s3 : SliceProp true n114_R n114_T (0xffff0000ffff0000,6,[1,3,5,2,0],false) :=
  mkSlice (w := 16) n114_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s4 : SliceProp true n114_R n114_T (0xffffffff,8,[1,0,4,3,2],false) :=
  mkSlice (w := 0) n114_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s5 : SliceProp true n114_R n114_T (0xf0f0f0f00000000,5,[1,3,4,0],false) :=
  mkSlice (w := 32) n114_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s6 : SliceProp true n114_R n114_T (0x8888888888888888,5,[4,2,5,3],false) :=
  mkSlice (w := 3) n114_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s7 : SliceProp true n114_R n114_T (0x505050505050505,6,[5,1,4,3],false) :=
  mkSlice (w := 0) n114_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s8 : SliceProp true n114_R n114_T (0x202020202020202,4,[4,3,5],false) :=
  mkSlice (w := 1) n114_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s9 : SliceProp true n114_R n114_T (0x5050505050505050,4,[5,1,4,3],false) :=
  mkSlice (w := 4) n114_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s10 : SliceProp true n114_R n114_T (0x55005500550055,5,[1,4,5,2],false) :=
  mkSlice (w := 0) n114_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s11 : SliceProp true n114_R n114_T (0x22002200220022,4,[2,5,4],false) :=
  mkSlice (w := 1) n114_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s12 : SliceProp true n114_R n114_T (0x555500005555,4,[5,1,2,3],false) :=
  mkSlice (w := 0) n114_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s13 : SliceProp true n114_R n114_T (0x22222222,4,[4,3,2],false) :=
  mkSlice (w := 1) n114_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s14 : SliceProp true n114_R n114_T (0x303030303030303,7,[4,3,5,0],false) :=
  mkSlice (w := 0) n114_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s15 : SliceProp true n114_R n114_T (0xc0c0c0c0c0c0c0c,7,[4,3,5,0],false) :=
  mkSlice (w := 2) n114_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s16 : SliceProp true n114_R n114_T (0x3030303030303030,5,[5,3,4,0],false) :=
  mkSlice (w := 4) n114_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s17 : SliceProp true n114_R n114_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true) :=
  mkSlice (w := 6) n114_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s18 : SliceProp true n114_R n114_T (0x33003300330033,7,[5,2,0,4],false) :=
  mkSlice (w := 0) n114_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s19 : SliceProp true n114_R n114_T (0xcc00cc00cc00cc,5,[2,5,4,0],false) :=
  mkSlice (w := 2) n114_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s20 : SliceProp true n114_R n114_T (0xcc00cc00cc00cc00,5,[4,5,2,0],false) :=
  mkSlice (w := 10) n114_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s21 : SliceProp true n114_R n114_T (0x333300003333,6,[5,2,0,3],false) :=
  mkSlice (w := 0) n114_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s22 : SliceProp true n114_R n114_T (0xcccc0000cccc,4,[5,2,0,3],false) :=
  mkSlice (w := 2) n114_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s23 : SliceProp true n114_R n114_T (0x33000000330000,4,[5,2,0],false) :=
  mkSlice (w := 16) n114_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s24 : SliceProp true n114_R n114_T (0xcccc0000cccc0000,5,[0,2,3,5],true) :=
  mkSlice (w := 18) n114_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s25 : SliceProp true n114_R n114_T (0x33333333,5,[0,4,3,2],false) :=
  mkSlice (w := 0) n114_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s26 : SliceProp true n114_R n114_T (0xcccccccc,6,[4,0,3,2],false) :=
  mkSlice (w := 2) n114_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s27 : SliceProp true n114_R n114_T (0x303030300000000,4,[3,4,0],false) :=
  mkSlice (w := 32) n114_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s28 : SliceProp true n114_R n114_T (0xf000f000f000f,7,[1,4,5,0],false) :=
  mkSlice (w := 0) n114_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s29 : SliceProp true n114_R n114_T (0xf000f000f000f0,5,[1,5,0,4],false) :=
  mkSlice (w := 4) n114_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s30 : SliceProp true n114_R n114_T (0x300030003000300,4,[4,5,0],false) :=
  mkSlice (w := 8) n114_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s31 : SliceProp true n114_R n114_T (0xf0f00000f0f,5,[5,1,0,3],false) :=
  mkSlice (w := 0) n114_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s32 : SliceProp true n114_R n114_T (0xf0f00000f0f0,5,[5,1,0,3],false) :=
  mkSlice (w := 4) n114_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s33 : SliceProp true n114_R n114_T (0xf0f00000f0f0000,5,[1,3,0,5],false) :=
  mkSlice (w := 16) n114_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s34 : SliceProp true n114_R n114_T (0xf0f0f0f0,4,[1,0,4,3],false) :=
  mkSlice (w := 4) n114_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s35 : SliceProp true n114_R n114_T (0xf0f0f0f000000000,5,[1,3,4,0],false) :=
  mkSlice (w := 36) n114_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s36 : SliceProp true n114_R n114_T (0xff000000ff0000,5,[1,5,2,0],false) :=
  mkSlice (w := 16) n114_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s37 : SliceProp true n114_R n114_T (0x3300000033000000,4,[5,2,0],false) :=
  mkSlice (w := 24) n114_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s38 : SliceProp true n114_R n114_T (0xff00ff,6,[1,0,2,4],false) :=
  mkSlice (w := 0) n114_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s39 : SliceProp true n114_R n114_T (0xf000f00000000,4,[1,0,4],false) :=
  mkSlice (w := 32) n114_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s40 : SliceProp true n114_R n114_T (0xffff0000,4,[1,0,3,2],false) :=
  mkSlice (w := 16) n114_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_s41 : SliceProp true n114_R n114_T (0xf0f00000000,4,[1,0,3],false) :=
  mkSlice (w := 32) n114_B n43_B n43_L (by decide +kernel)
def n114_Z : List SliceD := [(0x2222222222222222,5,[4,2,5,3],false),(0x3300330033003300,5,[4,5,2,0],false),(0xffff0000ffff,7,[5,2,1,0,3],false),(0xffff0000ffff0000,6,[1,3,5,2,0],false),(0xffffffff,8,[1,0,4,3,2],false),(0xf0f0f0f00000000,5,[1,3,4,0],false),(0x8888888888888888,5,[4,2,5,3],false),(0x505050505050505,6,[5,1,4,3],false),(0x202020202020202,4,[4,3,5],false),(0x5050505050505050,4,[5,1,4,3],false),(0x55005500550055,5,[1,4,5,2],false),(0x22002200220022,4,[2,5,4],false),(0x555500005555,4,[5,1,2,3],false),(0x22222222,4,[4,3,2],false),(0x303030303030303,7,[4,3,5,0],false),(0xc0c0c0c0c0c0c0c,7,[4,3,5,0],false),(0x3030303030303030,5,[5,3,4,0],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true),(0x33003300330033,7,[5,2,0,4],false),(0xcc00cc00cc00cc,5,[2,5,4,0],false),(0xcc00cc00cc00cc00,5,[4,5,2,0],false),(0x333300003333,6,[5,2,0,3],false),(0xcccc0000cccc,4,[5,2,0,3],false),(0x33000000330000,4,[5,2,0],false),(0xcccc0000cccc0000,5,[0,2,3,5],true),(0x33333333,5,[0,4,3,2],false),(0xcccccccc,6,[4,0,3,2],false),(0x303030300000000,4,[3,4,0],false),(0xf000f000f000f,7,[1,4,5,0],false),(0xf000f000f000f0,5,[1,5,0,4],false),(0x300030003000300,4,[4,5,0],false),(0xf0f00000f0f,5,[5,1,0,3],false),(0xf0f00000f0f0,5,[5,1,0,3],false),(0xf0f00000f0f0000,5,[1,3,0,5],false),(0xf0f0f0f0,4,[1,0,4,3],false),(0xf0f0f0f000000000,5,[1,3,4,0],false),(0xff000000ff0000,5,[1,5,2,0],false),(0x3300000033000000,4,[5,2,0],false),(0xff00ff,6,[1,0,2,4],false),(0xf000f00000000,4,[1,0,4],false),(0xffff0000,4,[1,0,3,2],false),(0xf0f00000000,4,[1,0,3],false)]
theorem n114_Z_ok : ∀ s ∈ n114_Z, SliceProp true n114_R n114_T s := by
  simp only [n114_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n114_s0
  · exact n114_s1
  · exact n114_s2
  · exact n114_s3
  · exact n114_s4
  · exact n114_s5
  · exact n114_s6
  · exact n114_s7
  · exact n114_s8
  · exact n114_s9
  · exact n114_s10
  · exact n114_s11
  · exact n114_s12
  · exact n114_s13
  · exact n114_s14
  · exact n114_s15
  · exact n114_s16
  · exact n114_s17
  · exact n114_s18
  · exact n114_s19
  · exact n114_s20
  · exact n114_s21
  · exact n114_s22
  · exact n114_s23
  · exact n114_s24
  · exact n114_s25
  · exact n114_s26
  · exact n114_s27
  · exact n114_s28
  · exact n114_s29
  · exact n114_s30
  · exact n114_s31
  · exact n114_s32
  · exact n114_s33
  · exact n114_s34
  · exact n114_s35
  · exact n114_s36
  · exact n114_s37
  · exact n114_s38
  · exact n114_s39
  · exact n114_s40
  · exact n114_s41
def n114_C : List (Nat × List (Nat × Nat × Nat)) := [(17,[]),(3,[(2,0,4)]),(3,[(2,0,1)]),(34,[]),(0,[]),(22,[]),(40,[]),(6,[]),(5,[]),(28,[(1,0,3)]),(28,[(2,0,3)]),(16,[]),(19,[]),(1,[]),(31,[]),(3,[]),(25,[]),(28,[]),(7,[]),(26,[]),(15,[]),(14,[]),(2,[]),(32,[]),(13,[]),(28,[(1,1,3)]),(36,[]),(4,[]),(24,[]),(10,[]),(26,[(1,1,2)]),(20,[]),(2,[(1,2,3)]),(3,[(1,0,4)]),(37,[]),(36,[(1,0,3)]),(28,[(1,0,3),(1,1,3)]),(12,[]),(8,[]),(26,[(1,0,1)]),(11,[]),(31,[(1,1,2)]),(24,[(2,0,1)]),(29,[(1,0,2)]),(35,[(1,0,3)]),(26,[(2,0,1),(1,3,4)]),(28,[(2,1,3),(1,0,3)]),(26,[(2,0,1)]),(32,[(1,1,2)]),(41,[(1,0,1)]),(5,[(1,0,3)]),(0,[(1,1,2)]),(11,[(1,0,1)]),(28,[(1,0,3),(1,2,3)]),(39,[(1,0,1)]),(1,[(1,1,2)]),(19,[(1,0,1)]),(10,[(1,2,3)]),(16,[(1,1,2)]),(24,[(1,1,3)]),(26,[(1,0,2)]),(25,[(2,0,2)]),(24,[(2,1,3)]),(26,[(3,2,3)]),(37,[(1,0,1)]),(1,[(3,1,2)]),(3,[(1,0,4),(3,1,5)]),(19,[(2,2,3)]),(28,[(1,0,3),(2,1,3)]),(2,[(1,2,3),(3,4,5)]),(2,[(2,2,4),(1,3,5)]),(25,[(1,1,2)]),(28,[(2,1,2),(1,0,3)]),(1,[(2,0,1)]),(20,[(1,1,2)]),(9,[]),(5,[(2,0,3)]),(32,[(2,1,2)]),(26,[(2,0,2)]),(20,[(3,1,2)]),(26,[(0,0,3)]),(15,[(2,0,2)]),(15,[(1,0,2)]),(26,[(3,0,3)]),(7,[(2,0,2)]),(2,[(2,2,3)]),(20,[(2,0,1)]),(5,[(1,0,3),(1,1,2)]),(36,[(2,0,3)]),(28,[(1,0,3),(1,1,2)]),(23,[]),(18,[]),(28,[(2,0,3),(1,1,3)]),(21,[]),(35,[(2,0,3)]),(27,[]),(28,[(2,0,3),(1,2,3)]),(41,[(2,0,1)]),(39,[(2,0,1)]),(4,[(2,0,1)]),(18,[(1,0,1)]),(38,[(2,0,1)]),(21,[(1,0,1)]),(29,[(2,0,2)]),(23,[(1,0,1)]),(4,[(3,2,4),(2,0,1)]),(28,[(3,1,2),(2,0,3)]),(29,[]),(35,[]),(26,[(2,1,3)]),(28,[(1,2,3)]),(41,[]),(3,[(3,3,4)]),(36,[(3,2,3)]),(4,[(2,1,4)]),(6,[(1,1,2)]),(36,[(1,1,2)]),(0,[(1,0,3),(1,1,2)]),(14,[(1,0,1)]),(5,[(1,1,2)]),(39,[]),(0,[(1,1,2),(3,3,4)]),(28,[(3,1,3)]),(28,[(0,2,3)]),(0,[(1,0,3)]),(2,[(1,3,4)]),(3,[(1,1,4)]),(6,[(1,0,3)]),(27,[(1,0,1)]),(28,[(2,1,2)]),(28,[(3,2,3)]),(38,[]),(13,[(3,0,1)]),(29,[(1,1,2)]),(26,[(2,1,2)]),(28,[(2,2,3)]),(28,[(0,1,3)]),(31,[(1,1,3)]),(32,[(1,1,3)]),(6,[(1,0,3),(1,1,2)]),(32,[(2,1,3)]),(2,[(1,2,4)]),(2,[(2,2,4)]),(24,[(1,0,2)]),(30,[]),(26,[(0,0,1)]),(28,[(0,1,3),(1,2,4)]),(18,[(0,2,3)]),(5,[(1,0,1)]),(14,[(0,0,3)]),(41,[(1,0,2)]),(28,[(2,1,3)]),(13,[(1,0,1)]),(38,[(0,1,3)]),(1,[(0,0,3)]),(14,[(0,0,3),(1,0,1)]),(4,[(0,1,2)]),(3,[(1,0,1)]),(6,[(2,1,2)]),(33,[]),(31,[(0,0,2)]),(28,[(1,1,3),(0,2,4)]),(36,[(3,1,2)]),(0,[(2,1,2)]),(2,[(1,0,3)]),(32,[(1,0,2)]),(28,[(3,1,3),(1,0,4)]),(32,[(2,1,3),(1,2,4)]),(40,[(2,0,2)]),(19,[(2,0,1)]),(38,[(2,1,3)]),(5,[(2,0,1)]),(5,[(2,0,1),(1,1,2)]),(28,[(3,1,3),(2,2,4)]),(5,[(3,1,2)]),(1,[(3,0,3)]),(35,[(1,0,1)]),(28,[(2,1,3),(1,2,4)]),(28,[(2,1,3),(2,2,4)]),(35,[(2,0,1)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(3,0,3)]),(6,[(1,1,2),(1,0,3)]),(28,[(0,1,2)]),(28,[(3,1,2)]),(35,[(2,0,1),(1,1,2)]),(31,[(2,1,3)]),(0,[(3,0,3)]),(28,[(1,2,3),(0,1,4)]),(41,[(2,0,2)]),(35,[(1,1,2)]),(28,[(3,2,3),(1,0,4)]),(3,[(2,0,1),(1,4,5)]),(3,[(2,0,1),(3,4,5)]),(26,[(0,1,3)]),(36,[(0,2,3),(1,1,4)]),(18,[(1,0,1),(0,3,4)]),(28,[(1,1,2)]),(18,[(3,0,3)]),(38,[(1,0,1),(3,2,4)]),(21,[(3,1,2)]),(8,[(1,0,1)]),(28,[(1,0,3),(3,1,4)]),(38,[(1,0,1),(3,3,4)]),(38,[(1,0,1)]),(28,[(1,0,3),(0,2,3)]),(28,[(0,2,3),(1,0,3)]),(38,[(0,1,3),(1,0,1)]),(13,[(3,1,2)]),(21,[(1,0,1),(3,3,4)]),(28,[(1,0,3),(0,1,3)]),(28,[(0,1,3),(1,0,3)]),(21,[(0,2,3)]),(28,[(1,1,2),(1,0,3)]),(38,[(0,2,3)]),(5,[(1,1,2),(2,0,1)]),(25,[(3,2,3)]),(38,[(2,2,3)]),(28,[(0,1,3),(1,0,4)]),(3,[(3,3,4),(2,0,1)]),(3,[(2,0,1),(3,3,4)]),(35,[(1,1,2),(2,0,1)]),(4,[(1,2,4)]),(26,[(2,0,3)]),(4,[(2,2,4)]),(3,[(0,3,4),(1,2,5)]),(31,[(2,0,3)]),(26,[(3,1,3)]),(32,[(3,0,3)]),(38,[(3,1,3),(2,2,4)]),(38,[(3,1,3)]),(4,[(0,2,4)]),(4,[(1,2,4),(3,3,5)]),(4,[(3,2,4)]),(2,[(3,0,4)]),(1,[(3,2,3)]),(2,[(3,3,4)]),(24,[(1,2,3)]),(2,[(1,0,4)]),(1,[(1,0,1)]),(2,[(2,0,3)])]
def n114_t : Tabs := (n114_C.map (mkCut true n114_Z),[],[[]],[5,6,7,17,18,19,22,25,27,33,34,35,37,38,39,40,42,44,46,48,50,52,54,56,58,60,62],[0,1,2,3,4,8,9,10,11,12,13,14,15,16,20,21,23,24,26,28,29,30,31,32,36,41,43,45,47,49,51,53,55,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_tp : TabsP true n114_R n114_T n114_t :=
  mkTabsP (cutsGood n114_Z_ok (by decide +kernel)) (by decide +kernel)
def n114_PM : List Nat := [32,64,0x80,0x20000,0x40000,0x80000,0x400000,0x2000000,0x8000000,0x200000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n114_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x100000,0x200000,0x800000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x1000000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n114_C16 := toC16 n114_t.cuts
def n114_K16 := toC16 (n114_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_cfg : DagCfg true n114_R n114_T n114_E n114_t 241 241 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n114_PM n114_QM n114_C16 n114_K16 := mkDagCfg n114_B n114_tp (by decide +kernel)
def n114_d4_0 : List (List Nat) := [[w10,w87,w97,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l4_0 : LevelN true n114_T 4 n114_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0xa7]) n114_cfg (LevelN_nil true n114_T 3) rfl rfl (by decide +kernel)
def n114_d4 : List (List Nat) := n114_d4_0
theorem n114_l4 : LevelN true n114_T 4 n114_d4 := n114_l4_0
def n114_x4 := toC16 n114_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len4 : 1 = n114_d4.length := by decide +kernel
def n114_d5_0 : List (List Nat) := [[w24,w90,w163,w178,w183,w192],[w20,w90,w163,w177,w180,w192],[w20,w90,w163,w177,w192],[w90,w140,w163,w177,w182,w192],[w38,w86,w97,w163,w180,w183],[w87,w97,w163,w180,w183,w192],[w31,w87,w97,w163,w183],[w17,w87,w97,w140,w163,w183],[w86,w97,w163,w180,w183,w192],[w9,w90,w97,w163,w180,w192],[w90,w97,w163,w178,w183,w192],[w10,w90,w97,w163,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l5_0 : LevelN true n114_T 5 n114_d5_0 :=
  levelStep_fast (nl := 1) (nx := n114_x4) (hintWords 256 8 [0xb6b475758b3d3b38,0xb8b7acac7578b4b4,0xb0bf12bf13aa7bd,0xf133797979cda7a7,0xf13a3acfa7]) n114_cfg n114_l4 n114_len4 rfl (by decide +kernel)
def n114_d5_1 : List (List Nat) := [[w90,w96,w163,w180,w183,w192],[w10,w20,w87,w90,w163,w183],[w90,w95,w163,w180,w183,w192],[w9,w90,w92,w111,w140,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l5_1 : LevelN true n114_T 5 n114_d5_1 :=
  levelStep_fast (nl := 1) (nx := n114_x4) (hintWords 256 8 [0xc38cf1]) n114_cfg n114_l4 n114_len4 rfl (by decide +kernel)
def n114_d5 : List (List Nat) := (n114_d5_0 ++ n114_d5_1)
theorem n114_l5 : LevelN true n114_T 5 n114_d5 := (LevelN_append n114_l5_0 n114_l5_1)
def n114_x5 := toC16 n114_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len5 : 16 = n114_d5.length := by decide +kernel
def n114_d6_0 : List (List Nat) := [[w24,w90,w163,w180,w183,w192],[w24,w31,w90,w163,w183,w192],[w24,w90,w140,w162,w163,w183,w192],[w24,w66,w124,w163,w183],[w6,w24,w90,w124,w180,w183],[w9,w90,w120,w140,w163,w192],[w90,w120,w140,w163,w178,w183,w192],[w31,w90,w120,w140,w162,w163,w183],[w90,w119,w140,w163,w183,w192],[w33,w90,w120,w163,w183,w192],[w90,w111,w154,w163,w178,w183,w192],[w90,w111,w140,w163,w165,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_0 : LevelN true n114_T 6 n114_d6_0 :=
  levelStep_fast (nl := 16) (nx := n114_x5) (hintWords 256 8 [0x3838380038383a09,0x34183b33333b3b39,0x3b2b3b363b38383c,0x93e3bf13d3b133d,0x383838380b0b0038,0x3838383d3b3b3333,0x2b412b402b393f36,0xd04040404403837,0xd4342421c430d43,0x404040404430d43,0x404044204420404,0x441c42421c040404,0x1c421c4444441844,0x452b2b1d450c0c42,0x361c1c474642421c,0x4c323233333d3d48,0x3b38f1323b373b3b,0x330000403b383210,0x2b00004b4b3200,0x3200000030303b00,0x4b4b32004c002b00,0x3a00320030000000,0x6b6b]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_1 : List (List Nat) := [[w90,w111,w140,w163,w166,w183,w192],[w90,w151,w158,w163,w183,w192],[w90,w151,w159,w163,w183,w192],[w90,w140,w158,w163,w171,w183,w192],[w90,w140,w158,w163,w169,w183,w192],[w22,w90,w140,w163,w183,w192],[w20,w90,w140,w163,w169,w183,w192],[w11,w20,w90,w180,w183,w192],[w90,w93,w140,w158,w163,w183],[w20,w90,w163,w180,w191,w192],[w20,w90,w124,w163,w177,w180,w183],[w20,w90,w124,w163,w177,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_1 : LevelN true n114_T 6 n114_d6_1 :=
  levelStep_fast (nl := 16) (nx := n114_x5) (hintWords 256 8 [0x338c8a0b8b8b3937,0x378c8b8b39378989,0x3800333394108989,0xa8383333a7a73838,0x1040a6a9403838a8,0xa88ca8a8a838a8ab,0xa8aca8a878a8a8a8,0xa875a8a8a8983939,0x333333337aa8a8a8,0x7575757533339494,0xa8a875757575b4b4,0xacac757585b57578,0x117878b4b4f3b4f2,0x7c7ca87cf27c7f75,0x78bcb9b97c7c7f7c,0xacaca8a8bcbcf3]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_2 : List (List Nat) := [[w90,w111,w140,w163,w177,w180,w192],[w90,w111,w140,w163,w177,w192],[w90,w124,w140,w163,w177,w182,w183],[w21,w90,w124,w163,w180,w183],[w17,w87,w90,w140,w158,w163,w183],[w38,w90,w97,w163,w180,w183],[w12,w90,w97,w124,w180,w183],[w87,w97,w140,w163,w183,w192],[w90,w97,w163,w180,w183,w192],[w31,w90,w97,w163,w183,w192],[w17,w90,w97,w140,w163,w183,w192],[w86,w97,w124,w163,w180,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_2 : LevelN true n114_T 6 n114_d6_2 :=
  levelStep_fast (nl := 16) (nx := n114_x5) (hintWords 256 8 [0x3337575343433f2,0xf4f3bc75bc757878,0xf4b8b77777b46f34,0xc0c0cc1c004bd05,0xcbf78b9b91d1d0c,0x978c38a73acac0c,0x7c7c7c98c93a3a7c,0xbb7c7c7cf57c7ca7,0xc07cc0c0c098980c,0xc1c036c0c0c03a7c,0x7cc0c07c7cc0c07c,0xa72b2b0b0bca9898,0x183333333333cda7,0xf70b2b0b0b2bf60b,0xa7393a3a0bcef80b,0x98f6757598f9a739,0x3838989875759898,0xfcfbfacc3a3a3636,0xb38fc2b2b2b0909,0xb397979a7a70b0b,0xd10bd079790b0bf7,0xf8fc38a7330b090b,0xc07cc0c0c0d20dc1,0xd3c07cc0c093f5d3,0xc0cfd4c0c0c0d3f9]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_3 : List (List Nat) := [[w66,w97,w124,w163,w180,w183],[w90,w94,w97,w124,w163,w180,w183],[w90,w97,w124,w180,w183,w198],[w9,w90,w97,w124,w163,w180,w183],[w90,w96,w140,w163,w183,w192],[w20,w87,w90,w163,w180,w183,w192],[w20,w31,w87,w90,w163,w183],[w17,w20,w87,w90,w140,w163,w183],[w20,w86,w90,w163,w180,w183,w192],[w9,w20,w90,w163,w180,w192],[w20,w90,w163,w178,w180,w183,w192],[w20,w90,w163,w178,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_3 : LevelN true n114_T 6 n114_d6_3 :=
  levelStep_fast (nl := 16) (nx := n114_x5) (hintWords 256 8 [0xc07cc0c07c7cc07c,0xc07cc07c7c7cc07c,0x98c0c0c02e982ec0,0x47c1c0c07c7c7cc0,0x98d5c0c0c01dc0c0,0xc0c03ac05936c098,0xc0fac046c046c0c0,0x38003333a7a73333,0xb0b38fd33383338,0xa8f63afd0ba90b38,0xbfe3a788ca8118c,0xb0bf7390b0b0b39,0xfe6b6b6b386b0b0b,0xab11ab7b8c8cabab,0x3379abab798c8c79,0xf93aff78c38cf8fe,0x38a899a8a878a88c,0xa8baa8a8a8a875a8,0xa8bd37a837a837fa,0xaca8a878aca8a8a8,0x3afba878b7baa8a8,0x3aa8d6783a3a3a00,0x3aaca8acaca8ac3a,0x3ab7a8a8b7b7a8ac]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6_4 : List (List Nat) := [[w10,w20,w90,w163,w183,w192],[w90,w95,w124,w163,w180,w183],[w20,w90,w131,w163,w180,w183],[w67,w90,w111,w140,w163,w183,w192],[w10,w87,w90,w111,w140,w163,w183],[w33,w87,w90,w111,w163,w183],[w9,w86,w90,w111,w140,w163,w192],[w90,w92,w111,w140,w163,w180,w183],[w9,w66,w90,w111,w140,w163,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l6_4 : LevelN true n114_T 6 n114_d6_4 :=
  levelStep_fast (nl := 16) (nx := n114_x5) (hintWords 512 7 [0x2a150a8542a0003a,0x2a0f0a81d0e9f83a,0x2a150a8542a074fe,0x300fec1600e950d7,0x301b4ff6d301807f,0x1f1b67c3e35180c0,0xe874dc6e1f0f800,0x20068c6e371b878,0x2dfce10b8206633,0x389c40b25800006b,0x2c964b040201008,0x189608040202e17,0xdc76e41b8ec0c33,0x1806338039530e1,0x1dc001006]) n114_cfg n114_l5 n114_len5 rfl (by decide +kernel)
def n114_d6 : List (List Nat) := ((n114_d6_0 ++ n114_d6_1) ++ (n114_d6_2 ++ (n114_d6_3 ++ n114_d6_4)))
theorem n114_l6 : LevelN true n114_T 6 n114_d6 := (LevelN_append (LevelN_append n114_l6_0 n114_l6_1) (LevelN_append n114_l6_2 (LevelN_append n114_l6_3 n114_l6_4)))
def n114_x6 := toC16 n114_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len6 : 57 = n114_d6.length := by decide +kernel
def n114_d7_0 : List (List Nat) := [[w24,w90,w124,w154,w163,w183],[w90,w120,w130,w140,w163,w183],[w90,w120,w140,w163,w191,w192],[w24,w90,w140,w163,w183,w192],[w24,w90,w124,w163,w180,w183],[w6,w24,w90,w124,w140,w163,w183],[w90,w120,w140,w163,w180,w183,w192],[w27,w90,w120,w140,w163,w183,w192],[w90,w120,w140,w163,w183,w192,w197],[w31,w90,w120,w140,w163,w183,w192],[w90,w120,w140,w162,w163,w183,w192],[w90,w120,w140,w163,w183,w192,w200]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_0 : LevelN true n114_T 7 n114_d7_0 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 256 8 [0xc0d0c0404040404,0xc04040404040c0d,0xc0d0c0d0c0d0c0d,0x404040404040404,0x404040404040404,0x909090909040404,0x404040909091809,0x404041d04041c04,0x404041e18181e04,0x404040404000004,0x404040405040405,0x4000400000400,0x5000500280404,0x29002900040004,0x2918002900290005,0x2c2b052a2a050026,0x33332a052c052d2c,0x3333333333333333,0x3333123333333333,0x3334333333333333,0x3333333333333333,0x3435333333333333,0x3235333333333135,0x3231333333333632,0x3333333309333132,0x1338380b37093837,0x3838373837383709,0x38382b3837383837,0x3918390938371837,0x3913133934363918,0x938f13738182b2b,0x3813373837093837,0x363613f22b382b09,0x90909402b2bf313,0xc0d0c0d0d090c0d,0xc0c420c421c0c0d,0xc0d0c0c4204421c,0x1d1c090909090c0d,0x4421c1c1c1c4242,0x1d281df41c041c42,0x1c091c421c421c3c,0x909f109091c4242,0x1c1c421c0c0c4209,0x1c421c42131c42f5,0x1d0404450d0c0c45,0xd0d450c092b2b45,0x232345450c0c4545,0x4836481805051046,0x453648451cf51c49,0x39094a3b37362323,0x3b333b33123b4b3b,0xf1373b3b3b3c3418,0x3b3b003b003b3b3b,0x94a303030383038,0x103b2b3b363b3838,0xf710f6323b3213,0x4b333330093e3b00,0x38383b304a000030,0x3000003010323210,0x37374e313930374d,0x30383038304a4a30,0x2929303030363030,0x4b004b4b32004c,0x2b00180033000012,0x38000000000000,0x300030002b0000,0x9003200323000,0x4a2b33334b00,0x10303b3b3000002b,0x4a0b0b3838383232,0x4a2b2b2b393f362b,0x323230302b4af22b,0x2b4f2bf800380038,0x5031334b33300b0b,0x503000500030f350,0xf83030384a383050,0x3030103232100000,0x2929300000303232,0x4b004b4b32004c,0x2b00180033000012,0xf900000000,0x90038303b1300,0x30fa002b00,0x51003200320030,0]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_1 : List (List Nat) := [[w1,w90,w120,w140,w163,w183,w192],[w17,w90,w120,w140,w163,w183,w192],[w66,w120,w124,w140,w163,w183],[w6,w90,w120,w124,w140,w180,w183],[w9,w90,w120,w124,w140,w163,w183],[w90,w120,w124,w140,w163,w183,w186],[w27,w90,w120,w124,w140,w183,w198],[w69,w120,w124,w140,w163,w183],[w56,w90,w140,w163,w191,w192],[w17,w56,w90,w140,w163,w183,w192],[w90,w111,w140,w163,w187,w192],[w90,w111,w154,w163,w180,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_1 : LevelN true n114_T 7 n114_d7_1 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 256 8 [0x4b003300,0x3200300038002b00,0x4b32004c000052,0x2b00302b00002b,0x33333b0032003000,0x3b30383000003b30,0x3010323210000038,0x3b305453310b0b30,0x303232303b3b3040,0x210404303e003000,0x404040404040404,0x421040404040404,0x404040404040421,0x404040404040404,0x40404f40d040404,0x404040404042121,0x1c21211c430d0d43,0x21432e2e2e182e2e,0x211c0d430d432321,0x2b2b1c1c1d20211c,0x21211c200c050c05,0x1c1c1c1c48561c55,0x54836f5491c1c1c,0x404321010575705,0x321c00003225,0x2121050c05203232,0x1c2c321c4c212105,0x3232f63232321c0d,0x4250d4c21210d32,0x1f23232c320432,0x32003232320032,0x2332210c23322323,0x505210521050505,0x1c58232310102121,0x231c1c23231d2325,0xc30305936231c23,0x40421040405050c,0x404040404040404,0x404212104040404,0x404040404040404,0x404220404040404,0x3204040404042121,0x322c2121322c322c,0x212123322f322f32,0x32211c3632322323,0x3334333333333321,0x3333333333333333,0x3333333333333333,0x3333333333333333,0x60333333335f3333,0x6033333333616034,0x6133333333624c4c,0x3333330a33614c4c,0x33334b330b0b3333,0x104c4c4d374d674d,0x68300b0b4d104c4c,0x4c0b5469610b0b0b,0xb0b6a4c0b4c4d4c,0x6b6b6b0b0b002600,0x330803171717176b,0x800000808330308,0xb000b0b6b000b08,0x80003000b00,0x317171717000000,0x308000008030808,0x308000008030808,0x74374a0803000008,0x75374b374b393974,0xe3776373a373a75,0x770e4b1717370e37,0x376b6b78786b6b77,0x114137fb37]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_2 : List (List Nat) := [[w31,w90,w111,w154,w163,w183,w192],[w15,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w152,w163,w183,w192],[w90,w111,w140,w154,w162,w163,w183,w192],[w6,w90,w111,w124,w154,w180,w183],[w90,w111,w140,w163,w167,w183,w192],[w90,w111,w140,w163,w185,w192],[w90,w111,w140,w148,w163,w183,w192],[w19,w90,w111,w140,w162,w163,w183,w192],[w90,w124,w151,w158,w163,w183],[w90,w111,w140,w151,w163,w183,w192],[w90,w124,w151,w159,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_2 : LevelN true n114_T 7 n114_d7_2 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 256 8 [0x6b08004b6b6b6b4b,0x6b374a6b6b376b08,0xb370b6b3979796b,0x37080817170b37,0x33066b416b40006b,0x600130006060e06,0x606380674060b33,0xfc00000603060603,0x747406333306393b,0x330839397a067406,0x6b6b333333333300,0xb393313390033,0x6b6b6b006b083333,0x30808030e06060e,0xb506b7b406b3333,0x7d3339330e406b37,0x7d49057d056b6b1d,0x491a1a49567e7e49,0x8178804947494749,0x7484683b7777050e,0x6343306066b064b,0x7406000600337474,0x603060674060638,0x1906060000fd0306,0x378534374b344a4b,0x8086f4b6f4b854b,0x808080833080833,0x4a37856e376e3785,0x808080808084a37,0x808378537850808,0x808080808080808,0x808080808080808,0x6b4b4b4b08080808,0x6b4b4b4b336b0038,0x6b08003300336b6b,0xe06060e6b6b3300,0x308084b0810034b,0x340e0b506b876b4b,0x7f8a7f8950080e4b,0x50d057f7f1a7f0d,0x7f1d051a7f051d7f,0x5898a898a897f1d,0x8a89058989058a05,0x8d058d8d8a8889fe,0x51a1a05048e0d05,0x50505050d0d0d0d,0x1a051a05050d050d,0x334b884b374b374a,0xfe37373739393306,0x1337003337663737,0x170e0e0e000b3733,0x1717378837880e17,0x8033306060e1717,0xe0e170000170308,0x7f8f7f0d7f8a7f89,0x7f051d7f050d057f,0x8a897f1d7f1d058f,0x89058a0505898a89,0x8a9089ff8a890589,0xd058f8f050d8e0d,0xd050505050d0d0d,0x8f058f05050d05]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_3 : List (List Nat) := [[w90,w111,w151,w163,w183,w192],[w90,w111,w140,w163,w190,w192],[w85,w90,w140,w158,w163,w183,w192],[w85,w90,w111,w140,w180,w183,w192],[w90,w140,w158,w163,w173,w183,w192],[w90,w111,w124,w140,w163,w171,w183],[w28,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w163,w171,w183,w192],[w90,w111,w140,w144,w163,w183,w192],[w90,w111,w140,w163,w184,w192],[w11,w90,w140,w158,w163,w183,w192],[w22,w90,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_3 : LevelN true n114_T 7 n114_d7_3 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0x12c243725848944b,0x382e17072209637,0x5c246f259bcde4b,0xddfe371b85c2e17,0xdc1c170b8386e66,0x5c2e170b9286e4a,0xe46e390705c2e0e,0x5c1c170b85c2e37,0x382e0e0b8382e0e,0x6096124892c1c0e,0x5c1c92258e4965f,0x201033040201c17,0x201008040201033,0x3924783c1e0f092,0x201008040382e17,0x1e02e0e040201008,0x2010080405c1c17,0x201008040201008,0x201008040201008,0xe0e88a040201008,0x1ac708a453f86e8a,0x245140009801148a,0x1e1288a081cce664,0x8a098411494,0x1cd148a398e4728a,0x221228c45228e673,0x5c2e0603225128a,0x25c2e6b1c05c2e38,0x1dcee173b9e0ee17,0xe46633440e47239,0x22130884405c2e39,0x1bd3288378381c66,0x1cd1473198cc1c0e,0xcc6633199cce673,0x1cc00733a1cce638,0x1cd2894081cce800,0x94329e398000100,0x1010a0500cc6625,0x2846633198cc0a00,0x2842e000200008a1,0x1816170003c0c06,0x301a0c5085c0006,0x200606000180a25,0xcc7033199ac0608,0x181c06030cc0000,0xdc06080400c7006,0xcc6637251d00000,0x18e874198cce839,0x603019510dce806,0xcc6600198202e17,0x6618800cc6633,0xe06e38198cc0033,0x180006041002e37,0x1806080400c0c06,0x12ce8372505d4206,0x1d07239198386617,0x1d066133a0006674,0x1d00c0603018000b,0x20060e030187037,0x2886e00001d00608,0x17c303b090ec967a,0x180ca53a12c7274,0xcc0c08198200ca5,0x1e07674040201008,0x2940c06529d0f078,0x201008030201006,0x1e14a063c0194a08,0x201008030201006,0x181006030180c08,0x200c08040180c08,0xe0e8741c2291408,0xece80009800e874,0x1e12874081cce664,0x7409840e894,0x228e673450e47701,0x288e8741d9d0e673,0x30080402010187a,0x1c180206030180c,0x30040202030180c,0x29808a606030180c,0x683404060101804,0x74081d0d0100402,0x8340c060301804,0x2994d02532983402,0x804020600818a6,0x68180c06030180c,0x83402]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_4 : List (List Nat) := [[w11,w20,w90,w140,w163,w183,w192],[w11,w20,w90,w124,w180,w183],[w90,w111,w140,w163,w169,w183,w192],[w11,w90,w111,w140,w180,w183,w192],[w11,w27,w90,w111,w140,w183,w192],[w90,w130,w140,w158,w163,w183],[w90,w111,w140,w163,w183,w193],[w4,w90,w111,w140,w163,w183],[w90,w111,w140,w147,w163,w183,w192],[w63,w90,w140,w158,w163,w183,w192],[w90,w93,w111,w140,w163,w183],[w64,w90,w111,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_4 : LevelN true n114_T 7 n114_d7_4 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0xcce838810e0e833,0xe0e8741c231180b,0x2acf0ab3a0406633,0x40d56ab3a0402074,0x23154183a0ec7239,0x2a0e83319a306633,0x1e944403a1d15104,0x804a80600804a8,0xe804a8470080402,0x2a150025400804a8,0x95078542a004a8,0x1f03a7c0e9f0f8a8,0x2a150023d1f0f47c,0x1f0f4a83e2615002,0x950a801008f87a,0x2a004a80e9f15002,0x1e8f5043d2a004a8,0x12c96a8542a150a8,0x12c6617000382e17,0x67038085c964b,0x5c6e38258e00033,0x180c06000181040,0x20104b04040064b,0x5c0c17568180c03,0x187006030180c06,0x1e00c06358180c06,0xe4723b031dc0c06,0x187206198180c74,0x182f043a0ece874,0x1d0f406030180c06,0xe070743a0381c17,0x2b95c74571e15c74,0xe47239030186633,0x381c170b9d0e839,0x1c0807020000007,0x100800020000e04,0x1c08070281c0805,0x448011204,0x2240089000140000,0x1008003c224d600,0x2c0e205389c40a04,0x1c000500014d6b0,0x1c40ab0028000e00,0x1ac1633000600033,0xcc2e33070ccd633,0x206603040cc6603,0x6608198000008,0xcc00330002c666b,0x200000198000600,0x5c2e0e040000000,0x20100304020060e,0x201003040200000,0x200608000001003,0xd46035180c1008,0x200608018200608,0x28c10080180c1003,0x28cd62651a8c4ca3,0xd460e518394678,0x28cf09e5180c10a3,0xd3ca34f28d3c78,0x381c0e0700d4608,0x201003018201003,0x187033198dc9403,0xcc66331c85c666b,0xcc00330c0dc6637,0x25c6e0e070cc6600,0x400637070180c0e,0x2e03040206e08,0x1cce673070382e00,0x1cc0000398e0e637,0x1cc20944a1cd1473,0x4151473001ac0073,0xcd1473399cc6633,0x2253c33199cd1433,0x6066331985c6617,0xcc3033590606633,0xcc666f1985c660e,0xcce673198cc666f,0x5c2e0e0b85c2e17,0xcc100e0405c2e0e,0xcce61819c14e633,0x1cc6673199cc6673,0x2c8deb20705c2e0e,0xc1c170705c1c6f,0x38069e01a8c06a3,0xc1c030700c1c03,0x28c0608018200603,0x28d2e2651a8c4ca3,0x981ca3070394697,0x279460337a8c06a3,0x28d3ca34f25d4697,0x381c0351a78069e,0xc06974b80c1c0e,0xc1c0e]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_5 : List (List Nat) := [[w90,w140,w158,w163,w191,w192],[w20,w90,w140,w163,w191,w192],[w20,w90,w124,w163,w180,w183,w191],[w20,w30,w90,w124,w163,w183],[w87,w111,w140,w163,w191,w192],[w68,w111,w140,w163,w191,w192],[w90,w111,w140,w163,w180,w191,w192],[w90,w111,w124,w140,w163,w177,w180,w183],[w90,w111,w124,w140,w163,w177,w183],[w21,w90,w124,w140,w163,w183],[w2,w20,w90,w124,w163,w180,w183],[w90,w111,w124,w140,w163,w176,w180,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_5 : LevelN true n114_T 7 n114_d7_5 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0xcc6673199cc6673,0xcce633398cc6673,0x2506678399cce633,0x1b90a33198cce633,0x214e633199ccdc85,0x1cce67339a152894,0x2512873398cc6673,0x250f073198cce673,0xcd283308a50f094,0xcc6633198cc6673,0xcc6633199cc6633,0xcc6633198cc6633,0xcc6633198cc6633,0xcc6633198cc6633,0x2146633198ccf033,0xcc666e372160c6e,0x2acdc85198cc6633,0xcc6633199e10aab,0xcc22333c2ad5678,0x1f0f87c3e0cc6633,0x1f0f87c3e1f0f87c,0x2a150a83e2a0f87c,0x1b8dd063c1b972b9,0x2b0dcbb1d1f0f8ba,0x2a0f8a8471f174ac,0x1f151083e41c047c,0x10087c41008f8a8,0x100804020100804,0x100804020100804,0x100804020100804,0x2cd5604020100804,0x81a020683556b3,0x10083d55aac7a0d,0x100804020100804,0x2cd56b3558100804,0xf5566e559e156ab,0x1cc2473198f556ab,0x2950a4b1ca14be33,0xcc101204294966f,0x1e06678398cc6633,0xcc6673199cc6673,0x2941033040cc6633,0x206633042950a78,0xcc6608040201008,0x1bc1008040201008,0xcc6633198206608,0xcc6633198cc6633,0xcc6633198cc6633,0x1cc6633040cc6633,0xcc6633198cc6633,0xcc6633198cc6633,0xcc66a5429e14a33,0xcc1008040206633,0x201008040cc6633,0xd06633198cc6633,0xcc96391c9d4ea34,0x1d4f07803018664b,0xcce633831b8ea6e,0x2954aa542a950a73,0x1dcf07842a14ea75,0xccf033851e21277,0x44f008041e0f033,0x1f01d09068320e0e,0x1f0f828140100c0e,0x1f1787c01818080f,0x100f0b0001210bc,0x10be5f0000828,0x2f1790a3c2f00008,0x14f804071bc1c04,0x1dc0c0503014ee77,0x101803040200677,0x3018ab060100804,0x300e0c55aac180c,0x10180c06030180c,0x116604558315604,0x74081d02030080c,0x315604558102004,0x2ad66ab59aac18ab,0x3018ab5faacf0ab,0x2ad560c06030190c,0x74f81055aac200c,0x2a01a7c0e832180c,0x2e958ba1d0e974a8,0x757402542b1508e,0x743a7c3e26150a8,0x2a03a1d5e81d7a98,0x208f0b95caa0f87c,0x382e98562b10482,0x83b8180a0c]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_6 : List (List Nat) := [[w87,w90,w140,w158,w163,w183,w192],[w68,w90,w140,w158,w163,w183,w192],[w90,w140,w158,w162,w163,w183,w192],[w17,w90,w140,w158,w163,w183,w192],[w38,w90,w97,w140,w163,w183],[w12,w90,w97,w124,w140,w163,w183],[w90,w97,w140,w163,w183,w192],[w90,w97,w124,w163,w180,w183],[w90,w97,w124,w140,w163,w183,w198],[w20,w87,w90,w140,w163,w183,w192],[w20,w90,w163,w180,w183,w192],[w20,w31,w90,w163,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_6 : LevelN true n114_T 7 n114_d7_6 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0xe4706b358e00000,0x19184390004c0039,0x250f610451d0e88a,0x1cce673399cd2811,0x1e12873452287239,0x2ce600001cce694,0x434d66b611acd60b,0x1ccd67300000d67b,0x1d0e67300000e638,0xcd2873398cd1473,0xcc666b39840e694,0xcd28734a0cce68a,0x2786633001cc0073,0x1cc727345310a06b,0xe0d6380582ca078,0xa000451ad148a,0x22820944a0400000,0x228000045251288a,0xe11473399d11289,0x22800003a0e0e88a,0x22820944a0400000,0x22a1a533c1a0768a,0x228008a4a250160b,0x100804022294400,0x30160c058101204,0x984c0b1302c4c0b,0x1008040231c300b,0x3200804060100804,0x100804020100804,0x101804020100804,0x100804020100804,0x30180c870301804,0x6030c706030180c,0x8c08040201008c7,0x2c16230208c8c04,0x10080c060301809,0x1008040808c6c10,0x10080402010460c,0x100804118300804,0x43d800c650603004,0x2c163311b2c18c0,0xe46609048246638,0xcc2018198e46666,0xce2039198cc7233,0xe012331c060660b,0x406618198606609,0x603033198d86633,0x4441238198601633,0x4070091c0241238,0x42242b0582c1238,0x44c160b330406c36,0x241a0d3e0241209,0x3008c1d231f0127c,0x302281d231f03ac0,0x1f03a7c0ec54f8c0,0x118f90e049f01209,0x3022c7c87b01805d,0x118f8983e330f8c0,0x30012092330012c0,0x2413110482412c0,0x45d8046060318009,0x30230c066300ba46,0x7446231188c2010,0x104604118103a23,0x8c08181188c30d5,0x2c460b049646c04,0x8c18236045d8023,0x4020230808c460c,0x464720b1988c8c10,0x440720b0582c1633,0xcc160b3582c160b,0xe0d66b1c2ad5633,0x2acf610461d0e88c,0xcc6633198cd5611,0xcd5678558cd188c,0x2cd71a19aad5633,0x1ee380b8d82cd60b,0x260ec3a88a60740b,0xe8ec8c541d9503a,0x11d50131baa026a8,0xe8743a41aa07476,0x23208a854199183a,0x418f0a84c2a1511d,0x260743a8d20d5078,0x2a0f0a8541acd6a8,0xe8743a542315078,0x2a23ca85420d50a8,0x4642a81d2a2411f,0x2d560b0582c2211,0x2c160b8902c160b,0x2d560b0582c160b,0x2ac16ab0582c16ab,0x230d66b359ac160b,0x2adb08c909acd66b,0x341180b3582db0ab,0x361567855b611840,0x2c16ab55c6c1683,0x2ada20b6c2ad56d8,0x16115582c16ab]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_7 : List (List Nat) := [[w17,w20,w90,w140,w163,w183,w192],[w20,w86,w90,w124,w163,w180,w183],[w20,w66,w90,w124,w163,w180,w183],[w20,w90,w124,w180,w183,w198],[w9,w20,w90,w124,w163,w180,w183],[w8,w90,w111,w140,w163,w192],[w70,w111,w124,w140,w163,w183],[w33,w90,w111,w124,w163,w183],[w90,w111,w140,w163,w188,w192],[w90,w111,w140,w153,w163,w183,w192],[w90,w111,w140,w163,w172,w183,w192],[w87,w90,w111,w140,w163,w180,w183,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_7 : LevelN true n114_T 7 n114_d7_7 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0xcc66741982c1633,0x1d1508c358e1508c,0x2ad561055aac7121,0x228160b8982d1810,0x2a0171c6c9e0160b,0x2ad18ab5582c16a8,0x74187c05a89560b,0x741a0c47034f922,0x34040d010341b14,0x221743a1d2e950a8,0x804a8012a11c02,0x221501d3c2a0047c,0x2a15002012a004a8,0x804888ea20047c,0x1f0f87c01265a802,0x8f87c8a9f0f87c,0x1f0f8a8541f0047c,0x822ba3e1f2463a,0x238047c540095002,0x1f1507c3c2a0047c,0x9507c012a004a8,0x92e984b80804a8,0x11e2e9823a600402,0x9ae476eb5d305a,0x2a1aed75400950a8,0x2b01802540095002,0x950a8012b172b9,0x2a03a02542b158a8,0x950a80100804a8,0x950c5561e158a8,0x9503a012a004a8,0x2a004a85400950a8,0x1f0048e542a004a8,0x2a0f8a80eaa018a8,0x23950a8540e950ba,0x2a150a8012a150a8,0x2a01aa806c6150a8,0x2a102b9542a17a0d,0x2a150a8542a1511e,0x2a150a8542a15002,0x200633040cc0608,0xc10030400c0000,0x1003018180606,0xa200058200600,0x38e86b359d0160b,0x200000040380c06,0x2c000b059ac000b,0xc00,0x201c0e031ac0c0e,0x8040200000,0x100000020101006,0x100800020000804,0x180c0f020100804,0x302010060f,0x100807000100000,0x600030001e00,0x3c0008000200004,0xc1000018000c00,0xc1e060303c0008,0xc0c060180c1008,0x160b0d068341a,0x2000000402c3400,0x201003078180c0f,0x2c16000e0001603,0x3c100b000001008,0xc10080183c0c06,0x18000f000000000,0x3c1e00040000600,0x200003078000c00,0xc0c06018001003,0x1ac160b00148000b,0x382e17071acd66b,0x206603040cc1003,0x2cd600058200000,0xc000b0002c000b,0x1000,0xc2e0e0b9ac2e0e,0x2000000400c1008,0x1008018201003,0x8018201000,0x20966b1b9281003,0x1acd6391c8cc0033,0x2c6e33098dc0033,0x1acd66b1b92cd600,0x201003070180c0e,0x1ac823300000d603,0x200c060305cd03b,0x1bc0c33000181006,0xc00199d0e806,0x18e806030e02e06,0xc0c06018182e06,0xec2e06030000017,0x189617031d06e37,0x609617030464806,0x4941008611ae3478]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_8 : List (List Nat) := [[w87,w90,w111,w140,w163,w183,w197],[w31,w87,w90,w111,w140,w163,w183],[w87,w90,w111,w140,w163,w183,w200],[w17,w87,w90,w111,w140,w163,w183],[w90,w111,w141,w163,w183,w192],[w90,w111,w140,w149,w163,w183,w192],[w90,w111,w140,w163,w170,w183,w192],[w68,w90,w111,w140,w163,w180,w183,w192],[w86,w90,w111,w140,w163,w180,w183,w192],[w66,w90,w111,w140,w163,w180,w183,w192],[w9,w90,w111,w140,w163,w180,w192],[w9,w90,w111,w140,w163,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_8 : LevelN true n114_T 7 n114_d7_8 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0x5c70380592c0000,0x12c9608040201017,0x2010170b82c9608,0xcc166b198cc9608,0x20101704020d633,0xccd638199acd66b,0x1ac1008198ccd633,0xe47208040201125,0x1ec2e171c1ac7238,0xe472391c8202208,0xe410081c85c2e6b,0x5c2f1b3582cd60b,0x38164b000001008,0x12c960804020100e,0x2010170b82c9608,0x2066330412c1008,0xcc30081982cd618,0x20d6080405cd608,0x5c2e08040202f26,0x5c66330b8386617,0x2010089285c6633,0x1501c542a0201008,0x2170083785c1c17,0x20de170b950a854,0x20111c86950106f,0x1ac160b00048000b,0x5c2e170b9acd66b,0x202403040201003,0x2cd600058200000,0xc000b0002c000b,0x1000,0x2010030b85c2e17,0x200608000001003,0xc1000000200608,0xe066332592c1008,0x1ac9633198ccd600,0xcc0033000ccd66b,0x380c06071acd633,0x20104b04040064b,0x1ac826b00000d603,0x380c3303018963b,0xcc1006198180006,0x1cc0c743a05c9606,0x1800060002c0c33,0x1d00c061c05c0c13,0x180c17030180c06,0xc1006030182003,0x182e06030000017,0x380c4b030186617,0x21c6983c0cc9617,0xcc0c173a05c6e3b,0x180c061b8ec0c78,0x5c0c0e3a49d331d,0xdc77280b9e00c4b,0x1a52e64c0180c06,0x180c06030180c78,0x1d06e371d8181c10,0x1d252060349c0c6f,0x180c3b8f1d07674,0x19c80603018e83b,0x200c783b8180c06,0x186608198181006,0x200c08030200c08,0x201006030180c06,0x3d87637040181006,0x1d06e373a17c6e3b,0x201008720180ce4,0x1d10237408ece808,0x201008720180ce4,0x2010e403019c808,0xc08030201008]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_9 : List (List Nat) := [[w90,w111,w140,w163,w178,w180,w183,w192],[w90,w111,w140,w163,w178,w183,w192],[w10,w90,w111,w140,w163,w183,w192],[w31,w90,w111,w140,w162,w163,w183],[w90,w111,w140,w163,w179,w183,w192],[w89,w111,w140,w163,w183,w192],[w70,w111,w140,w163,w183,w192],[w33,w90,w111,w163,w183,w192],[w6,w86,w90,w111,w124,w140,w180,w183],[w9,w86,w90,w111,w124,w140,w163,w183],[w90,w111,w131,w140,w163,w180,w183],[w6,w66,w90,w111,w124,w140,w180,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_9 : LevelN true n114_T 7 n114_d7_9 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0x1800063b8182f1f,0x311ee06031e16e0e,0x1e0664b1992cd6fb,0xce406b1d1ac74d6,0x5c10170b8006600,0x20d6173b9dc1c00,0x1dc0c77001acd606,0x2dc0c77359dc0c77,0xc10085b8202003,0x1866060badc0c06,0x5c0c33000000c4b,0x1810060300c0c06,0xdc7617030400606,0xe82f25031e0e837,0x180c06909d07474,0x1dc0c06030180c06,0x1ac2e6b040202e06,0x5c0c6b031ac7006,0x5cd640203e01008,0x1ac166b05b58f039,0x389c4171c05c70d1,0x201008040201008,0xcc966b1b8dc9408,0xe8d63a6b1e0664b,0x380033000cccc6b,0x5c2e773b8381c0e,0x1dcee77030000c08,0x206e080800c6e77,0x380c000005c0608,0x2c160009000160e,0x180c173a1acd674,0x480608040200617,0x1ac000b040000008,0xc0005800160b,0x200003,0x5c2e06358182e00,0x8018201003,0x1003030180608,0x2c66080400c0c00,0xccd633198600000,0xcc0617030186674,0x200033018cc6608,0xccd600198601000,0xc0006000cc000b,0x6600,0x2010030b8180c17,0x180608000001003,0xc0c00000200606,0x2ce86b3a1ac1008,0x182e0b35800000b,0x2006080400c2e06,0x1f400058200000,0xc2e060305c160b,0x49810e8018201008,0x18000b040200000,0x40000600,0x2006060300c0000,0x200606040000017,0x38921c03018ee08,0x3500c490e018ee1a,0x700c06018100c08,0x49c1a1c03021d40d,0x12ce0173e1f1d62a,0x1c4f8713e010e070,0x5c2e00380000923,0x5c00700005c7470,0x1c02e70381c02e78,0xc2e70381c17cbe,0x5c0c770300cd870,0x130490e0143477]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7_10 : List (List Nat) := [[w9,w66,w90,w111,w124,w140,w163,w183],[w90,w111,w131,w140,w163,w183],[w90,w111,w132,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l7_10 : LevelN true n114_T 7 n114_d7_10 :=
  levelStep_fast (nl := 57) (nx := n114_x6) (hintWords 512 7 [0x1b00c06018200c04,0x12521c030200c08,0x804020000800,0x100804020100800,0xc080401810e070,0x1c0004000000000,0xe000020000804,0x2c000b000100003,0x600380001600,0x1c0e017000200608,0x1c00603361b00617,0x100004000100617,0x100800000200804,0x1c0e004020100804,0x100003020100604,0x1c0004038000000,0xe000020000804,0x2c000b000100003,0x600380001600,0x1c0e017000200608,0x1c00603040200617,0x608]) n114_cfg n114_l6 n114_len6 rfl (by decide +kernel)
def n114_d7 : List (List Nat) := (((n114_d7_0 ++ n114_d7_1) ++ (n114_d7_2 ++ (n114_d7_3 ++ n114_d7_4))) ++ ((n114_d7_5 ++ (n114_d7_6 ++ n114_d7_7)) ++ (n114_d7_8 ++ (n114_d7_9 ++ n114_d7_10))))
theorem n114_l7 : LevelN true n114_T 7 n114_d7 := (LevelN_append (LevelN_append (LevelN_append n114_l7_0 n114_l7_1) (LevelN_append n114_l7_2 (LevelN_append n114_l7_3 n114_l7_4))) (LevelN_append (LevelN_append n114_l7_5 (LevelN_append n114_l7_6 n114_l7_7)) (LevelN_append n114_l7_8 (LevelN_append n114_l7_9 n114_l7_10))))
def n114_x7 := toC16 n114_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len7 : 123 = n114_d7.length := by decide +kernel
def n114_d8_0 : List (List Nat) := [[w90,w111,w124,w140,w163,w173,w183],[w90,w120,w124,w140,w154,w163,w183],[w90,w120,w124,w140,w163,w173,w183],[w63,w90,w120,w124,w140,w163,w183],[w90,w120,w124,w140,w163,w183,w191],[w24,w90,w124,w140,w163,w183],[w90,w120,w140,w163,w183,w192],[w90,w120,w124,w140,w163,w180,w183],[w27,w90,w120,w124,w140,w163,w183],[w90,w120,w124,w140,w163,w183,w195],[w90,w120,w124,w140,w163,w183,w198],[w6,w90,w120,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_0 : LevelN true n114_T 8 n114_d8_0 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x100804020100804,0x100804020100804,0x3c1e0f0303c080f,0x1808040303c080f,0x1c0804020100804,0x3c0c06078100804,0x3c1e0607818080f,0x5c1c06020100c04,0x3c1e060303c2e0e,0x2c1e0f0303c0c08,0x3c0c19070602e06,0x3c0c0c0783c0c06,0x6834060d03c1e06,0x180c060783c0c06,0x200c0f030400c06,0x100804020101e06,0x10080c020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x11e20d020100804,0x101204020100804,0x100804020280804,0x300804020100804,0x100809020301a0d,0x241209048100804,0x2412090c0241209,0x303e0d060103e04,0x101a0c068301a09,0x10081c020100820,0x103a04020103a04,0x10081e0c0603c04,0x100804020100804,0x10421c020100804,0x100804020100804,0x100804020100804,0x104404020100804,0x100804108840804,0x100804108104204,0x904823020100804,0x240825108844a23,0x904c04020840821,0x844627130903026,0x840821060104621,0x9c46181187c0804,0x844a21128103821,0x843004020842604,0x140805020100804,0x100a04028100a04,0x100805790980804,0x7c0804028241204,0x800805060100805,0x1008050c0100805,0x100804020100813,0x100804020b80804,0x700804020100805,0x100804020105e04,0x140805020100a04,0x140805028a00804,0x140805020140805,0xa45205180a46029,0xc04c290c0c05205,0xb8622e028703805,0x10081c028700a2f,0x100804020100804,0x100804020100804,0x100804020102604,0x100804020100804,0x105004020100804,0x100804020100804,0x100804020100804,0xc85832020100804,0xc8642c190b0642c,0x4c6413193cc2626,0x100804020101204,0xc86a311a8a06a26,0x100804060106c32,0xc464321887c0804,0x100804020104004,0x24180d02074081c,0x301a0c06830140d,0x301a0c06824260c,0x24120906034180d,0x24180d788341809,0x74501d14074441d,0x24120c068341813,0x2412f4048241209,0x34120c7a8341809,0x4c260d06034120c,0x2426150984dec22,0x602418090242418,0x48261309bcc2613,0x4c2613048602418,0x4c26130984c12f4,0x4c26130984c2613,0x25f0097b8242613,0x3e812f90484c1213,0x3f5f8fb0984c2613,0x701a1c0482412fe,0x7c1a0c048241209,0x84421d0e024180d,0x84241c0e870381c,0x3fc38040e0704204,0x30381c1e074501d,0x70181c06030381c,0x70380c7a834380c,0x84381c060704221,0x303804060704204,0x70180d06830181c,0x2438090e0843821,0x24121c0e0843821,0x30180904825ee09,0x80461c11830421c,0x34120c0f834181c,0x7038210e0301821,0x703821098704300,0x104620028704301,0x1440050e88c0805,0x800a1f028100a04,0x8c1229100141229,0x800a0c06014381c,0x342623100160423,0x305230180a41a55,0x8c4620028304a0d,0xa49c25188940a1d,0x1418050f8c00a1f,0x14400502834180d,0x143e050f8143e05,0x245205060a4600c,0xa5f030148800a29,0x303823060146009,0x141a0c06830380c,0x341a23100160623,0x341832160b0640d,0x74621d0c074180d,0x10641d0f84c6432,0x303e320207c3e32,0x301a0c060c83e2c,0x7c181f0607c180d,0x10641f0f8306432,0xc85832020303e32,0xc8642c190b0640c,0xc81232190246413,0x3418091907c641f,0x24180c06824181f,0x7c3e0d0f8341832,0xc8401f188c86431,0x30641c0f880641c,0xb058320e168380c,0x843823110604632,0x7026321904c3821,0x70420410848381d,0xb0383282070081c,0x70381c118c8382c,0x703821108704622,0x10421c0e0706432,0xc85832020703821,0xc8642c10884642c,0x8412321904c6413,0x84465219070421c,0xc864238188c421c,0x30421c108304636,0x7064130e0703e23,0x80641c0e0843821,0x100a04128800a1c,0x140805100143a25,0x14464200284c0a04,0x801805048c84005,0x800a0c100800a1f,0x4caa130e0706420,0x943025190c06032,0xc84a05128940a48,0x4c6005098c82632,0x15ec13098149005,0xc80a13028140a05,0xa40a30190c06405,0x4c6413190c80a32,0x800a1c800700a32,0xc840051b0c86448,0x9870381c]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_1 : List (List Nat) := [[w56,w90,w124,w140,w163,w173,w183],[w56,w90,w124,w140,w163,w183,w191],[w56,w90,w140,w163,w183,w192],[w56,w90,w124,w140,w163,w183,w198],[w90,w111,w137,w140,w163,w183,w192],[w90,w111,w124,w140,w163,w175,w183],[w90,w111,w124,w140,w163,w183,w194],[w90,w111,w124,w140,w163,w168,w183],[w90,w111,w124,w140,w163,w183,w187],[w37,w90,w111,w140,w163,w174,w183],[w37,w90,w111,w140,w163,w183,w192],[w90,w124,w140,w154,w160,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_1 : LevelN true n114_T 8 n114_d8_1 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x100804020100804,0x100804021680804,0x100804020040801,0x100804020040801,0x100804020100804,0x1540804020100804,0x100804020100801,0x170b858020100804,0x280825008044a58,0x1701604020040801,0x4b026131703026,0x4080105010b001,0x60b0182c0340804,0x44a01128103a01,0x43004020042004,0x100804020100804,0x100804140100804,0x100804020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x100810020100804,0x1789804020100804,0x130bc4c2f130bc4c,0x1304c4c828604c4c,0x100804020280826,0x40c260141801604,0x10080a02040984c,0x1309810068100804,0x100804021540810,0x4c26040e810b404,0x282a0b320541613,0x2c200b0a82c2a0b,0x60140b0582c1610,0x4030120c0481412,0x2c2463080620a18,0x40c80a32028300b,0x190160b050401465,0x2c16660817cbe10,0x70381c050281506,0x168b41026040bc4c,0x4b40108160b410,0x40204c26040b455,0x168b404009680204,0x168305826178bc4c,0x130205500804aa58,0x408010e968204c,0x178985e26010301d,0x17c984c2f004024c,0x2c020a26130be4c,0x1680258059301401,0x40984c08168b001,0x1601401068041458,0x4aa4c08154200d,0x154aa4c080400210,0xcc1633000600033,0x5c666b199ac1008,0x206633018cc2e33,0xb0e82c6603,0x2c000b0002c660b,0x1ac0033058001600,0x6600198001633,0xcc0003,0x1ac160b001ac1600,0x2c16000b82c1600,0x200b0182c0017,0x2c00120402c0608,0x10000982c1600,0x5c2e1705800100b,0x1603040200617,0x2c06080400c1600,0x10166c0182c0000,0x100804020000800,0x100804020100000,0x101e0f030181e04,0x302010060f,0x100807000100000,0x100000030001e00,0xc0800078001e00,0x1600058000800,0x3c160000018000f,0x3c006c0182c0003,0x3c000c0783c0c06,0x1b0d8030d03c1e00,0x180c030783c0c03,0x20060f000400603,0x100004000101e00,0x100800000100804,0x100804020100804,0x100803020100604,0x800000000004,0x100004000100807,0x100000020000600,0x200800020000800,0x1000040001000,0x8018200003,0xc2e170b85c0808,0x10000c0200c1008,0x201003358100800,0x10000f000380803,0x7016040400c1e04,0x2c160e1302c4a1c,0x5c1e1a0d068340e,0x182e0f0783c0c06,0x1b00c040783c0c0f,0x2c160b0582c0c6c,0x181e1a0d02c341a,0x181e060203c1e06,0x18166c0301c1e0f,0x3c0c0f05838160e,0x3c0c080782c1e06,0x5c16060583c1e06,0x3c0c0607818320e,0x3c1e0607818180f,0x3c0c06361b00c17,0x400c06030180c0f,0x2c1e06040181e06,0xc1026058744c6d,0x1b8dc6b04020066c,0x7406170e9bc2e6b,0x202203018201008,0x201004018201004,0x1b8dc0b041b00603,0x5c166f059acdc0b,0x200803018201003,0xc1007018101008,0x1b0060801820106c,0x2010030180c1008,0x200608018200707,0x441008018200803,0xc2e6b3705c1003,0x20100c0180c1008,0x2010030680c1008,0x20100f040380603,0x2c16080400c1e03,0x2c000005800000e,0x1c01600058001600,0x2c000e0582c000b,0x58160b000000800,0x2c060b001b00600,0x1ace20b058002400,0x2c1c7038038e225,0x2c080b00010000b,0x1ac000b019b0d803,0xe00005800160b,0xc0004000000800,0x1c0d670070001600,0x2c000b0002c2e0e,0x5ce003361b0066b,0x603071c0060b,0x201008001b0060b,0x260b058001600,0x2c00150582c000b,0xd60b05800d60b,0x5c160b0005c160b,0x20e080580c1600,0x2c00130802c0608,0x2c0008000200800,0x2c00120002c260b,0x5c2e6b359acd60b,0xc106c0400c2e17,0x2c00040002c1626,0x2c166b0002c1604,0x600058001600,0x100000020000008,0x2006170b85c2e00,0x2c000b0002c0608,0x160304020066b,0x2cd8030b82c000b,0x300804020100804,0x100804020100804,0x100804050100804,0x341804020100804,0x10080404810180d,0x100804020240804,0x241209048240804,0x340809048243009,0x3418f1020340804,0x301a0c06824180d,0x74080a02010080d,0x1008040e0100804,0x10081d02010081d,0x100804020100804,0x1e0c0603c04]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_2 : List (List Nat) := [[w90,w111,w140,w154,w163,w183,w192],[w90,w111,w124,w154,w163,w180,w183],[w90,w111,w124,w140,w163,w181,w183],[w15,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w196],[w5,w90,w111,w124,w140,w163,w183],[w6,w90,w111,w124,w140,w154,w163,w183],[w90,w111,w124,w140,w163,w167,w183],[w90,w111,w124,w140,w163,w183,w185],[w19,w90,w111,w140,w163,w183,w192],[w6,w19,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w151,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_2 : LevelN true n114_T 8 n114_d8_2 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x1ac3033198606633,0xccd6330c0dcd611,0xe46639198e4d66b,0xcc7233198e46633,0x446611398cc666b,0x4c30131982c6673,0xcc26330a8601633,0x1cc6673199cc6673,0x602237398cce633,0x1ac6e1135c206e6b,0x1acd611358dcd637,0xe430330b8e6126b,0x2066101c85c670a,0xce1639080cc1039,0x1e03c1819820d608,0x44806b35c303c78,0x1f0f81f3e1f02211,0x68f87c089f0220d,0x1f03a7e3f074fa1a,0x1f01a7e3f0343a0d,0x1fcf87c0e9f03a0d,0x1f01a7c069f0fe7c,0x1f8fc7c3e1d81a0d,0x1fcf87f3f1f8f87f,0x1f41a7c3e034fe7c,0x1f81a113e9f8227e,0x442308088441a7e,0x34fc7e07034fa11,0x1f82c16068341c7c,0x34f80d071f01a7e,0x1f41a113f1f0de0d,0x1f81a7e869f4447e,0x10080402010fc0d,0x100804020100804,0x3c0c060203c0804,0x100806078101e0f,0x100804020100806,0x180c0f020100807,0x3c0c0f030101e0f,0x680c0402018080f,0x3c0c0607868341a,0x3c1e0607818100f,0x1832190c0640c0b,0x3c340f078180c0f,0x3c1e06030683406,0x182006030180c06,0x3c0c0f030200c0f,0x181c0f07818080f,0x3c0c130383c1e0f,0x3c1e060a8101e0f,0x3c0c080783c0c0b,0x18180f07818340f,0x181006078181e0f,0x103804020400c0f,0x68087a021e83a04,0x181e06078103404,0x100c1d02018080f,0x1034070201c0807,0x181e060303c0e1a,0x68341a0d0180807,0x428f406078180c0f,0x181e0607818f47a,0x180c1a0d018340f,0x100804020180c06,0x100804020100804,0x100804020100804,0x100804020100804,0x1c0804020100804,0x100804020100804,0x100804020100804,0x201004020100804,0x201008040201008,0x200808040201008,0x341004020100804,0x20100d370341a0d,0x201004068101008,0x101e04070101008,0x2008080203c0804,0x401004020100808,0x202607040200804,0x201015020200808,0x201008040201008,0x301008040341008,0x201e08078201008,0x74080402010080e,0x101004040740804,0x74081d020340882,0x100808020101004,0x2080e04040101004,0x1c08070201d0404,0x201008040101004,0x201008040201008,0x1bc1a82040201008,0x201008040350482,0x1f41008040201a08,0x100e07020740804,0x34fa0c089acd67d,0x1f40a11061f4fa0d,0x100805020100c08,0x68347d3e8743a06,0x6834250d0943018,0x4c300508205021a,0x202e080297c3010,0x1f4922512a04f017,0x140c06029f4fb0d,0x68347d030201006,0x16838250e0704a78,0x88341a0c8943225,0x180c1d07868341a,0x181e060883c1e0f,0x184a28030101e0f,0x68341a0e070381c,0x3c0c0607868341a,0x3c1e0607818080f,0x6834060e0700c07,0x3c1e060303c341a,0x2c1e0f0303c0c08,0x3c0c190cc383206,0x301e1a078181e06,0x18340f078181e06,0x181e0f03018341a,0x3c0c10030180c06,0xa03e0d078181006,0x201008040a01a1f,0x74de1d370341a6e,0x20100804074106f,0x201008020202208,0x341a08040201004,0x343e0d069b81a6e,0x10100804020101f,0x200e08020201008,0x201008040201008,0x20110f040201008,0x201008040201008,0x34dc0d370201008,0x201a08040201008,0x34100804010100c,0x201c08040201008,0x20100f04020100f,0xdc164b359acd608,0x486e132584c2612,0x5c96110c0dc2a0b,0x12c2e400912e1c40,0x20970f040d0f010,0x1ac244b098410686,0x128971025820d608,0xdcd66b090dc9612,0x12c304b35844d618,0x20d0c4b1a1e09618,0x446e6b259acd64b,0x1286e4a1b9ac2237,0x1acd637250dc9437,0xdcd637358dcd64a,0x218d66b359ac6e6b,0x100d66b88a18f078,0x181025028442211,0x940c08128145025,0x1c0825020104a0d,0x302225358940807,0x683425128304a0d,0x14260512840341a,0x202e170417c2025,0x180a0603014fa25,0x943425128181008,0x125027840a043425,0x341a780d0684a25,0x5c2e0e068341a1f,0x341a0d06a20340e,0x68080d44035101a,0x38341a07010340f,0x5c2e0e0e8743a1d,0x4481a0d06834340e,0x341a1a2e8341a0d,0x101a130681c1a04,0x68340e038342a0d,0x381c0d068341a0e,0x382e17070382e17,0x2c2e080702c2e08,0x44c2e0e070381c0e,0x381c0e0705d100e,0x381c160d058340e,0x35101a06835101a,0x3c340f0d0381c0d,0x34100d08034080e,0x681c1a070401a08]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_3 : List (List Nat) := [[w90,w111,w124,w151,w163,w183],[w90,w111,w124,w140,w163,w183,w190],[w85,w90,w124,w140,w158,w163,w183],[w85,w90,w111,w140,w163,w183,w192],[w85,w90,w111,w124,w140,w180,w183],[w90,w124,w140,w158,w163,w173,w183],[w20,w90,w124,w140,w163,w173,w183],[w45,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w173,w183,w192],[w90,w111,w140,w163,w173,w183,w192],[w3,w90,w111,w140,w163,w173,w183],[w28,w90,w111,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_3 : LevelN true n114_T 8 n114_d8_3 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x38240d0f8483e0d,0x2201a0d0e8382e17,0x74de1d070582c0e,0x341a0e0b85c1c12,0x582c0e069741b14,0x5c1c1f0687c1a0e,0x381c0e070382e0e,0x581c170903a2a17,0x381a1d068741c16,0x7424910e8581c16,0x248100804020be18,0x382c16072483a1d,0x201008040203a08,0x10100f04010101d,0x1e0f092040201008,0x382c1607248f078,0x200808040201008,0x201007040101008,0x201008040201008,0x2010088b0201008,0x201008040201008,0x382c780b0381008,0x301008040201016,0x201a08040201008,0x38100804020100e,0x201e08020201e08,0x2340a1a0d0681008,0x14228935814d689,0x2340b1206a351a0c,0x151a05088311a1a,0x2340a070284c0e8d,0x2340a0703814b65a,0x224268d46814f08d,0x1d10070d01d1407,0x1c3a07028740a07,0x740e050d0683407,0x229128a4481c3a07,0x2251205450140a89,0x22910898ba291205,0x69101a02a551c88,0x15101a440691a05,0x152c05488140a05,0x482e170d0143405,0x3826130b85c160e,0x5c1c150585c2e17,0x5c2e0e8ac4c2e17,0x382e1707044d617,0x201d160405c2e10,0x5c2e0e098402e17,0x24496170b8201c08,0x12c724b090609612,0x382e170b8602e88,0x48de4b379bc9617,0x2202e170b85c2e17,0x5c1c88330622e91,0x5cde6f379bc1c17,0x5e30170705c2e17,0x5cde8837a202e0e,0x5c1c170705c2e17,0x381c0e0b8382e0e,0x382c1c0703c1e0f,0x1ac1c6b070382c16,0x681c160b0301c0e,0x392e160b0441816,0x7134160b038f016,0x5c2e0e0ea68381d,0x220349a0ea68340e,0x74081d078101e88,0x382e17070743a1d,0x221369a44071101a,0x268380f07870345d,0x5c1c1707071341c,0x4602e0e0b83c1e0e,0x681c0e0705d100e,0x3d329a44068de9a,0x1c08070201c1e6f,0x1c0804038100e04,0x1d3a1a0381c0804,0x100e07038100e04,0x1c341a0d0680807,0x693a9d0d01c0e07,0x1c0e9d03a742207,0x6432198c864326b,0x693a9d0d0100804,0x1c0e9d03a741807,0x2740e1a0d068341a,0x2740e9d0381c0e9d,0x1c0e070381c0e07,0x274349d0d01c349d,0x274f00703a742607,0x100804020100807,0x1c0804020100804,0x80804020080404,0x100804020100404,0x100804020100804,0x83404020100804,0x100804020100804,0x68341a0d0100804,0x822040d008041a,0x64320b020100404,0x8041a0c8643218,0x10040c020680402,0x68341a0d0100802,0x68041a02068041a,0x1e00804010400802,0x804058000802,0x1c0004000201604,0x3c1e00020000e00,0x2c16003582c1600,0x3c000f0782c000c,0x100305800100b,0x4c00020400608,0x1000040002c1604,0x3c1c04128103404,0x66c0200c080f,0x800020000004,0x3c00040002c086b,0x1600020000600,0x3c000b001ac160b,0xc1600018001e0f,0xc1c0f07838006c,0xc1c0f0180cd86c,0x5c6617198644c26,0xcc660e07038960e,0xcce6330205c0825,0x1600058643273,0x642e74038100e04,0x641017030182e17,0x200c08058180008,0x641c060702c2e00,0x1ac326b030180c19,0x12c2e190b85c3419,0x201003030380c0e,0x3c00068d05c4a03,0x381e17030200017,0x6066330c0cc660e,0x5c3017198606674,0x5c2e330b8cc3006,0x606606378cc6606,0xce3273198cc2e33,0xcce606030cce618,0x4c660b0304c0c0b,0xcce633030cce606,0x1ace817030182e73,0x1a3674358183006,0x1002e173a018e86f,0x180c06030602406,0x1820060305c0c17,0x4703010030200c08,0x6430060405c1006,0x28c32a3518383219,0x2881c190728d3c9e,0x18100e070180c0e,0x6432190c8200c19,0x9946a31328d4618,0x384c0e5186546a2,0x381ca30728d3e06,0x653ca3031bd4606,0x2780c0651a7832a3,0x28c20064f81820a3,0x181c0651a780c13,0x18320608a881c06,0x194419030654411,0x180c060327cf406,0x181006040182006,0x100804020343410,0x1c0e0702010181a,0x2c34080d0100807,0x3c1e0f04068161a,0x681e0f0783c1c1a,0x2034080d040340c,0x10081f02010201a,0x103404128104a0d,0x3c3a1a020103404,0x104a0412810340f,0x680e04038100e04,0x1c1e0f0201c3404,0x68341a038100e04,0x64321a0783c341a,0x3c1e1a0c864331b,0x68341a0d0681e0f,0x78681e1a]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_4 : List (List Nat) := [[w90,w111,w124,w140,w163,w183,w199],[w7,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w144,w163,w183],[w90,w111,w124,w140,w163,w183,w184],[w11,w90,w124,w140,w158,w163,w183],[w11,w20,w90,w124,w140,w163,w183],[w11,w90,w111,w140,w163,w183,w192],[w11,w90,w111,w124,w140,w180,w183],[w11,w27,w90,w111,w124,w140,w183],[w90,w111,w124,w130,w140,w163,w183],[w90,w111,w130,w140,w163,w183],[w90,w111,w124,w140,w147,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_4 : LevelN true n114_T 8 n114_d8_4 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x100804020100804,0x100804020100804,0x100806078180c0f,0x100804078101e06,0x100804038100804,0x100806078180c0f,0x3c0c0f030101e06,0x3c100804020080f,0x2010080303c0c06,0x181e060403c0c08,0x3c0c06078201e0f,0x18180f030201006,0x180c1a0783c0c0f,0x200c0f078180c06,0x10080403020100f,0x200e06020102006,0x200c08040100c08,0x181008040181008,0x200c0c03020100d,0x182006078181e06,0x100818020101e0f,0x103404040101018,0x180806030940825,0x200804030200804,0x1e00878038101004,0x200c07030180807,0x201008040200c04,0x201008030200c06,0x183406030680c08,0x181e06030181008,0x34381f0e0341e06,0x68347a3d1e8f40d,0x68341a0d034341a,0x3c34040d0383404,0x343a1d0e874340f,0x68341a0d0701a1c,0x680e1a02068341a,0x1c34150d0103413,0x34380d0d03c1e1a,0x20341a0d068341c,0x68161a04068161a,0x1ea3a7a3d0681e0f,0x3c340f0783cf47a,0x68341a0d03c1e0f,0x3c1e0f07830341a,0x68101a080681c1a,0x3c340f0d0403408,0x20be180e048381d,0x683a1d0d0201008,0x203a06520180ca4,0x101016030181008,0x201008020181008,0x68f0783c0703408,0x2010060e0180c1c,0x101008040100c06,0x201008040200e06,0x201008030200c06,0x200c0803020111e,0x681006040201008,0x200c780d018f006,0x2018063c0181008,0x180c0d030201008,0x182006078180c0f,0x3c0c0f030200c0f,0x68349d46868340f,0x313a110d0693a6b,0x274181a0d274341a,0x1d3a13038680e1a,0x1c0e9d2d870341a,0x68349d3c068349d,0x1c34073d01cf413,0x1c0e1c0381c0e1a,0x1c0e074e868341d,0x6834070e81c3a1a,0x68380703870341a,0x1ea3e7a3d0693a9d,0x274341c0d068f47a,0x68341a0d0693a1a,0x1c38074ea74341a,0x93a1a4e8680e1c,0x300520060683404,0x238341a0a8103404,0x681602058683402,0x68041a0d0300411,0x40040402008181a,0x10201a0d008f01a,0x1e808040e8103a04,0x8081a0e068f404,0x1e954040c0103402,0x1034040d010f404,0x68080402008341a,0x68341a02074081d,0x1e8f41a01008341a,0x68041a3d1e8f521,0x68341a0100a4402,0x834020d068341a,0x48760b0305c2e17,0x2c243b098182613,0x480d1d3a1ac0c15,0x400c180c018d674,0x1810068f0202406,0x202e120304c2012,0x48764b9192c1006,0x1d096393a048303b,0x5c30170c0182e17,0x12c240625848de06,0x623e3b3a12c2e17,0x182e060305ce921,0xec2e170c018de3b,0x1a4a17034900c17,0x1002e173a018e86f,0x5c0c17030180c06,0x581e0f3d1e8f406,0x181e0f0303c1e06,0x3c0c0f07818d60f,0x18180f078181e0f,0x3c1e060303c0c0f,0x181e063c0180c11,0x1e83a1c0e070381c,0x683a1a0d1e8f47a,0x181e060783c341a,0x183a1d0303c080f,0x68341a0e070381c,0x3c35220d070341a,0x18381c0303c0c06,0x180c0f0d068341a,0x18f47a921e80c0f,0x68441a0303c340f,0x680c06030180c1a,0x681e0e07038341a,0x5c2e0f0d0681e1a,0x3c340c078382e0f,0x681e780d03c181a,0x68080e020681c1a,0x381c0e0d038340e,0x38340e0783c1e0e,0x755e250e8704a1a,0x68341a0705c2e0e,0x5c1c1d128744a1a,0x68341a0d0681c17,0x5c1c1c578715e1a,0x1e81d250b8382e0e,0x81a0d0683417,0x1c0b058100026,0x2016040202c0004,0x1ac0804058001e00,0x101c0407010d604,0x800019b00803,0x100007000100007,0x100e00020000e00,0x80005810d600,0x40000c0004,0x2c16000702c0804,0x2c000e0582c000e,0x1c03058001c0b,0x30160b00038060b,0x2c16000702c1600,0x2c000f0583c000e,0x1003040002003,0x1b0060e070381c0b,0x10060e0700c066c,0x101c5d02011e404,0x380828021ac080b,0x10d8040c0102c04,0x4980e04038100e04,0x1c08070201cba04,0x38160e038100e04,0x2c1c0b0702c1c0b,0x1ac2c0e05ca01d27,0x1b01c18361b0d60e,0x10081f020102c0e,0x1034040b8101c0d,0x10181a020101a04,0x581c04020341a0f,0x74081d020743404,0x1008070201c0804,0x1cba0d020101a07,0x1c08040381c0804,0x1c08070201c0807,0x382e0e0b8380e04,0x2c2e080702c2e08,0x4a42e0e070381c0e,0x3808040205d2e0e,0x34340e07068340e,0x681c0e06a5c340d,0x401a0e0703c340f,0x38200d04034100d,0x681c1a]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_5 : List (List Nat) := [[w90,w111,w124,w140,w163,w183,w189],[w63,w90,w124,w140,w158,w163,w183],[w63,w90,w111,w140,w163,w183,w192],[w3,w63,w90,w111,w140,w163,w183],[w90,w124,w140,w158,w163,w183,w191],[w20,w90,w124,w140,w163,w183,w191],[w90,w111,w124,w140,w163,w191,w192],[w90,w111,w140,w163,w191,w192],[w46,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w180,w183,w191],[w30,w90,w111,w124,w140,w163,w183],[w16,w90,w111,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_5 : LevelN true n114_T 8 n114_d8_5 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x203004020600804,0x10f004588101004,0x10080802058080e,0x3c0810040100808,0x101004020101008,0x1cf0043c01c0808,0x101004038100e04,0x100808040100808,0x201008040200e08,0x201008040201008,0x201008040201008,0x201011040201127,0x201008070582c0e,0x201008040301008,0x201008070201a08,0x20100f040381008,0x1c0804020101e08,0x498d6070381c0a07,0x1422110381c0e05,0x300e07028340e07,0x140e05038140e05,0x1c0e054681c0a07,0x100e130381c0a78,0x1c08070201c0807,0x1c0a04020140805,0x100e1a0381c0e04,0x1d1489452240807,0x1512890281c0a05,0x11149744ca91489,0x680a1a0d0140804,0x140a0502a5c3497,0x1434050281c0a07,0xcc16330c05c661a,0x5c660b1985c6613,0x38d6170b8ce5217,0xcc1017080cc2e17,0x5c2e17198402e08,0x5c2e17040ce4e08,0x6066330c0cc672b,0xcc2e0e198606697,0xcc666f0b8602e17,0x5c66170b8cc666f,0x60672a398cc2e33,0x1cc6673199cc6673,0x38e633398cce633,0x1bd2e6f4b8382e17,0x382e0e0b85c2e17,0x381c170705c1c17,0x4b01c0e07021460e,0x381ca308838100e,0x28d3c9e5183946a3,0x381c0e070381c0e,0x641ca30b8381c0e,0x28c1ca309a8c20a3,0x394697070394610,0x41460e07038220e,0x28c200e0428c100e,0x28d2e2651a8c4ca3,0x381ca3070394697,0x28d466f519bc1c26,0x279469e4ba8d2e9e,0x393ca34f28d3ca3,0x25d2e974b8381c0e,0x1c0894070381c0e,0x100e04038100e04,0x1c0807020100e04,0x100e943c01c0e04,0x25160940381c0807,0x2c128074a01d28b0,0x4b4f06e4a2516094,0x10229437250dc94,0x10086b4a01c0807,0x250dc6e371b8dc04,0x100e040601cdc94,0x1c0e07038340e07,0x100e0703a512807,0x250f0070381c0807,0x100e044681cf094,0x100e824a0680e07,0x100804020100804,0x100807020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x100804020100804,0x100804020100810,0x2cd56b355acd5604,0x4b8f06e55aad66ab,0x102204372acdcab,0x1b8dc0b020100804,0x2ad5610371b8dd2f,0x100811020300810,0x426004068100804,0x10088e0204156ab,0x1104040d0100804,0x204c33198986633,0xcc666c040cc6608,0x12c66a51992c6685,0x203a080421c6633,0xcc6608198201033,0xcc1008198cce608,0x1cc6673370ccdc73,0xcc6633198cce633,0x1b01008040206608,0x201008360201008,0x20106c04020106c,0x446608198cc6608,0x1b94a08040201008,0x201033198214a85,0x206633040201008,0x201008040201008,0xcc1033040206611,0xccdd05198cde633,0xcc6612199bc6634,0xcc1033988482613,0x1ce5c33969cc6732,0xcc6633398cce633,0x4ccdc73198206633,0x1b8f033199b8de6e,0x1bc6633379e01008,0xcc220837820106f,0x10080b000446608,0x800040200800,0x1000040001c0008,0x2c00080402c0004,0x1e08058001008,0x20060800020100f,0x9800040400c1000,0x8000402c0800,0x5c086b021ac0804,0xc1004018102e04,0x100004000000800,0x80005810d600,0x2000040000c0004,0x1000040201600,0x20000300020100b,0x5c2e170b8001003,0x201003018201003,0x743a7c3e0a05003,0x740c1d02074081d,0x1b8f86e3e0180c06,0x301a070201c092f,0x20d8085f2f8180d,0x38dc6e999e0dc6c,0x290dca43705c1c17,0x1f01a0c3b9dd48a4,0x1b8dc0d0d1f0180d,0x380c163c038ee77,0x4010080803cf006,0x1e01e04034d4f134,0x75040f3c0180804,0x340804020101a0d,0x1c0e0703810080c,0x1b0166c040200804,0x34080402020100b,0x381a0f0683c1a0e,0x34100804020200d,0x3408040f810080c,0x10080d021b00808,0x103a040e810080d,0x100e0402020081d,0x10080d038100808,0x1c08070201e600d,0x20d808038101004,0x20106c041b0106c,0x341a0d041b81078,0x341008040201a0d,0x3c1e063c0201078,0x3c0c0e0783c0c04,0x18080f078180e0f,0x201e0f0302c1e0f,0x3c1e060d03c1e06,0x181e060783c0c0c,0x1008100303c0c08,0x1b008082d010081c,0x181e040d0103404,0x2008060203c0c0f,0x1c08080201c0806,0x18080f03868081a,0x1808080303c1e06,0x3c0c0f36020d808,0x20de08031b01e06,0x3c0c0f0303c0c9f,0x180c06040200c1a,0x30200c0f]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_6 : List (List Nat) := [[w90,w111,w124,w140,w142,w163,w183],[w90,w111,w124,w140,w163,w164,w183],[w2,w90,w124,w140,w158,w163,w183],[w2,w20,w90,w124,w140,w163,w183],[w2,w90,w111,w124,w140,w163,w180,w183],[w90,w140,w158,w163,w183,w192],[w90,w124,w140,w158,w163,w183,w198],[w6,w90,w124,w140,w158,w163,w183],[w90,w97,w124,w140,w163,w183],[w20,w90,w140,w163,w183,w192],[w20,w90,w124,w163,w180,w183],[w20,w90,w124,w140,w163,w183,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_6 : LevelN true n114_T 8 n114_d8_6 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x201a0d0687c1a0d,0x341a8206820d86c,0x34080d410341a0d,0x743a1d0e8101a10,0x1b0d8080e820101d,0x341a0d068341a08,0x34260d03834080d,0x341a07068541a04,0x201a08040341a0d,0x20106c04020d808,0x20166c04020166c,0x20f008041b0106c,0x341a08040201082,0x20100d06a081a0d,0x3c1a0e068341008,0x20180d070341e0d,0x20f010068201004,0x704a1c0e094f008,0x683408361b01018,0x3c0c060e83c341a,0x3c0c0f030741e0f,0x200c0804018080f,0x68341a0d020d86c,0x3c1e060303c341a,0x1c1e0f0303c0c04,0x20d808030201006,0x201e0f030181e6c,0x18160f078181e06,0x181e064f820de08,0x181e060603c1e06,0x181008030681e0f,0x181e060303c1e06,0x181e06080180c08,0x250f61d0e83c0c08,0x45286b4a1ad2811,0x2081a9406a081894,0x4c0e1d03875280c,0x250b6130e8740e94,0x2343a1a4a0683a8d,0x25160074a01c0e94,0x740e0703a080e82,0x1c3a070e8740e07,0x1e00e0703a503a1d,0x2500e94582516094,0x25128b04a2c128b0,0x4d04824a2092878,0x2512882412090482,0x250f0070981d2c82,0x10f0944a1e00e94,0x315736060743a04,0x4020100a8103a04,0x2ac16ab05aac22ab,0x35560d410315611,0x2ac341d472ac1882,0x100804022383a1a,0x2cc08040e8103a04,0x60088209a095604,0x2ac2004558117a04,0x110404410116604,0x10201002074081d,0x2ad66ab080100804,0x2ad56b355acd56b3,0x4dd048255a095678,0x4156ab082090482,0x340c06082ad5610,0x341a1d06070181d,0x343a0c0705c2e0e,0x38ee1a062081a0d,0x201c0f031dc0c16,0x18100f03074101d,0x74dc1d0c4e03a0f,0x104a1d0ea083a1d,0x2080c1d0e8180825,0x100e049ba093082,0x1b0106c042f97c07,0x944a8212a090478,0x1dcee82411dcee25,0x44226b080201010,0x19026130984c266b,0x4b4f0139547e3317,0x4e8d66b9c84c2678,0x44d6113584c2211,0x1acd66b089ac226b,0x1e026130984c266b,0x4c266b3584c2678,0x4f0d66b9d84cf078,0x25160b04a0442211,0x70381c0d068341a,0x693a9d0d168381c,0x2743a1a3c2512878,0x2c128070d0693a07,0x2516094582516094,0x250f0944a2c13a9d,0x274349d08a5128c5,0x68381a0d1ad281a,0x250341a0d274349d,0x274349d060683494,0x693a9d0d068340c,0x274381a0e251281c,0x6834070d0693a07,0x693a1a4e8692878,0x2351a050d235281a,0x2340a1d4681c0a07,0x14229435814d694,0x30348d028351a0c,0x140e05038151a05,0x68349446a340a13,0x205021a4a2291494,0x318260509814261a,0x2512878028683405,0x15288a4a2292878,0x2500a94448151405,0x239029440a50f094,0x2340a1a408680a13,0x140a0540a51281a,0x2340a054a014f005,0x2808780d0683494,0x101804048101215,0x10ba1d020241209,0x103a040e974081d,0x30093d048101209,0x10ba04048301204,0x30081802330093e,0x241209048301209,0x30120904cfc1209,0x241809048328009,0x2d985da0b30120c,0x4c22180a82e7e18,0x401615058541611,0x2c160b418401615,0x60cc6b08844d60b,0x40f12e3c0403121,0x44d6180582e8483,0x1ac221008844d743,0x510d60b05844d610,0x2c1666081e0f010,0x500ec0d088442345,0x441a11069d8ec0d,0x238ec8e011d8048e,0x1d81a76068082602,0x238221108845060d,0xa8c8e91008045d,0x239073797a0e8e02,0x82211470082202,0x442343088442202,0x520048e088440411,0xa920241808ba8e,0x2ac305a085043010,0x40341c0d2ac20b3,0x4156ab080680402,0x680802060080810,0x6834ab59acd560c,0x40340201068341a,0x10041d0d04156ab,0x2ad66ab020683402,0x2ad56b30100956b3,0x822ab55b155678,0x8340b55868040b,0x68340201520041a,0x8181a082ad5610,0x68201a0d030041a,0x400410010695610,0xd2395610]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_7 : List (List Nat) := [[w65,w90,w111,w124,w140,w163,w183],[w90,w111,w140,w163,w174,w183,w192],[w90,w111,w124,w140,w163,w183,w200],[w8,w90,w111,w124,w140,w163,w183],[w90,w100,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w188],[w44,w90,w111,w140,w163,w183,w192],[w68,w90,w111,w124,w140,w163,w183,w192],[w68,w90,w111,w124,w140,w163,w183],[w17,w90,w111,w124,w140,w163,w183],[w87,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w163,w183,w192,w194]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_7 : LevelN true n114_T 8 n114_d8_7 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x1008040203c1e0f,0x100804020100804,0x100804020581604,0x10080d020100808,0x3c1e0f020101804,0x20080402038080f,0x100804080100804,0x100804020100804,0x1008040202c0804,0x101e0f0783c0804,0x10080402010de04,0x100e04020100804,0x10080f078100804,0x2c1c0b070100804,0x1bc160e0583c1e0e,0x381e0f0702c1c0e,0x381e0e4b9b0d81a,0x2c16000a000160f,0x180c0e3a1acd674,0x2c000b001bc160e,0xc106c0400cde0b,0x2c16000004816de,0x2c000b059ac000b,0x2c000b000000c00,0x200003058001600,0x181c00000000000,0xd60b0b8380c6b,0x20066b0582c000b,0x1816000002c0608,0x2c06060300c1008,0x2c0c0b00000160e,0x2c0608000401603,0x2c1600058029408,0x100b000200016,0x70000b05838060b,0x80402c1600,0x3c341a0d068100b,0xc10080183c0c06,0x1e000903c3a0f,0x14b078101e0f,0x2c161a0002c0000,0x600030001e00,0x2a0f020000008,0x4c1e070003c000f,0x1e0f000200008,0xc10000183c0006,0x181e0f040000008,0x2010030b83c0c0f,0x3c0011078301e03,0xe980f0d03c1e00,0xc1e0f0300c0c06,0x200803040201e08,0x1c0604040740604,0x2010030200c1008,0xc1008018200611,0x20100d018201008,0x181e03040181803,0x2c1e0f01840060f,0x20105f05870a21c,0x205021a041b00603,0x20060e030181c1a,0x2c1003018200608,0x18161a4082d021c,0x2006080400c1c06,0x1806080400c1003,0x52810080180c1c03,0x2040c0e0400c1003,0xc1008018381c06,0x101e030303c0c03,0x100804020100804,0x101604020100804,0x101c04020100804,0x100804020100804,0x100804020100804,0x2c080f020200804,0x100804060100804,0x3c080e02010080d,0x102004020101e04,0x100804020200804,0x100807020100804,0x100804020100804,0x38160e058380804,0x38300b0702c1c0b,0x1ac1c6b0b0381619,0x581c6c07064d86c,0x20be0b6f949be0b,0x1ad8ac5358200603,0x201003070582c0e,0x201004040740603,0x2c1003018200803,0x58166b6282d8ac5,0xc06080400c1c0b,0x1c0604040201004,0x200608041b00608,0xc060304020d803,0x20060801d341008,0x2006080780c1003,0x3142c0e0400c2208,0xc1008018581c6b,0xc1008040201803,0xc100804038060d,0xc1008078201c03,0x2c160004020060f,0x2c00120582c0018,0x1600058001600,0x1ac160b001ac160b,0x2c060b000201008,0x401603040029a08,0x200008078001600,0x50000b0982c1600,0x1acd66b3582c1600,0x1b010030705c2e0e,0x2c000005b800608,0x2c000b059ac000b,0x1000018001600,0x1ac2e0e000000000,0xc10080185c1c17,0xcd60b0002c000b,0x3c000b0580c1008,0x2c1c030583c1600,0xcc16000002c0000,0x660b0002c1008,0x1acd66b04020100b,0xc660e0b85c1c6b,0x12c0608040cc1087,0x66080592cf608,0x5c2e3305800160b,0x109633040201033,0x1cc6608000200800,0x101004059ac1033,0x2c100b0402c1007,0x21c1008040201608,0x1ac1008358201008,0x1010080b8201017,0x100804020100804,0x100804020100804,0x20080402010260b,0x100804068100804,0x3c080f02010080c,0x101004020101c04,0x100804020400804,0x100804020100804,0x100804020101604,0x100804020102e04,0x100804040100804,0x100807020100804,0x100804020100804,0x201608058200804,0x2030080402c100b,0x1ac2e6b4385c1087,0x1bc10080ba1c1008,0x3c1e060203c1e06,0x3c0c070783c0c17,0x2c1e0f07818080f,0x18100f0783c0c13,0x301e0f0305c1e0f,0x200c0f0303c1e06,0x70380b080181e06,0x2c16b804168161c,0x3c341a0d0681017,0x1810080303c0c06,0x68340b0402c1608,0x3c0c0607868340b,0x201608030201006,0x3c0c0f0303c1e0b,0x2e01017040181e0b,0x200c0f030181e06,0x200c0f030180c08,0x308160b040201006,0x4816132584c2612,0x12e9c39359ac2a0b,0x53c24170b9acd612,0x20204b0b85c244b,0x498408040441012,0x30816180c12c2610,0x12c726b0902c9612,0x5c2e4b0c05c2e6b,0x20113104048104b,0x2010080c02024c2,0x50817396102c304b,0x20161705b08166b,0x6010080c02d8408,0x20d61735d402e0b,0x1ac1151041acf008,0x202e6f040202f52,0x1ecf608aa05c1153,0x1ac1633000600033,0xcc2e330b8ccd633,0x206603040cc6603,0xcc1033040001018,0x2c666b000cc1018,0x600198006600,51,0x2c000800020000b,0x2010030b85c2e17,0x1ac1008000001003,0xcd608040001000,0x2000000400c1008,0x201000040002e08,0x201003040200617,0x40200012]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_8 : List (List Nat) := [[w0,w90,w111,w140,w163,w183,w192],[w68,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w163,w180,w183,w192],[w27,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w163,w183,w192,w197],[w31,w90,w111,w140,w163,w183,w192],[w90,w111,w140,w162,w163,w183,w192],[w90,w111,w140,w163,w183,w192,w200],[w1,w90,w111,w140,w163,w183,w192],[w17,w90,w111,w140,w163,w183,w192],[w86,w90,w111,w124,w140,w163,w180,w183],[w66,w90,w111,w124,w140,w163,w180,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_8 : LevelN true n114_T 8 n114_d8_8 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x200008000481008,0x2c100004000260b,0x554d608040200015,0x226b040201000,0x5c10080005c1008,0x201000838201003,0x1ac160b00048000b,0x5c2e170b9acd66b,0x202403040201003,0x2c1018040200008,0x16000582cd600,0x80000c000b,0x5c2e0004000000b,0x2006080400c2e17,0x20066b040001000,0x200008000200608,0x201033040200617,0xcc2633098cc1633,0x606756259ac660b,0xceae4b0b8ccd66b,0x4c20331985c2e18,0x12c2208198cc1008,0x606633090609610,0xcc9633358606633,0x12c2e33258cc2e17,0xcc1008990206633,0x601008198609633,0x1cc30339d1cc6608,0xcc1033398cce633,0x5602e73198206673,0x1acf008041ac2e6b,0x1bc10080b9ac1008,0x21d0e080b8201017,0x1d0c8371dbdc7637,0x4602e113a0de1037,0x1825590bc900c06,0x1e00c18ad0480c18,0x5c2f5041818f133,0x1d86e111d844e958,0x5c0c060b9d28611,0xec160609818163b,0x5c6e061b8ec0c13,0x1ac0c173585c7617,0xdc0c170b85c2e17,0x5c2e7403044e86f,0x1e00c06359ac0c6b,0x5cd6060b818f006,0x182610418180c6b,0x400d5c0456c0c08,0x1810170401abd5d,0x5c2e0e08844235f,0x2c1c120b85c1c18,0x5c16170b8382617,0x401c170b8382217,0x382017040381017,0x5c2e08070202e17,0x1d0c837253e09437,0x5c2e17071d06e37,0x1bcf06f3c1bc1d25,0xdce8170b85c2e83,0x5c2e0e3a0446e11,0x5c2e4a1b9286e0e,0x5c2e170b8382e17,0x5c6e741b9d02e6b,0x5c1c170b85c2e17,0x5c2e0e0b85c1c78,0x2c1c0e0705c2e0e,0x1acd60b05801f200,0xc2e170b85cd66b,0x5441083018201008,0x2408040200000,0x1618040200008,0x2c000b0002c166b,0x40000600,0x1000058000000,0x5c2e170b82c0008,0x20d608018201003,0x20d608040201000,0x2e08018201003,0x200017040201000,0x2010030b8201000,0x201000088201003,0x1ac306b359ac246b,0x4cd66b3582c166b,0x5c2e0804020160b,0x1ac2e17af9acd66b,0x40d608040201010,0x129f44a059acd66b,0x1acd709359acc80b,0x20f017201002e6b,0x22a46b419e01078,0x1acd60b059acd608,0x128166ba21ac160b,0x2c94080402c2e0b,0x1acd6170b82c1008,0x201008041ac2e17,0x1ac1008041acd66b,0x5802e78040202e08,0x1ac22080b9ac1008,0x1accc0b283eca00b,0x602e17071ae230c,0x5c2e0e0b8382417,0x39cde0837820de0e,0x4eca00b0b8201017,0x4c2e0b059accc0b,0x2c2e0b0b838160b,0x20166f04020160e,0x5ec2170b8381608,0x382e170705c1c6b,0x5c10173c020106b,0x381008045802e08,0x402e08040201010,0x2010080705c2e17,0x2010080b8202e08,0x160e070202e17,0x1acd6740582c00fc,0x200617030182e74,0x2a6086f00c1008,0x5881012040201000,0x203008040001000,0x160b358001763,0x20000300018000b,0x2c0000000000000,0x1000040002a08,0x18d6060b84c100b,0x2006080400c2e17,0x44106b040200000,0x20d608040001000,0x5c1003030180764,0x5c0c08030200008,0x201003040200608,0x20100004020014a,0x200012040200018,0x1600040001600,0x1ac1008001ac1008,0x53410080185c1008,0x1fa00058201000,0x38d66b359ac160b,0x201008018382e17,0x2c100000021c003,0x16000582cd600,0x80000c000b,0x5cd617070000000,0x2006080400c2e0e,0x20066b040001000,0x201000040200608,0x480c080400c1017,0x182e170c0182e17,0x2c16130305c2e0b,0x5ebe060b85cd606,0x182006040200c17,0x5c2e10030200c08,0x418163b7f0ec1617,0x180c173a1008074,0x3a40c08378200c17,0x2c2e1704022a817,0x181674a282e783b,0x2c0c08040182e06,0x5c0c060b82c1008,0x201017030201006,0x181006040180c17,0x202e08040182e17,0x7038060305d7008,0x381a1c06830380c,0x58340d060382e17,0x581e880d030340e,0x3c3a0f078181e06,0x7038060e9e00c04,0x681a1a06834381c,0x3c1e0607819101a,0x683a0f0303c1e06,0x3c1e1ca3068381a,0x12c1e0f442201e1c,0x681e0f078691159,0x5941e0f078681a0f,0x700c0607d981e99,0x59c2e2807070180c,0x68187c088392e17,0x3c1e0c07038f81a,0x742c0f0e8181e06,0x700c783c019100f,0x34347c06870381c,0x3c0c0f03074f81a,0x3c0c0f078181e1d,0x3c09470d1f0347c,0x3c1e974b83c0e0f,0x3c1e0f0d25eb497,0x3c1e0f0d0341e1a,0xfb483dcd68]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_9 : List (List Nat) := [[w66,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w163,w180,w183,w195],[w90,w111,w124,w140,w180,w183,w198],[w6,w90,w111,w124,w140,w180,w183],[w90,w111,w124,w140,w163,w183,w201],[w9,w90,w111,w124,w140,w163,w180,w183],[w9,w90,w111,w124,w140,w163,w183],[w90,w98,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w186],[w27,w90,w111,w124,w140,w183,w198],[w88,w90,w111,w124,w140,w163,w183,w198],[w69,w90,w111,w124,w140,w163,w183,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_9 : LevelN true n114_T 8 n114_d8_9 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x1008040203c1e0f,0x100804020100804,0x100804025a81604,0x102c04020102208,0x101e04020300804,0x3808040783c220f,0x100804040100804,0x11fe04020100810,0x100804020100804,0x10080d020100804,0x101e040783c1e04,0x100804020100804,0x100804038100804,0x1008040203c1e04,0x3dd81a068343404,0x25d2e184ba5dd80f,0x34341a0783c3497,0x341eec07bb01a1a,0x2f8ee0d06bb43eed,0x880c0637bb8eebe,0x1dc0c0d030181aee,0x34ee0d3b8340c77,0x19da775f2f8ee83,0x19da06033b5da06,0x1dcee0d06818ee77,0x2f80cbe031ddda0d,0x1dc0cbe03018eebe,0x1dcee7703044ee6f,0x1dc0c06068440c77,0x181a0e77018ee06,0x401a06068181c77,0x581a10030340c06,0x400c0e3b8182c0d,0x70381c0e0683477,0x68eebe5f1dcb41c,0x181e1a0d068441a,0x3c0c773b8181e06,0x2f8ee0f078180c1d,0x68341a0d068eebe,0x180c0f0d520341c,0x181e063b9dc0c0f,0x3d7c775f1dc1e06,0x1dcf0770303c0c06,0x3c0c0f0303c0cc5,0x1dcee06078681e6b,0x181e0c07818ee77,0x401e060783c1e06,0x3c0c0f0303c0c06,0x3c0c0f03018220f,0x1dc0c163b83c2c06,0x1dc0c77031dc3a06,0x1dcee06359dcd606,0x1818063b9dc0c0c,0x70920f078196e16,0x5c2e77631243900,0x2043449869243477,0x1dcee06b40180d65,0x20434770b85cee06,0x68ba8140125021c,0x1dcee060e0180c1c,0x18ee173b85cee06,0x204ee783b8182e06,0x1dcee06070381c06,0x180c1003018ee77,0x70381c0e0702006,0x68340804020100d,0x181e060303c341a,0x3c0c1d078181008,0x2010080203c1e06,0x68341a0d0683408,0x201006078180c0f,0x3c0c0f030101e06,0x3c1008040200e0f,0x2010080303c0c06,0x181e060403c0c08,0x3c0c06078201e0f,0x3c340f030201006,0x3c1e06030180c06,0x18f0060e83c1006,0x5c0c0e030300c1c,0x380c060d0300c06,0x180c16030180c0e,0x182006030181e06,0x18de1a068343806,0x70341ab48180d66,0x18380603072921a,0x19026c0301810be,0x180c060d0180d5b,0x180c0d030680c1a,0x180c0f030180c06,0x3c0c06078180c06,0x180808020181008,0x20100703010101d,0x201006040200806,0x580c08040200c08,0x181006060181008,0x3c0c100303c0c0f,0x17c1a1c808701a0f,0x341a1a040201008,0x200cea03019d41a,0x681008040200c08,0x18381a40835021c,0x200c08040183806,0x200c06040201008,0x20115c040201006,0x183406030681006,0x180c0d030201008,0x100804078180c0f,0x100804020100804,0x100804020100804,0x10080e02010081a,0x100804020100804,0x100804020100804,0x2c0804020200804,0x101e04060100804,0x581c0402010081a,0x10080f020101e04,0x101004020102004,0x100804020100804,0x100804020100807,0x5c1c04020100804,0x381c0e070382e0e,0x681c170c8383017,0x68341a07068341a,0x7c1a1a070681c1a,0x2010082d0343f02,0x681c1a0d0683408,0x201008040201c1a,0x10100804010101d,0x68341a040201008,0x38341a07068341a,0x200808040201008,0x201007040101008,0x201008040201008,0x201008040201008,0x381008040201008,0x20100e0d068341a,0x2018080d0201008,0x38101a04020100f,0x201c08040201008,0x20100f04020100f,0x681c1a070681c08,0x3d5c0e072b8340e,0x695cae080381e0f,0x40c38ef0d0683410,0x2b82e1757169de1c,0x2b95c780d068341a,0x68340f078743478,0x68341a5705c2eae,0x715cae77868341a,0x2b82eae0d03c1e1a,0x2b98aae3c2b95c17,0x682eae0785c1eae,0x3c1e0c0d0695cae,0x180c0e072b8340c,0x40b41c0e0703810,0x68340804020105a,0x181e060303c341a,0x70080f0c0181008,0x6810082d070381c,0x181e08040180c1a,0x683418078181e0f,0x2010080e03c1e1c,0x3c341a078201e0f,0x3c1e0f0403c340f,0x7020060303c100f,0x20d80836020201c,0x68341a0d0201008,0x201006078180c0f,0x70381c0e83c3006,0x18341a04020301c,0x3c0c0f0c0201006,0x3c081a0d03c0c0f,0x3c1e08040200e0f,0x681e0f0d0681e08,0x201e0f0783c100f,15]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8_10 : List (List Nat) := [[w69,w90,w111,w124,w140,w163,w183],[w47,w90,w111,w124,w140,w163,w183],[w32,w90,w111,w124,w140,w163,w183],[w90,w91,w111,w124,w140,w163,w183],[w90,w111,w124,w125,w140,w163,w183],[w90,w111,w124,w140,w143,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l8_10 : LevelN true n114_T 8 n114_d8_10 :=
  levelStep_fast (nl := 123) (nx := n114_x7) (hintWords 512 7 [0x1008040203c1e0f,0x100804020100804,0x100804025ac1604,0x101a04020102208,0x3c1e04020300804,0x100804070101e0f,0x100810020100808,0x100804024100804,0x100804020101004,0x3c0804110100804,0x1008040203c1e0f,0x100804020101004,0x1008040201c0804,0x100804020101e0f,0x3c1e0836020d808,0x204c080c020106c,0x20101a0d03c1e1a,0x2c000f0403de078,0x1008020000808,0x100007000200004,0x20100b0003c1e00,0x3c1600040201600,0x2000080403c000f,0x2c1003040001003,0x100b05800a400,0x38346b358681000,0xc1008018381e0f,0x1ac000b000000000,0x1e0005800160b,0x2c0008000200003,0x3c1e00040001008,0x2006080000c000f,0x5c1c0f3583c1c00,0x201e03018201003,0x1034040d0343403,0x680e1a02068341a,0x2cd808040103407,0x3c1e0f04020166c,0x681e0f0783c1c1a,0x20100804040340c,0x34381f0e034181a,0x683408361b0100d,0x1e0340f07868341a,0x20d86c041e01008,0x68341a0d068341a,0x701008068681e0f,0x20d808041b01008,0x20f008041b01e0f,0x3c1e0f0786810c5,0x68100804020341a,0x100804078201e1a,0x100804020100804,0x100804020100804,0x180804030181c04,0x100806040100804,0x100806020100806,0x100c0b020100c08,0x181a04020181804,0x3c0c0f030380c04,0x181e06080180806,0x100804020100c08,0x1008040201c0804,0x180804030100c06,0x180c080b8202e08,0x184c080c0200c0e,0x201006070180c0e,0x1606030180c06,0x10080582c0051,0x100008040201600,0x1acd66b020201600,0x20060e030181c6b,0x608,0x2000040001c0004,0x2c000b059ac000b,0x1000018000c00,0x1000040201000,0xc1600030001008,0x2010000400c1000,0x181600040201600,0x2c000f0303c0008,0x1003078001003,0x381c06358181c08,0x180c03018201003,0x341a0d0f8341a03,0x341a1a0405c2e08,0x100c1d06a04340d,0x180c0e020341a06,0x5c1006040200c0e,0x341a0d068681017,0x18080d0d1741a0d,0x181c07068100c07,0x200c08040181c06,0x2c0c080405c1017,0x180c080585c1006,0x1902083c0200c0e,0x180c0e070201008,0x201008040181c0e,0x3c0c0f030380c06,0x181e06060182006,0x180c06030400c08]) n114_cfg n114_l7 n114_len7 rfl (by decide +kernel)
def n114_d8 : List (List Nat) := (((n114_d8_0 ++ n114_d8_1) ++ (n114_d8_2 ++ (n114_d8_3 ++ n114_d8_4))) ++ ((n114_d8_5 ++ (n114_d8_6 ++ n114_d8_7)) ++ (n114_d8_8 ++ (n114_d8_9 ++ n114_d8_10))))
theorem n114_l8 : LevelN true n114_T 8 n114_d8 := (LevelN_append (LevelN_append (LevelN_append n114_l8_0 n114_l8_1) (LevelN_append n114_l8_2 (LevelN_append n114_l8_3 n114_l8_4))) (LevelN_append (LevelN_append n114_l8_5 (LevelN_append n114_l8_6 n114_l8_7)) (LevelN_append n114_l8_8 (LevelN_append n114_l8_9 n114_l8_10))))
def n114_x8 := toC16 n114_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len8 : 126 = n114_d8.length := by decide +kernel
def n114_d9_0 : List (List Nat) := [[w90,w120,w124,w140,w163,w183],[w56,w90,w124,w140,w163,w183],[w90,w111,w124,w137,w140,w163,w183],[w37,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w154,w163,w183],[w19,w90,w111,w124,w140,w163,w183],[w85,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w173,w183],[w11,w90,w111,w124,w140,w163,w183],[w63,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w191],[w2,w90,w111,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_0 : LevelN true n114_T 9 n114_d9_0 :=
  levelStep_fast (nl := 126) (nx := n114_x8) (hintWords 512 7 [0x242412048542a15,0x49e61204849e409,0x501213093d426f4,0x502609048502813,0x4c28130a025ec14,0x2412090984c2613,0x501214048501209,0x25f0090985012f7,0x3ec261304be812f9,0x5414140a85426fc,0x542a5b0a8281415,0x542a150a8542a0a,0x281412090282a15,0x17424fd09028245b,0x28140a31849fc12,0x54141505054140a,0x28b60a0a85414ff,0x400ba5b0516c145b,0x10081202010c65d,0x10240b088442212,0x44086b088440811,0x103004090102e04,0x100e0403810086c,0x4c08150204c0812,0x100e11020440e04,0x1c08070201c0807,0x2cd60b35848220b,0x404166c0585c1617,0x4408113582c226c,0x102c1708810226b,0x4cd816020482f02,0x5c2604091b20604,0x44d86c3585cd611,0x4422110c05cd817,0x2c28130902c240b,0x4816150a8481613,0x441611358441611,0x2e08170b02c226b,0x414d813058582e12,0x484c0b099b0240b,0x48161108848161d,0x1ac2211358442211,0x1b0d81d0b8744c17,0x2c2a0b058441626,0x2cd61105844220b,0x54166c0585c1615,0x5c161135844166b,0x2cd80b0885e0c0b,0x1ac221705844d907,0x1b02e11361b0d617,0x1008f202010e417,0x44220408810225b,0x440811020481a11,0x103a040e8103a11,0x100e0403810081d,0x540807088102207,0x16c2a040a4202604,0x1c08070204c0815,0x341a11038100e04,0x440811020442211,0x442211088442211,0x441a11088461211,0x342211850342212,0x102c1d068441a11,0x4c3a16024303b0b,0x20c2604870761a04,0x34221108a0e1e22,0x4c1a14098481a12,0x44220d0a854240d,0x481a11088441a11,0x481b10110581a11,0x362228098342c22,0x7c241f0684d0612,0x44221108844240d,0x742211088481a11,0x20c3a280e8a03a22,0x441a0d0f8343e0d,0x7c1a1f06834220d,0x341a110f8343e0d,0x442211088442211,0x441a11088442312,0x89060d08834220d,0x581c120b0590713,0x582c0e0a04c2c16,0x481c16070542a16,0x582c0e088382c0e,0x582c16074562816,0x581c160b0382211,0x7426160b03a2c16,0x5c1c12090742412,0x59101d0ea201c17,0x742c0e0b0582c12,0x382e17070483a6f,0x39105d4ac5d2688,0x174de6f4a8382c16,0x381c0e0b8382e0e,0x5c240e8c05c1c0e,0x2202c0e0b4642c0e,0x581c1607271106f,0x65fa04023cc0804,0x1044040d0104c04,0x580812078582416,0x1030040c0582c04,0x4680e04038100e04,0x1c1e0f0201e3604,0x102a0f0983c2a04,0x6434070201c0813,0x642c0f078583419,0x4713e1107c081e11,0x68311f0cc7a3a19,0x42c1e110d0681e0f,0x68441a90068220f,0x581e16090481e18,0x48831210784c300f,0x481e160b058260f,0x70260f0a04c241c,0x493e11078542a12,0x68220f089e8240f,0x481e110d0481f23,0x481f240904c1ef1,0x16838120e0742612,0x74347a0e848f412,0x58240f0b058341d,0x1e8241d090742c12,0x16a4a1c0d070b41c,0x168380f078703526,0x68f47a0d070b41c,0x49c247a0b03c1e16,0x3e500f0d048247a,0x58441a1106a521a,0x11e2160203c2c0f,0x5408160204c0816,0x12572a0b0382c04,0x580811088581c16,0x3822160b0125816,0x125a160b0102c16,0x11e8040204c2c16,0x25c081702038ba04,0x580816070105004,0x10de040c0582416,0x4b80e04038100e04,0x1c08070201cba04,0x382e0e038100e04,0x5c1c0e070381c17,0x582c0e0bcc01d2f,0x581c184b9bd2e0e,0x1008f5020102c0e,0x10dc043601010fe,0x4c0812021bc0828,0x102604090202612,0x101004038102613,0x1c0807990126207,0x100e04040100e04,0x4c08150204c0815,0x20d80836020d808,0x22681b99820106c,0x40c08110406c101b,0x1ba6c6e9a8202204,0x44dc7804020dc6f,0x1be6e78088121a04,0x4840816379bc1008,0x4824089c1bc2c04,0x4826120404c261d,0x542418098202813,0x481012040441015,0x22721d088202208,0x4e8de16040450412,0x6c24080b1bc2408,0x2024180e848261d,0x2083a1d41020d86c,0x20261d37874301d,0x1b0d808098482612,0x20a78189d84d0408,0x20101337860266f,0x1b0106c041b01013,0x48101b04020d808,0x21046f414f50408,0xde08041bcf008]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9_1 : List (List Nat) := [[w90,w124,w140,w158,w163,w183],[w20,w90,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w174,w183],[w44,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w192],[w90,w111,w140,w163,w183,w192],[w3,w90,w111,w140,w163,w183],[w90,w111,w124,w140,w163,w180,w183],[w27,w90,w111,w124,w140,w163,w183],[w90,w111,w124,w140,w163,w183,w195],[w90,w111,w124,w140,w163,w183,w198],[w6,w90,w111,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l9_1 : LevelN true n114_T 9 n114_d9_1 :=
  levelStep_fast (nl := 126) (nx := n114_x8) (hintWords 512 7 [0x442211088442211,0x16cb6130a04cb611,0x4ee6213974963517,0x442211088442213,0x442211088442211,0x442211088467c11,0x442211088442215,0x4c265b0996c2211,0x4e813f0984c2613,0x442a150ad042a15,0x542215088442211,0x20c2a15418542a15,0x442211088442211,0x4c9065d9346cba11,0x44221108845073c,0x468411088442211,0x442343088442211,0x5110611088442211,0x2c38140e02d065d,0x3a0c0b058441c15,0x3c1e0e0d044221a,0x481f02078481c0e,0x2dbc6c3604a8a0e,0x2c221c0582c160b,0x2c1c0f0782c3411,0x4c16150784c1e15,0x38160e0e02cd80b,0x2c220f0b0441c0b,0x518160e0b0581616,0x3c220f0702c220e,0x3c220f08838220e,0x44d86c0d0441c11,0x3c1c0f07044220f,0x3e900ea383c260e,0x5817490b0581613,0x2c260b0b02c2416,0x2c2216058541616,0x44d61605844d616,0x528d816058582c0e,0x502a0b099b02c0b,0x38160b070541612,0x582c0e35844226b,0x2c16e0361b0240e,0x4416110882c160b,0x1b0160e05858166b,0x441c11058382a0b,0x441c16058581c0b,0x2c220ea582c1c16,0x1ac2c0e358442c0e,0x581c6c07044d86c,0x202a0b09850260b,0x44110705c041611,0x4a3a1735844226b,0x6c2608998202617,0x5302408818202412,0x54161305844114d,0x4416110882c2208,0x2016170584c166b,0x2026080a82c2608,0x4416110404c1615,0x2c22080882c2208,0x44114b058441146,0x4c1011088441011,0x5cd6110b84c2208,0x20226b08820106b,0x202e11358441011,0x228e080b05cde08,0x542211045382e16,0x42422ff0a84dee13,0x4e5f278f4602312,0x5429e1b0986e681b,0x5082b3e09846a551,0x4c26130a84c2a11,0x442615098542613,0x4c228308d502353,0x6c3613ab046aa11,0x44235aacd62ae13,0x442211088442211,0x442211088442211,0x483611088442211,0x4422150a84c2813,0x4e60128f8482211,0x4422110884c241b,0x4c2615098542211,0x4422110884c2613,0x6c3613088442211,0x16c1a1c7c0701a13,0x4281a1a088442211,0x3c1f190b044340d,0x3e160f0956c2d28,0x20e7b3641d76b812,0x70221a0e034380d,0x703543089d81a11,0x4c1e150e0701e0f,0x34380d098702a0f,0x3c2c1a06834341c,0x3c2211088581e11,0x442211088441e11,0x58221a088442353,0x582c1a0b068220f,0x3c1a110d5781a1a,0x5802d5f078582211,0x58ec5610784d060f,0x3ac81a0b038260f,0x4c3416070483416,0x382c0e0a8682c0e,0x583411070581c11,0x682c0e0b0581c11,0x7c1a130d0581d65,0x5c2e0e2d8343ef9,0x581c1a06834340e,0x1bcde83074a4341a,0x34340e0b85c1c83,0x68340e0d0441a11,0x5c1c1f0687c1a0e,0x381c11070382e0e,0x5c220eaa05c1c16,0x58221a0b0682c0e,0x598340e068681a1a,0x7df41f068682c0e,0x44106c36020b60d,0x1bc4422378441a0d,0x210683098201013,0x1b0108341848110d,0x441a1106834106c,0x201a1f0687c1a0d,0x202608418343e08,0x1b0106c0404c1a15,0x20c100836020d808,0x441011040202208,0x5781a11088202208,0x202211088342211,0x1bc26110684c1a11,0x5841016379bc1008,0x442208419bc2c08,0x22005a0e3ec385a,0x6844220d020d86c,0x2010130b03c1e16,0x481f210784ace13,0x68106c36022d368,0x3c381aa216a7e1c,0x7038080404c380f,0x4c38150784c1e15,0x3c1e0836020d808,0x2036080d820106c,0x20220fa383c2208,0x598340faf83c356a,0x3c221a3c020101a,0x582d6b0d0441f61,0x4c1e13078581013,0x582c080b0581013,0x5810120b058116c,0x202a160b0202616,0x441016045b41016,0x582c08b70582c08,0x6c2c080b0581c11,0x20ba5f09bf0265f,0x206270f408202e17,0x201013070582c0e,0x4d02080b85c1013,0x582c0e40974bf40,0x5c101304020260e,0x201c08070202e08,0x581c080d8203608,0x2010810b0382d60,0x582c16040581c78,19]) n114_cfg n114_l8 n114_len8 rfl (by decide +kernel)
def n114_d9 : List (List Nat) := (n114_d9_0 ++ n114_d9_1)
theorem n114_l9 : LevelN true n114_T 9 n114_d9 := (LevelN_append n114_l9_0 n114_l9_1)
def n114_x9 := toC16 n114_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len9 : 24 = n114_d9.length := by decide +kernel
def n114_d10_0 : List (List Nat) := [[w90,w111,w124,w140,w163,w183]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_l10_0 : LevelN true n114_T 10 n114_d10_0 :=
  levelStep_fast (nl := 24) (nx := n114_x9) (hintWords 512 7 [0x45e4150a3c42815,0x45ecf508845e8f3,0x3f1f61b7d3e5f0f7,0x16c22110a854221b,0x54281508bf82afd,0x4422140a8502a14,0x4600117f8442211,0x410221b818460501,0x6c3611830460a11,0x6e1107]) n114_cfg n114_l9 n114_len9 rfl (by decide +kernel)
def n114_d10 : List (List Nat) := n114_d10_0
theorem n114_l10 : LevelN true n114_T 10 n114_d10 := n114_l10_0
def n114_x10 := toC16 n114_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_len10 : 1 = n114_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n114_L : LowN true n114_R n114_T 11 :=
  lowSearch n114_B n114_l10 (by decide +kernel)


def raw : Nat := 12297828726601809695
def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n114_T) (V := 13) (p0 := 0) (p1 := 6) (p2 := 14) (p3 := 46)
    (by decide +kernel) (by decide +kernel) n114_B n114_L h hlt

end PEqualNP.Outside.V_meta_128113__k13

theorem PEqualNP.Outside.V_meta_128113__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828726601809695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297828726601809695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128113__k13.upper, PEqualNP.Outside.V_meta_128113__k13.lower⟩

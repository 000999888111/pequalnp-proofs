import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127610__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xcccccccccccccccccccccccccccccccc
def w3:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w4:=0xffff0000ffff0000ffff0000ffff0000
def w5:=0xffffffff00000000ffffffff00000000
def w6:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w7:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w8:=0x22222222222222222222222222222222
def w9:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w10:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w11:=0xfafafafafafafafafafafafafafafafa
def w12:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w13:=0x44444444444444444444444444444444
def w14:=0x88888888888888888888888888888888
def w15:=0xffffffffccccccccffffffffcccccccc
def w16:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w17:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w18:=0xffffffffeeeeeeeeffffffffeeeeeeee
def w19:=0xeeeeeeee00000000eeeeeeee
def w20:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w21:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w22:=0xdddd0000dddd0000dddd0000dddd0000
def w23:=0x33330000333300003333000033330000
def w24:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w25:=0xcccc0000cccc0000cccc0000cccc0000
def w26:=0x55555555444444445555555544444444
def w27:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w28:=0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e
def w29:=0x30303030303030303030303030303030
def w30:=0xffffffff0e0e0e0effffffff0e0e0e0e
def w31:=0x4040404040404040404040404040404
def w32:=0xffffffff0a0a0a0affffffff0a0a0a0a
def w33:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w34:=0x33303330333033303330333033303330
def w35:=0xffff0404ffff0404ffff0404ffff0404
def w36:=0x54545454545454545454545454545454
def w37:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w38:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w39:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w40:=0x32323232323232323232323232323232
def w41:=0xaaaaaaaa00000000aaaaaaaa
def w42:=0x55505550555055505550555055505550
def w43:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w44:=0xffff0000cccc0000ffff0000cccc0000
def w45:=0x11101110111011101110111011101110
def w46:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w47:=0x66666666666666666666666666666666
def w48:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w49:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w50:=0xcececececececececececececececece
def w51:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w52:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w53:=0xffffffff22222222ffffffff22222222
def w54:=0xffff0000cccc0000ffff0000cccc
def w55:=0xff00ff00ee00ee00ff00ff00ee00ee
def w56:=0x33333333222222223333333322222222
def w57:=0xaaaaaaaa88888888aaaaaaaa88888888
def w58:=0xcccf0000cccf0000cccf0000cccf0000
def w59:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w60:=0xffff0000eeee0000ffff0000eeee0000
def w61:=0x222222220000000022222222
def w62:=0x30fc30fc30fc30fc30fc30fc30fc30fc
def w63:=0xffff2222ffff2222ffff2222ffff2222
def w64:=0xf000f000e000e000f000f000e000e
def w65:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w66:=0x30f030f030f030f030f030f030f030f0
def w67:=0x50505050505050505050505050505050
def w68:=0x55550000555500005555000055550000
def w69:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w70:=0xaaaf0000aaaf0000aaaf0000aaaf0000
def w71:=0xbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
def w72:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w73:=0xcccccccceeeeeeeecccccccceeeeeeee
def w74:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w75:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w76:=0xecececececececececececececececec
def w77:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w78:=0xfefefefefefefefefefefefefefefefe
def w79:=0xff04ff04ff04ff04ff04ff04ff04ff04
def w80:=0xcccccccc00000000cccccccc
def w81:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w82:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w83:=0x33003300330033003300330033003300
def w84:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w85:=0x40404040404040404040404040404040
def w86:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w87:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w88:=0xa8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
def w89:=0xbabababababababababababababababa
def w90:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w91:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w92:=0xf500f500f500f500f500f500f500f500
def w93:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w94:=0xffffffff0c0c0c0cffffffff0c0c0c0c
def w95:=0xffffffff44444444ffffffff44444444
def w96:=0x444444440000000044444444
def w97:=0x2020202020202020202020202020202
def w98:=0x22202220222022202220222022202220
def w99:=0x2222ffff2222eeee2222ffff2222eeee
def w100:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w101:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w102:=0x888a888a888a888a888a888a888a888a
def w103:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w104:=0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
def w105:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w106:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w107:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w108:=0xcccccccc88888888cccccccc88888888
def w109:=0xcdcd0000cdcd0000cdcd0000cdcd0000
def w110:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w111:=0xddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0
def w112:=0xeeeceeeceeeceeeceeeceeeceeeceeec
def w113:=0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
def w114:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w115:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w116:=0xffff3232ffff3232ffff3232ffff3232
def w117:=0xffffffffcccc0000ffffffffcccc0000
def w118:=0x555500000000000055550000
def w119:=0xa2a2a2a200000000a2a2a2a2
def w120:=0xbbbbaaaa00000000bbbbaaaa
def w121:=0xc4c4c4c400000000c4c4c4c4
def w122:=0xeeeeaaaa00000000eeeeaaaa
def w123:=0xf5f5000000000000f5f50000
def w124:=0xffff000000000000ffff0000
def w125:=0xfcfc0000fcfc0000fcfc0000fcfc
def w126:=0xffff0000eeee0000ffff0000eeee
def w127:=0xf000f000f000f000f000f000f000f0
def w128:=0xff00ff000e000e00ff00ff000e000e
def w129:=0x8080808080808080808080808080808
def w130:=0x8cc08cc08cc08cc08cc08cc08cc08cc
def w131:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w132:=0xace0ace0ace0ace0ace0ace0ace0ace
def w133:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w134:=0xf000f000f000f000f000f000f000f00
def w135:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w136:=0xf0f00000f0f00000f0f00000f0f0000
def w137:=0x20202020202020202020202020202020
def w138:=0x22222222eeeeeeee22222222eeeeeeee
def w139:=0x222a222a222a222a222a222a222a222a
def w140:=0x3232fafa3232fafa3232fafa3232fafa
def w141:=0x33333333666666663333333366666666
def w142:=0x3333ffff2222aaaa3333ffff2222aaaa
def w143:=0x36363636363636363636363636363636
def w144:=0x44404440444044404440444044404440
def w145:=0x444c444c444c444c444c444c444c444c
def w146:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w147:=0x50f050f050f050f050f050f050f050f0
def w148:=0x51515050515150505151505051515050
def w149:=0x54545050545450505454505054545050
def w150:=0x55555555111100005555555511110000
def w151:=0x55555555444400005555555544440000
def w152:=0x55555555666666665555555566666666
def w153:=0x66646664666466646664666466646664
def w154:=0x70707070707070707070707070707070
def w155:=0x77707770777077707770777077707770
def w156:=0x77777777666666667777777766666666
def w157:=0x80808080808080808080808080808080
def w158:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w159:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w160:=0x8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0c
def w161:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w162:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w163:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w164:=0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa
def w165:=0xaaaaaaaa22222222aaaaaaaa22222222
def w166:=0xaaaaaaaaffffaaaaaaaaaaaaffffaaaa
def w167:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w168:=0xafafaaaaafafaaaaafafaaaaafafaaaa
def w169:=0xb4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4
def w170:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w171:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w172:=0xcccc0000eeeeaaaacccc0000eeeeaaaa
def w173:=0xcccccccc44444444cccccccc44444444
def w174:=0xcece0a0acece0a0acece0a0acece0a0a
def w175:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w176:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w177:=0xdcfcdcfcdcfcdcfcdcfcdcfcdcfcdcfc
def w178:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w179:=0xeecceecceecceecceecceecceecceecc
def w180:=0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
def w181:=0xeeef0000eeef0000eeef0000eeef0000
def w182:=0xf000f000f000f000f000f000f000f000
def w183:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w184:=0xf300f300f300f300f300f300f300f300
def w185:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w186:=0xf3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0
def w187:=0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
def w188:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w189:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w190:=0xfc30fc30fc30fc30fc30fc30fc30fc30
def w191:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w192:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w193:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w194:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w195:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w196:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w197:=0xffccffccffccffccffccffccffccffcc
def w198:=0xffff0000aaaa0000ffff0000aaaa0000
def w199:=0xffff0000cece0000ffff0000cece0000
def w200:=0xffff0000eeee2222ffff0000eeee2222
def w201:=0xffff3030ffff3030ffff3030ffff3030
def w202:=0xffffaeaeffffaeaeffffaeaeffffaeae
def w203:=0xffffccccffffccccffffccccffffcccc
def w204:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w205:=0xffffffff02020202ffffffff02020202
def w206:=0xffffffff2222aaaaffffffff2222aaaa
def w207:=0xffffffff33330000ffffffff33330000
def w208:=0xffffffff3b3b0a0affffffff3b3b0a0a
def w209:=0xffffffff55550000ffffffff55550000
def w210:=0xffffffff88888888ffffffff88888888
def w211:=0xffffffff8888aaaaffffffff8888aaaa
def w212:=0xffffffffaaaa0000ffffffffaaaa0000
def w213:=0xffffffffaeaeaeaeffffffffaeaeaeae
def w214:=0xffffffffcecececeffffffffcececece
def w215:=0xffffffffeeeeaaaaffffffffeeeeaaaa
def s1_T : Nat := 0x28282828282828282828282828282828
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,8,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (5,4)) (RL (5,2))) (RN (RL (3,1)) (RL (5,1)))) (RN (RN (RL (3,2)) (RL (3,4))) (RN (RL (5,7)) (RL (3,7))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w14,w27],[1,4,2]),([w16,w8],[1,3])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w27,w1,w2],[3,4,1,2,0]),([w16,w1,w2],[4,3,2,1,0]),([w14,w1,w0],[3,4,1,2,5,0]),([w8,w1,w0],[3,4,2,1,6,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w1,w2,w0],[1,2,3,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w1,w72],[1,2]),([w87,w2],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w9,w1,w2],[1,2,5,3,0]),([w1,w21,w2],[1,2,4]),([w27,w1,w2],[3,4,2]),([w16,w1,w2],[3,4,1,5,0])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w1,w2,w0],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w1,w2,w0],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x28ac28ac28ac28ac28ac28ac28ac28ac
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[0,1,2])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s4_B s1_B s1_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(0,1,2)]))) (RL (0,[(0,0,1)]))) (RN (RL (1,[])) (RL (1,[(0,0,2)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2)]))) (RL (0,[(2,0,1)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,2)])))))
def s4_t : Tabs := (10,27,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (2,4))) (RN (RL (11,9)) (RL (13,14)))) (RN (RN (RL (5,1)) (RL (5,0))) (RL (3,1)))) (RN (RN (RN (RL (2,10)) (RL (3,6))) (RN (RL (7,15)) (RL (11,1)))) (RN (RN (RL (2,0)) (RL (3,0))) (RL (5,9))))) (RN (RN (RN (RN (RL (2,6)) (RL (13,9))) (RN (RL (11,15)) (RL (11,8)))) (RN (RN (RL (13,15)) (RL (5,6))) (RL (7,1)))) (RN (RN (RN (RL (11,10)) (RL (13,12))) (RL (2,1))) (RN (RN (RL (7,6)) (RL (11,14))) (RL (5,12)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w9,w24,w12],[12,4,1,3,6]),([w62,w24,w0],[12,6,1,4]),([w9,w88,w12],[4,1,12,3,6]),([w20,w84,w1],[2,1,8,28]),([w9,w62,w1],[2,4,1,28,29]),([w9,w1,w110],[1,4,7,3,30]),([w20,w24,w21],[12,8,1,2,6])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w20,w14,w27,w0],[12,11,6,4,5]),([w1,w2,w110,w0],[1,4,3,2,7,30,28,0]),([w84,w1,w0,w3],[1,7,4,3,11,2,5,30]),([w88,w12,w2,w0],[4,1,2,10,12,6,0])]
noncomputable def s4_G3x1:=[([w82,w36,w2,w0],[1,4,9,3,2,13,5,6]),([w1,w12,w0,w10],[1,4,2,12,13,6,3,9,5]),([w1,w2,w0,w190],[7,6,1,2,8,4,29,28]),([w132,w1,w2,w0],[1,3,2,8,9,6,21,30]),([w24,w12,w2,w0],[4,1,2,10,12,6,0]),([w1,w106,w10,w3],[1,4,9,2,6,12,5,29]),([w1,w177,w0,w3],[1,2,4,10,12,29,5,28,30])]
noncomputable def s4_G3x2:=[([w1,w75,w0,w10],[1,3,4,13,6,12,9,5]),([w36,w12,w0,w10],[1,4,3,6,12,9,5]),([w1,w74,w0,w10],[1,6,4,9,3,12,5,28]),([w62,w1,w12,w0],[4,1,2,10,3]),([w1,w12,w76,w0],[8,2,4,7,1,9,6,3,5]),([w62,w1,w2,w0],[3,1,4,2,9,28,0])]
noncomputable def s4_G3x3:=[([w20,w24,w2,w0],[8,2,1,10,12,6,0]),([w24,w2,w0,w3],[8,3,12,6,2,10,16]),([w24,w2,w0,w77],[12,6,8,2,10,16,28]),([w27,w2,w0,w92],[12,6,3,30,5]),([w88,w2,w0,w3],[12,6,8,2,10,28])]
noncomputable def s4_G3x4:=[([w1,w90,w10,w3],[8,3,4,5,12,14,2,6,9]),([w16,w9,w1,w12],[7,3,13,6,4,5,0]),([w1,w21,w76,w3],[8,3,4,7,9,2,14,6]),([w20,w9,w29,w1],[1,8,9,2,0]),([w9,w14,w27,w3],[3,11,6,12,10,1,8,30])]
noncomputable def s4_G3x5:=[([w9,w1,w75,w0],[1,4,3,6,2]),([w24,w21,w2,w3],[1,3,8,16,6,10,2,12,0]),([w36,w2,w0,w77],[1,5,3,2,8,13,9,10,30]),([w9,w66,w1,w3],[1,4,3,2,7,9,15,5]),([w9,w66,w1,w12],[1,4,7,2,3,9,6]),([w9,w1,w12,w0],[1,4,6,3,2]),([w84,w1,w2,w3],[8,5,3,1,2,16,14,28,0]),([w82,w24,w2,w0],[1,6,3,2,10,12,8,17,28]),([w9,w1,w74,w0],[1,4,3,7,2,15,5,28]),([w9,w1,w12,w93],[1,7,10,4,5,3,0])]
noncomputable def s4_G3x6:=[([w160,w1,w0,w3],[7,5,4,1,3,2,15,28]),([w9,w24,w2,w3],[1,4,3,12,2,10,6,0]),([w20,w1,w21,w10],[1,8,3,2,6,7,5,0]),([w24,w12,w0,w10],[1,4,2,13,6,3,0]),([w20,w8,w14,w0],[2,5,8,4,12,9]),([w130,w1,w2,w0],[1,2,5,8,29]),([w62,w1,w0,w10],[1,4,3,6,9,28,0]),([w86,w1,w12,w0],[1,4,7,2,6,3,5]),([w9,w1,w12,w10],[1,4,2,3,6,5,28,0]),([w9,w27,w1,w12],[3,6,12,19,10,1])]
noncomputable def s4_D3:=(BN (BN (BN (BL s4_G3x0) (BN (BL s4_G3x1) (BL s4_G3x2))) (BL s4_G3x3)) (BN (BN (BL s4_G3x4) (BL s4_G3x5)) (BL s4_G3x6)))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x2 : K true s4_T s4_t 2 s4_D2 s4_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x3 : K true s4_T s4_t 2 s4_D2 s4_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x4 : K true s4_T s4_t 2 s4_D2 s4_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x5 : K true s4_T s4_t 2 s4_D2 s4_G3x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x6 : K true s4_T s4_t 2 s4_D2 s4_G3x6 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LN (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LN (LL s4_B s4_W s4_I2 s4_C3x1) (LL s4_B s4_W s4_I2 s4_C3x2))) (LL s4_B s4_W s4_I2 s4_C3x3)) (LN (LN (LL s4_B s4_W s4_I2 s4_C3x4) (LL s4_B s4_W s4_I2 s4_C3x5)) (LL s4_B s4_W s4_I2 s4_C3x6)))
noncomputable def s4_G4x0:=[([w1,w106,w2,w0,w3],[4,1,7,3,18,6,29,9,28,0]),([w20,w27,w1,w2,w0],[11,3,9,6,4,7,1,5,19,2,0]),([w20,w16,w1,w2,w0],[3,6,11,9,1,7,2,4,5,8,21,28,0]),([w27,w103,w2,w0,w3],[12,6,8,2,4,35,24,30]),([w16,w1,w2,w0,w92],[7,6,3,9,2,1,5,21,30,28,0]),([w66,w1,w12,w2,w0],[4,1,7,10,11,29,9,28,0])]
noncomputable def s4_G4x1:=[([w1,w12,w0,w10],[1,4,3,6,2,10,7,13,9,5,0]),([w1,w12,w2,w0,w10],[1,4,2,10,6,17,7,5,34,0]),([w20,w1,w2,w0,w10],[1,8,2,10,6,9,5,31,0]),([w14,w1,w0,w10,w3],[3,11,2,10,7,8,9,12,5,30,32]),([w8,w1,w0,w10,w3],[3,2,7,6,8,4,1,5,10,30,33,0]),([w1,w2,w0,w10,w3],[1,3,4,2,6,17,7,5,10,30,29,28,0]),([w137,w1,w2,w0,w3],[7,2,9,10,8,4,1,6,5,14,29,28]),([w97,w1,w2,w0,w3],[1,4,2,7,6,10,9,5,29,28,0]),([w24,w1,w2,w0,w3],[6,7,10,2,3,11,1]),([w159,w1,w2,w0,w3],[9,2,7,10,3,8,1,16,14,29,28]),([w1,w12,w0,w10,w3],[1,4,2,10,13,12,9,3,5,28])]
noncomputable def s4_G4x2:=[([w36,w2,w0,w10,w3],[3,1,4,6,2,17,9,5,10,0]),([w9,w29,w1,w0,w3],[1,4,3,11,2,5,6,0]),([w1,w2,w76,w0,w3],[8,2,3,6,4,22,7,5,10,30,29,28,0]),([w1,w2,w50,w0,w3],[8,2,1,4,9,13,10,7,14,5,29,28,30]),([w29,w1,w2,w0,w3],[8,3,1,2,4,7,6,5,14,9,10,29,28]),([w83,w1,w0,w10,w3],[1,6,2,13,20,10,28,12,5,0]),([w20,w29,w1,w2,w0],[1,8,2,10,7,6,5,9,0])]
noncomputable def s4_G4x3:=[([w1,w21,w0,w10,w3],[1,3,11,8,4,9,7,2,5,0]),([w1,w12,w2,w0,w93],[4,1,7,10,29,6,3,34,28,0]),([w24,w2,w0,w3],[12,6,8,2,3,10,11,30,28,0]),([w1,w2,w0,w114,w3],[7,6,1,3,11,19,10,2,30,0]),([w154,w1,w2,w0,w3],[1,4,7,3,10,6,2,14,9,11,30,29,28]),([w27,w1,w12,w2,w0],[11,3,7,13,2,1,5,19,4,9,0]),([w16,w1,w12,w2,w0],[3,7,13,11,2,4,5,1,21,9,29,0])]
noncomputable def s4_G4x4:=[([w1,w2,w0,w188,w3],[7,6,1,3,10,24,16,29,28,30]),([w1,w2,w0,w77,w10],[1,4,3,2,6,17,7,10,5,28,0]),([w1,w2,w0,w93,w3],[7,6,1,4,10,29,28,30,0]),([w29,w1,w2,w74,w0],[8,3,1,4,7,2,5,9,14,10,28,0]),([w147,w1,w2,w0,w3],[7,1,4,6,10,29,28,0]),([w29,w1,w12,w2,w0],[8,1,4,2,10,5,9,7,14,0]),([w66,w1,w2,w0,w3],[4,1,7,3,10,6,29,9,28,0]),([w1,w2,w0,w185,w3],[7,6,1,4,3,29,15,28]),([w14,w27,w2,w0,w3],[3,11,12,4,1,2,19,22,30,0])]
noncomputable def s4_G4x5:=[([w157,w1,w2,w0,w3],[3,11,7,1,2,5,9,8,6,10]),([w129,w1,w2,w0,w3],[3,7,6,1,2,4,9,10,5,16,15,28,29]),([w1,w2,w0,w59,w3],[1,4,7,6,3,2,5,15,28,29]),([w86,w1,w2,w0,w3],[1,4,2,3,5,7,6,15,29,28,0]),([w101,w1,w2,w0,w3],[7,2,9,5,11,3,1,29,28]),([w87,w1,w2,w0,w3],[7,6,5,3,11,2,1]),([w29,w1,w0,w10,w3],[8,3,4,1,9,7,17,6,2,14,10,30,0]),([w9,w29,w1,w2,w3],[1,4,3,7,2,10,6,15,5,14,0])]
noncomputable def s4_G4x6:=[([w20,w1,w21,w2,w0],[1,8,11,3,5,7,4,6,2,9,0]),([w9,w1,w12,w2,w0],[1,4,11,3,7,2,6,5,14,0]),([w1,w72,w2,w0,w3],[1,2,3,5,8,16,7,13,9,15,29,28]),([w9,w1,w2,w10,w3],[1,3,4,5,17,2,10,14,6,18,30,0]),([w24,w2,w0,w10,w3],[3,1,4,2,6,17,12,10,30,0])]
noncomputable def s4_G4x7:=[([w8,w14,w2,w0,w3],[2,3,5,8,4,30,1,16,7,15,0]),([w146,w1,w2,w0,w3],[5,1,3,2,8,29,16,9,15,28]),([w100,w1,w2,w0,w3],[2,7,3,5,13,33,29]),([w131,w1,w2,w0,w3],[7,2,9,5,3,29,20,15,28]),([w133,w1,w2,w0,w3],[1,2,3,5,8,29,16,6,15,28]),([w9,w27,w1,w2,w3],[3,11,6,4,10,2,7,1,5,14,30,0]),([w16,w1,w2,w0,w193],[7,9,2,1,3,4,10,21,6,30,29]),([w1,w171,w2,w0,w3],[1,2,18,8,4,9,29,28])]
noncomputable def s4_G4x8:=[([w8,w1,w2,w0,w194],[2,5,3,7,8,31,16,29]),([w1,w2,w0,w92],[1,7,6,2,3,5,36,8,29,0]),([w1,w2,w179,w0,w3],[1,2,3,5,8,16,29,9,10,28]),([w1,w21,w2,w10,w3],[1,3,8,5,16,6,10,2,7,17,18,0]),([w158,w1,w2,w0,w3],[2,7,11,5,3,13,27,29]),([w163,w1,w2,w0,w3],[7,6,2,11,3,5,29]),([w9,w1,w21,w0,w3],[1,3,11,4,8,17,14,30]),([w29,w1,w2,w0,w115],[8,1,2,7,10,9,6,15,14,29])]
noncomputable def s4_G4x9:=[([w1,w21,w12,w2,w0],[1,4,11,3,8,2,9,5,17,7,0]),([w1,w2,w0,w77],[1,4,7,6,2,3,10,11,5,28]),([w9,w1,w12,w0],[1,4,6,3,7,5,13,2,28,0]),([w20,w9,w1,w2,w0],[8,4,3,11,1,9,2,5,6,0]),([w1,w2,w175,w0,w3],[1,2,3,5,8,16,29,9,10,28]),([w82,w1,w2,w0,w10],[1,3,6,2,10,16,8,17,9,18,29,0])]
noncomputable def s4_G4x10:=[([w1,w21,w2,w0,w3],[1,3,4,8,5,7,6,2,17,9,15,29,28]),([w27,w1,w21,w2,w3],[3,11,7,2,9,5,1,30,6,0]),([w16,w1,w21,w2,w3],[3,7,9,11,1,8,4,10,5,18,6]),([w16,w9,w1,w2,w3],[3,2,6,5,11,1,4,14,18,7,8,30,0])]
noncomputable def s4_G4x11:=[([w1,w2,w75,w0],[1,4,7,3,2,5,11,13,10,29,28,0]),([w8,w1,w2,w75,w0],[2,5,3,7,8,1,13,23,31,10]),([w29,w1,w21,w2,w3],[8,3,1,17,5,15,16,14,10,2,7,9,30]),([w1,w2,w74,w0],[1,4,7,3,2,9,5,29,28,30,0]),([w1,w2,w90,w0,w3],[7,8,4,3,9,5,6,2,15,30,29,28,0]),([w16,w27,w2,w0,w3],[7,3,6,11,9,30,4,0]),([w9,w83,w1,w0,w3],[1,4,5,18,7,20,9,2,28,0])]
noncomputable def s4_G4x12:=[([w9,w14,w1,w0,w3],[3,11,7,5,6,1,2,8,14,30,0]),([w9,w8,w1,w0,w3],[3,11,5,4,8,6,9,2,1,14,0]),([w9,w1,w2,w0,w3],[1,4,3,5,6,7,2,14,15,29,28,0]),([w1,w2,w0,w191,w3],[1,4,2,3,5,29,6,15,28]),([w9,w1,w12,w0,w3],[1,4,7,5,6,18,28,2,3,0])]
noncomputable def s4_G4x13:=[([w14,w1,w12,w2,w0],[2,10,3,1,7,8,30,13,12,5,32]),([w20,w14,w1,w0],[7,11,2,10,9,1,6,32,8,31,0]),([w20,w14,w1,w2,w0],[2,5,3,1,10,30,7,8,9,25,0]),([w8,w1,w12,w2,w0],[2,5,8,3,1,31,13,7,23,10]),([w20,w8,w1,w0],[2,5,7,11,4,8,9,6,13,1,34,33,32,0]),([w20,w8,w1,w2,w0],[2,5,8,34,3,1,9,26,0]),([w100,w1,w12,w2,w0],[2,5,13,7,10,29,4,30,33]),([w1,w12,w2,w0],[1,4,2,5,3,11,7,13,10,28,0])]
noncomputable def s4_D4:=(BN (BN (BN (BL s4_G4x0) (BN (BL s4_G4x1) (BL s4_G4x2))) (BN (BL s4_G4x3) (BL s4_G4x4))) (BN (BN (BN (BL s4_G4x5) (BL s4_G4x6)) (BN (BN (BL s4_G4x7) (BL s4_G4x8)) (BL s4_G4x9))) (BN (BL s4_G4x10) (BN (BL s4_G4x11) (BN (BL s4_G4x12) (BL s4_G4x13))))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x9 : K true s4_T s4_t 3 s4_D3 s4_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x10 : K true s4_T s4_t 3 s4_D3 s4_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x11 : K true s4_T s4_t 3 s4_D3 s4_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x12 : K true s4_T s4_t 3 s4_D3 s4_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x13 : K true s4_T s4_t 3 s4_D3 s4_G4x13 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LN (LL s4_B s4_W s4_I3 s4_C4x1) (LL s4_B s4_W s4_I3 s4_C4x2))) (LN (LL s4_B s4_W s4_I3 s4_C4x3) (LL s4_B s4_W s4_I3 s4_C4x4))) (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x5) (LL s4_B s4_W s4_I3 s4_C4x6)) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x7) (LL s4_B s4_W s4_I3 s4_C4x8)) (LL s4_B s4_W s4_I3 s4_C4x9))) (LN (LL s4_B s4_W s4_I3 s4_C4x10) (LN (LL s4_B s4_W s4_I3 s4_C4x11) (LN (LL s4_B s4_W s4_I3 s4_C4x12) (LL s4_B s4_W s4_I3 s4_C4x13))))))
noncomputable def s4_G5x0:=[([w1,w2,w0,w10,w3],[1,3,4,6,2,10,11,30,17,7,5,28,29,0]),([w27,w1,w2,w0,w3],[7,6,3,11,4,2,30,35,1,29,0]),([w16,w1,w2,w0,w3],[7,3,9,2,1,11,30,6,37,4,8,29,28,0]),([w29,w1,w2,w0,w3],[8,3,1,2,7,4,9,10,11,6,5,28,14,30,29,0])]
noncomputable def s4_G5x1:=[([w1,w21,w2,w0,w3],[1,3,4,11,7,5,9,8,18,6,2,17,30,29,28,0]),([w14,w1,w2,w0,w3],[2,3,10,11,7,1,30,5,32,8,29,0]),([w8,w1,w2,w0,w3],[2,3,5,7,4,11,8,30,33,1,29,28,0]),([w1,w2,w182,w0,w3],[1,7,6,4,29,2,5,28,20,11,30,0]),([w9,w1,w2,w0,w3],[1,4,11,3,6,5,18,7,2,14,30,29,28,0]),([w103,w1,w2,w0,w3],[9,10,7,2,1,28,29,5,8,6,30,0]),([w83,w1,w2,w0,w3],[20,18,2,8,7,29,28,13,4,30,0]),([w1,w12,w2,w0],[1,4,2,10,7,3,11,5,34,28,29,0]),([w20,w1,w2,w0],[8,2,5,1,28,9,3,11,4,6,31,7,0]),([w1,w12,w2,w0,w3],[4,1,2,10,7,29,28,5,13,3,30,0]),([w134,w1,w2,w0,w3],[4,1,9,7,2,5,29,28,6,3,30,0])]
noncomputable def s4_D5:=(BN (BL s4_G5x0) (BL s4_G5x1))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1))
noncomputable def s4_G6x0:=[([w1,w2,w0,w3],[1,4,7,6,2,3,11,5,28,30,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x18181818181818181818181818181818
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,9,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w1,w76,w0],[3,2,6,5,1]),([w24,w2,w0],[1,2,5,6]),([w1,w2,w59],[1,2,4,3,6]),([w1,w2,w90],[3,4,2,1,5])]
noncomputable def s5_G2x1:=[([w9,w29,w1],[1,2,9]),([w1,w49,w2],[2,1,3,4,5]),([w1,w38,w0],[1,4,3,5,6]),([w2,w91,w0],[1,2,4,6,5]),([w86,w1,w0],[1,2,4,3]),([w101,w2,w0],[1,2,4,3]),([w1,w2,w39],[1,4,3,2,6]),([w40,w1,w0],[3,4,1,2]),([w36,w2,w0],[1,2,3,4]),([w14,w6,w0],[6,5,7]),([w16,w67,w2],[3,4,8])]
noncomputable def s5_D2:=(BN (BL s5_G2x0) (BL s5_G2x1))
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C2x1 : K true s5_T s5_t 1 s5_D1 s5_G2x1 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LN (LL s5_B s5_W s5_I1 s5_C2x0) (LL s5_B s5_W s5_I1 s5_C2x1))
noncomputable def s5_G3x0:=[([w27,w1,w2,w0],[3,4,1,6,2,8,5,0]),([w16,w1,w2,w0],[3,4,2,6,5,1,0]),([w67,w1,w2,w0],[4,3,1,5,2,6,0]),([w1,w2,w0,w11],[4,3,1,8,6,2,5,0]),([w29,w1,w2,w0],[2,1,3,5,4,6,0]),([w1,w2,w0,w10],[1,2,9,3,6,4,5,0]),([w1,w21,w2,w0],[1,2,3,6,9,5,4,0]),([w9,w1,w2,w0],[1,2,4,6,5,3,0]),([w14,w1,w2,w0],[5,6,2,4,3,1,0]),([w1,w2,w6,w0],[6,5,2,4,1,3,0]),([w8,w1,w2,w0],[5,6,1,4,3,2,7,0]),([w13,w1,w2,w0],[5,6,2,3,1,4,7,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
noncomputable def s5_G4x0:=[([w1,w2,w0],[1,2,3,4,5,6,0])]
noncomputable def s5_D4:=(BL s5_G4x0)
theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LL s5_B s5_W s5_I3 s5_C4x0)
theorem s5_L : LowN true s5_R s5_T 5 := lowSearchT s5_B s5_I4 63 (rfl)
def s6_T : Nat := 0x1880188018801880188018801880188
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s6_t : Tabs := (1,0,s6_C.map (mkCut true s6_Z),RE,RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w1,w2,w0],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x38a038a038a038a038a038a038a038a
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,10,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (8,10)) (RL (3,2))) (RL (1,5))) (RN (RL (7,5)) (RL (7,6)))) (RN (RN (RN (RL (1,0)) (RL (3,10))) (RL (8,0))) (RN (RL (8,12)) (RL (3,11))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w2,w0,w3,w196],[1,5,3,2,4,7,6]),([w1,w2,w10,w3],[2,6,8,9,1]),([w81,w2,w0,w3],[1,3,4,5,10])]
noncomputable def s8_D3:=(BL s8_G3x0)
set_option maxHeartbeats 0 in theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w1,w2,w0,w3],[2,1,3,4,6,5,8,7,11,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x3ca03ca03ca03ca03ca03ca03ca03ca
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D4 : BTree StP := BL []
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := levelEmpty
noncomputable def s9_G5x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s9_D5:=(BL s9_G5x0)
theorem s9_C5x0 : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_C5x0)
theorem s9_L : LowN true s9_R s9_T 6 := lowSearchT s9_B s9_I5 5 (rfl)
def s10_T : Nat := 0x6060606060606060606060606060606
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,7,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D0 : BTree StP := BL []
theorem s10_I0 : LevelNT true s10_T 0 s10_D0 := levelEmpty
noncomputable def s10_G1x0:=[([w16,w9],[1,2]),([w11,w10],[1,2])]
noncomputable def s10_D1:=(BL s10_G1x0)
theorem s10_C1x0 : K true s10_T s10_t 0 s10_D0 s10_G1x0 = true := rfl
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := (LL s10_B s10_W s10_I0 s10_C1x0)
noncomputable def s10_G2x0:=[([w16,w2,w0],[4,1,2,5,3,0]),([w2,w0,w11],[4,5,2,1,3,0]),([w1,w0,w10],[1,2,3,6,0]),([w9,w1,w0],[1,2,3,5,0])]
noncomputable def s10_D2:=(BL s10_G2x0)
set_option maxHeartbeats 0 in theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
noncomputable def s10_G3x0:=[([w1,w2,w0],[1,4,3,6,2,7,0])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 63 (rfl)
def s11_T : Nat := 0x6e006e006e006e006e006e006e006e
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s11_B s10_B s10_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0x280028002800280028002800280028
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s10_B s10_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s12_t : Tabs := (1,0,s12_C.map (mkCut true s12_Z),RE,RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D3 : BTree StP := BL []
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := levelEmpty
noncomputable def s12_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s12_D4:=(BL s12_G4x0)
theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_C4x0)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 5 (rfl)
def s13_T : Nat := 0x348ca000348ca000348ca000348ca
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,7,[1,0,2,3]),(0x550055005500550055005500550055,5,[1,2,4]),(0x55555555555555555555555555555555,6,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2,4]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[1,0,2,4]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,4,[0,2,4]),(0xcccc0000cccc0000cccc0000cccc,4,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s4_B s4_L rfl,mkSlice (w:=0) s13_B s5_B s5_L rfl,mkSlice (w:=0) s13_B s6_B s6_L rfl,mkSlice (w:=0) s13_B s8_B s8_L rfl,mkSlice (w:=0) s13_B s9_B s9_L rfl,mkSlice (w:=2) s13_B s11_B s11_L rfl,mkSlice (w:=8) s13_B s12_B s12_L rfl,mkSlice (w:=10) s13_B s10_B s10_L rfl,mkSlice (w:=2) s13_B s2_B s2_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,2),(1,4,3)]))) (RN (RL (0,[(2,0,2)])) (RL (0,[(2,0,1),(1,4,2)])))) (RN (RN (RL (1,[(0,0,1)])) (RL (0,[(3,1,2)]))) (RL (0,[(2,0,2),(1,4,1)])))) (RN (RN (RN (RL (6,[])) (RL (0,[(1,0,2),(2,4,1)]))) (RL (1,[(2,0,1),(1,3,2)]))) (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(1,1,2)]))) (RL (0,[(1,2,3)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (3,[(3,1,2)]))) (RL (0,[(2,0,2),(1,4,3)]))) (RN (RN (RL (4,[])) (RL (0,[(3,1,2),(3,4,0)]))) (RL (0,[(2,0,1),(2,4,2),(1,3,5)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (0,[(3,0,2),(1,4,1)]))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(2,0,1)]))) (RL (0,[(2,0,3),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,2),(3,4,3)]))) (RL (1,[(3,0,1)]))) (RN (RN (RL (0,[])) (RL (0,[(3,1,2),(1,4,3)]))) (RL (0,[(2,2,3)])))) (RN (RN (RN (RL (1,[(2,0,1)])) (RL (0,[(1,0,1),(2,4,2)]))) (RL (2,[(1,0,1),(0,0,1)]))) (RN (RN (RL (8,[])) (RL (0,[(1,1,2),(2,0,1)]))) (RL (0,[(2,0,3)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2)]))) (RL (0,[(2,0,1),(1,4,3)]))) (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(1,1,2),(2,4,0)]))) (RL (0,[(2,2,3),(1,4,1)])))) (RN (RN (RN (RL (0,[(2,0,1),(2,4,2)])) (RL (0,[(0,0,2),(1,4,1)]))) (RL (3,[(1,1,2)]))) (RN (RN (RL (0,[(1,1,2),(0,4,0)])) (RL (4,[(0,1,2),(1,4,0)]))) (RL (0,[(1,0,1)])))))))
def s13_t : Tabs := (49,35,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RL (16,0)) (RL (6,12))) (RL (16,18))) (RN (RL (7,5)) (RL (3,0)))) (RN (RN (RL (14,15)) (RL (3,18))) (RN (RL (6,4)) (RL (17,19))))) (RN (RN (RN (RN (RL (1,0)) (RL (6,5))) (RL (1,2))) (RN (RL (1,9)) (RL (7,2)))) (RN (RN (RL (6,22)) (RL (11,10))) (RN (RL (6,2)) (RL (7,23)))))) (RN (RN (RN (RN (RN (RL (7,15)) (RL (6,10))) (RL (11,15))) (RN (RL (16,20)) (RL (14,12)))) (RN (RN (RL (3,19)) (RL (6,0))) (RN (RL (3,2)) (RL (17,5))))) (RN (RN (RN (RL (1,5)) (RL (1,4))) (RN (RL (16,24)) (RL (11,27)))) (RN (RN (RL (11,9)) (RL (14,10))) (RN (RL (16,8)) (RL (3,5))))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0:=[([w49,w2,w11,w43,w4],[9,1,7,5,3,15,8,10,30,39]),([w1,w49,w2,w3,w35],[3,4,9,2,12,17,10,14,1]),([w1,w169,w2,w3,w4],[3,9,2,12,6,10,1,14,25,38,45]),([w1,w2,w0,w43,w35],[3,9,6,5,4,8,1,2,11,10,40]),([w143,w1,w0,w3,w4],[19,13,4,6,5,2,17,11,7,16]),([w46,w2,w0,w3,w35],[3,9,4,14,5,8,2,19,11,10,16,45]),([w1,w38,w0,w52,w4],[9,3,4,6,5,1,2,11,10,37]),([w1,w2,w0,w79,w35],[3,9,4,6,5,8,1,2,11,10,40]),([w1,w38,w0,w79,w4],[9,3,4,6,5,2,1,11,10,16,37]),([w1,w2,w39,w3,w35],[3,9,4,6,5,8,1,2,11,10,16]),([w1,w2,w0,w52,w35],[3,9,4,1,5,8,2,14,11,10,37]),([w2,w0,w3,w35,w202],[4,13,2,8,14,3,5,12,19,10,45])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w31,w1,w38,w0,w3,w4],[2,1,3,9,4,5,17,6,8,19,11,10,16,57,51,0]),([w40,w13,w0,w11,w3,w4],[2,7,4,5,17,12,8,1,29,13,3,15,42]),([w36,w2,w0,w11,w3,w4],[5,7,13,2,1,8,3,4,39,15,11,16,37]),([w9,w1,w2,w39,w3,w4],[3,4,6,2,1,5,15,11,27,8,24,9,10,16,36]),([w9,w1,w2,w0,w3,w35],[3,2,1,5,11,9,4,56,8,18,14,22,10,37,45,0]),([w13,w49,w2,w11,w3,w4],[2,1,12,7,3,9,53,5,14,10,30,4,0]),([w13,w2,w0,w11,w43,w4],[7,1,4,3,9,8,5,2,39,37,11,0]),([w31,w1,w2,w0,w52,w4],[1,3,9,4,5,6,8,14,24,2,11,10,39,54,0])]
noncomputable def s13_G5x1:=[([w31,w46,w2,w0,w3,w4],[6,2,3,9,4,5,14,1,8,19,27,23,11,10,16,45,0]),([w9,w1,w38,w0,w3,w4],[3,13,2,1,17,4,6,5,11,19,18,10,16,36,0]),([w1,w38,w0,w78,w3,w4],[6,2,12,1,4,9,19,5,3,10,7,38,0]),([w85,w1,w2,w39,w3,w4],[2,7,12,1,3,9,4,5,13,34,15,25,6,36,0]),([w1,w21,w2,w39,w3,w4],[3,6,5,11,2,7,1,4,13,18,16,38]),([w31,w1,w2,w39,w3,w4],[2,1,3,9,4,5,24,6,8,27,15,11,10,16,57,0]),([w31,w1,w2,w0,w3,w35],[2,9,4,3,6,5,8,1,17,11,10,16,56,45,0]),([w1,w46,w2,w0,w52,w4],[13,4,12,2,10,1,6,8,3]),([w31,w1,w2,w0,w79,w4],[1,3,9,4,5,8,6,2,23,24,11,10,16,46,62,0])]
noncomputable def s13_G5x2:=[([w1,w2,w0,w11,w79,w4],[13,2,6,1,8,4,5,20,3,10,7,16,37,42,36,46,0]),([w1,w2,w0,w11,w3,w35],[13,12,2,6,17,7,9,1,20,5,4,3,10]),([w13,w2,w39,w11,w3,w4],[3,2,7,1,15,12,8,50,5,36]),([w13,w46,w2,w0,w3,w4],[3,4,7,2,1,14,9,8,37,13,27,23,6,11,16]),([w31,w1,w49,w2,w3,w4],[2,1,12,3,4,9,24,6,10,14,17,15,25,8,0]),([w46,w2,w0,w11,w3,w4],[5,6,13,2,12,1,4,8,14,19,10,7,36]),([w1,w2,w0,w3,w35],[3,13,10,18,12,2,6,5,8,1,17,7,40,43,0]),([w13,w1,w2,w0,w3,w35],[4,2,1,12,7,3,9,56,5,6,8,0])]
noncomputable def s13_G5x3:=[([w1,w2,w0,w11,w52,w4],[13,2,6,1,8,4,5,39,20,3,10,7,37,0]),([w85,w1,w2,w0,w43,w4],[1,7,3,9,4,12,2,5,33,15,25,10,6,8,41]),([w31,w1,w2,w0,w43,w4],[1,3,9,5,7,8,4,23,15,6,2,11,44,55,0]),([w13,w2,w91,w0,w3,w4],[3,2,7,1,4,12,5,9,35,42,8,36,83]),([w13,w38,w0,w11,w3,w4],[5,17,6,2,12,1,4,8,10,7,42,38]),([w31,w40,w1,w0,w3,w4],[2,1,13,8,25,4,17,5,14,15,29,6,11,7,16,37,79,0])]
noncomputable def s13_G5x4:=[([w1,w2,w0,w11,w3,w116],[17,12,2,6,1,29,4,18,5,20,14,10]),([w1,w38,w0,w10,w3,w4],[3,6,5,11,2,1,13,7,8,4,16,38]),([w1,w2,w0,w39,w43,w4],[3,9,6,5,7,8,11,2,1,4]),([w1,w49,w2,w0,w43,w4],[3,9,12,2,6,31,8,1,25,15,4,39,37,0])]
noncomputable def s13_D5:=(BN (BN (BN (BL s13_G5x0) (BL s13_G5x1)) (BN (BL s13_G5x2) (BL s13_G5x3))) (BL s13_G5x4))
set_option maxHeartbeats 0 in theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x1 : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x2 : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x3 : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C5x4 : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LL s13_B s13_W s13_I4 s13_C5x0) (LL s13_B s13_W s13_I4 s13_C5x1)) (LN (LL s13_B s13_W s13_I4 s13_C5x2) (LL s13_B s13_W s13_I4 s13_C5x3))) (LL s13_B s13_W s13_I4 s13_C5x4))
noncomputable def s13_G6x0:=[([w13,w2,w0,w11,w3,w4],[2,1,7,12,5,8,4,3,39,9,81,36,18,38,0]),([w1,w2,w0,w43,w4],[37,3,4,1,39,55,7,5,6,8,9,2,36]),([w13,w1,w2,w0,w43,w4],[37,4,1,3,15,7,39,55,6,8,9,11,2,0]),([w40,w1,w2,w0,w11,w3,w4],[11,1,17,12,4,5,6,18,13,2,20,14,15,7,44,36,51,38,0]),([w9,w1,w46,w2,w0,w3,w4],[2,1,6,4,9,10,47,11,8,18,3,22,16,41,37,0]),([w36,w1,w2,w0,w3,w4],[50,6,8,4,2,7,37,72,3,9,1,43,0]),([w9,w1,w2,w0,w52,w4],[3,1,37,4,6,10,2,14,54,41,9,5,59,7,0]),([w89,w2,w0,w3,w4],[37,4,1,36,17,58,12,2,9,15,6,7]),([w1,w89,w2,w0,w3,w4],[53,6,9,4,12,2,1,58,36,38,7]),([w1,w2,w0,w3,w201],[37,3,10,49,12,36,17,8,18,6,2,42]),([w31,w9,w1,w2,w0,w3,w4],[2,1,3,6,5,11,4,41,14,8,18,9,22,10,16,37,60,0])]
noncomputable def s13_G6x1:=[([w135,w1,w2,w0,w3,w4],[41,49,8,3,6,5,7,40,14,1]),([w85,w13,w1,w2,w0,w3,w4],[7,2,1,12,4,3,9,44,15,14,6,8,47,37,36,0]),([w31,w13,w1,w2,w0,w3,w4],[1,2,4,12,7,3,9,41,15,5,6,8,44,37,43,0]),([w167,w2,w0,w3,w4],[37,3,1,36,13,7,63,39,17,40]),([w1,w38,w2,w0,w3,w4],[44,6,18,2,1,3,5,11,10,51,17,13,7,16,36,43,0]),([w1,w38,w2,w0,w11,w3,w4],[12,2,6,1,4,5,18,17,20,3,13,10,7,42,36,38,0]),([w1,w2,w0,w11,w78,w3,w4],[12,2,6,1,13,8,4,20,5,14,17,15,7,47,38,0]),([w1,w46,w2,w0,w3,w4],[13,4,2,12,6,8,1,10,14,18,47,60,3,23,7,28,46,40,36,38,0]),([w9,w1,w2,w0,w11,w3,w4],[2,1,12,6,5,13,36,7,39,18,9,10,38,43,0]),([w1,w2,w0,w195,w4],[37,3,4,1,39,77,9,7,21,36,40]),([w9,w1,w2,w0,w184,w4],[41,6,3,1,69,5,37,10,14,13,70,22,38,7,16,36])]
noncomputable def s13_G6x2:=[([w9,w13,w1,w2,w0,w3,w4],[6,2,7,4,3,37,41,1,8,11,36,0]),([w31,w1,w2,w0,w11,w3,w4],[2,1,12,13,6,8,4,17,20,5,3,10,7,48,39,51,0]),([w1,w2,w91,w0,w3,w4],[44,6,18,9,12,2,1,10,5,75,36,43,0]),([w31,w1,w2,w0,w3,w4],[41,6,8,18,2,43,5,1,3,11,10,14,17,15,9,7,16,44,48,40,0]),([w13,w1,w21,w2,w0,w3,w4],[2,1,7,3,4,37,44,6,9,8,36,43,0]),([w161,w1,w2,w0,w3,w4],[3,18,10,11,1,28,23,2,13,36,78,47,26,46,40]),([w1,w2,w0,w52,w4],[37,3,10,1,54,2,4,13,5,6,59,9,7,41,0])]
noncomputable def s13_G6x3:=[([w1,w2,w0,w183,w3,w4],[50,8,1,7,3,37,5,66,13,21]),([w1,w2,w0,w115,w4],[68,40,3,17,5,36,7,15,38,6,8,18,2,26,42]),([w33,w1,w2,w0,w3,w4],[41,8,6,2,7,5,14,11,38,73,1,16]),([w1,w2,w0,w39,w3,w4],[3,13,6,11,5,8,7,2,15,84,48,1,24,28,4,46,40,38,43,0]),([w13,w1,w2,w0,w39,w3,w4],[2,1,12,7,3,9,8,15,50,5,6,4,36,38,0]),([w1,w2,w0,w11,w10,w3,w4],[12,2,6,1,13,5,36,7,9,42,15,4,38,43,0]),([w13,w1,w49,w2,w0,w3,w4],[2,1,12,31,15,9,3,8,7,53,14,4,48,36,38,0])]
noncomputable def s13_D6:=(BN (BN (BL s13_G6x0) (BN (BL s13_G6x1) (BL s13_G6x2))) (BL s13_G6x3))
set_option maxHeartbeats 0 in theorem s13_C6x0 : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x1 : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x2 : K true s13_T s13_t 5 s13_D5 s13_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s13_C6x3 : K true s13_T s13_t 5 s13_D5 s13_G6x3 = true := rfl
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LN (LL s13_B s13_W s13_I5 s13_C6x0) (LN (LL s13_B s13_W s13_I5 s13_C6x1) (LL s13_B s13_W s13_I5 s13_C6x2))) (LL s13_B s13_W s13_I5 s13_C6x3))
noncomputable def s13_G7x0:=[([w1,w2,w0,w10,w3,w4],[37,3,1,15,2,71,11,13,5,18,6,7,36,9,48,32,4,52,0]),([w1,w2,w0,w11,w3,w4],[39,8,6,80,12,2,17,9,4,1,18,7,36,5,38,0]),([w20,w1,w2,w0,w3,w4],[37,39,6,4,14,8,65,15,7,5,26,1,36,38,0]),([w9,w1,w2,w0,w3,w4],[3,2,1,52,5,41,11,37,6,14,9,4,36,26,7,22,16,47,46,0]),([w127,w1,w2,w0,w3,w4],[37,39,61,3,13,7,1,5,40,2,21,36,0]),([w67,w1,w2,w0,w3,w4],[39,36,13,7,2,76,14,3,4,11,1,5,21,18,16,42,38,0]),([w1,w2,w0,w3,w7,w4],[37,39,8,3,1,64,5,13,17,7,21,36]),([w1,w2,w6,w0,w3,w4],[39,38,4,12,1,2,10,67,9,3,5,14,21,8,7,36,0]),([w13,w1,w2,w0,w3,w4],[39,4,6,82,15,2,7,8,11,1,9,3,38,16,36,42,0]),([w1,w21,w2,w0,w3,w4],[36,5,2,7,12,74,3,44,8,4,37,6,1,13,32,52,0]),([w1,w2,w0,w3,w197,w4],[49,39,3,1,7,4,5,8,40,21,26,11,36,0]),([w29,w1,w2,w0,w3,w4],[49,12,37,3,1,36,15,18,6,13,4,17,8,2,22,7,42,46,45,0])]
noncomputable def s13_D7:=(BL s13_G7x0)
set_option maxHeartbeats 0 in theorem s13_C7x0 : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LL s13_B s13_W s13_I6 s13_C7x0)
noncomputable def s13_G8x0:=[([w1,w2,w0,w3,w4],[3,13,4,2,6,45,5,8,39,11,18,1,7,28,42,0])]
noncomputable def s13_D8:=(BL s13_G8x0)
theorem s13_C8x0 : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_C8x0)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 48 (rfl)
def s14_T : Nat := 0xac80ac80ac80ac80ac80ac80ac80ac8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,3,[1,3,2]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s14_B s7_B s7_L rfl,mkSlice (w:=2) s14_B s7_B s7_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s14_t : Tabs := (2,11,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RL (9,8)) (RL (7,12))) (RL (9,1))) (RN (RN (RL (6,2)) (RL (6,14))) (RL (6,5)))) (RN (RN (RN (RL (3,2)) (RL (7,10))) (RL (9,13))) (RN (RL (3,1)) (RL (6,4))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w20,w1,w0,w3],[1,3,6,2,13]),([w16,w2,w0,w3],[7,5,4,2,1,9,10,3,12])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
noncomputable def s14_G4x0:=[([w1,w2,w0,w3],[1,8,3,6,5,11,2,4,12,13,0])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,7,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D0 : BTree StP := BL []
theorem s15_I0 : LevelNT true s15_T 0 s15_D0 := levelEmpty
noncomputable def s15_G1x0:=[([w50,w0],[1,3]),([w2,w59],[1,3,2])]
noncomputable def s15_D1:=(BL s15_G1x0)
theorem s15_C1x0 : K true s15_T s15_t 0 s15_D0 s15_G1x0 = true := rfl
theorem s15_I1 : LevelNT true s15_T 1 s15_D1 := (LL s15_B s15_W s15_I0 s15_C1x0)
noncomputable def s15_G2x0:=[([w16,w2,w0],[2,3,1,5,0]),([w2,w0,w11],[2,3,4]),([w2,w6,w0],[4,5,2]),([w8,w2,w0],[4,5,3,1,0])]
noncomputable def s15_D2:=(BL s15_G2x0)
set_option maxHeartbeats 0 in theorem s15_C2x0 : K true s15_T s15_t 1 s15_D1 s15_G2x0 = true := rfl
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := (LL s15_B s15_W s15_I1 s15_C2x0)
noncomputable def s15_G3x0:=[([w1,w2,w0],[1,2,6,4,7,0])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 63 (rfl)
def s16_T : Nat := 0x6760676067606760676067606760676
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[2,0,1]),(0x55555555555555555555555555555555,3,[1,2,3]),(0x33333333333333333333333333333333,3,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s15_B s15_L rfl,mkSlice (w:=0) s16_B s7_B s7_L rfl,mkSlice (w:=0) s16_B s7_B s7_L rfl,mkSlice (w:=8) s16_B s10_B s10_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2),(1,3,1)]))) (RL (0,[]))) (RN (RL (2,[])) (RL (0,[(2,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,2)]))) (RL (0,[(2,0,1),(1,3,2)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(1,0,2)])))))
def s16_t : Tabs := (10,17,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (6,12))) (RL (9,3))) (RN (RL (10,3)) (RL (5,13)))) (RN (RN (RL (9,13)) (RL (5,7))) (RN (RL (6,7)) (RL (4,0))))) (RN (RN (RN (RL (1,0)) (RL (10,14))) (RN (RL (5,3)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (9,11))) (RN (RL (4,12)) (RL (6,3)))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0:=[([w1,w176,w0,w3],[4,8,3,2,7,5,23,18,20,19]),([w89,w2,w0,w3],[4,1,3,12,6,19,26,18])]
noncomputable def s16_D3:=(BL s16_G3x0)
theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0:=[([w1,w2,w6,w0,w3],[15,8,3,13,14,18,2,6,9]),([w67,w1,w2,w0,w3],[1,4,3,12,24,7,18,5,6,19,20,0]),([w1,w2,w0,w10,w3],[4,8,2,10,11,16,5,1,17,20,25,19]),([w29,w1,w2,w0,w3],[2,8,7,10,1,11,5,9,20,27,18,19,0]),([w1,w2,w0,w11,w3],[14,13,1,3,18,2,6,9,21,19])]
noncomputable def s16_D4:=(BL s16_G4x0)
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_C4x0)
noncomputable def s16_G5x0:=[([w1,w2,w0,w3],[2,19,1,7,11,3,10,22,18,20,0])]
noncomputable def s16_D5:=(BL s16_G5x0)
theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_C5x0)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 5 (rfl)
def s17_T : Nat := 0xaa80aa80aa80aa80aa80aa80aa80aa8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s15_B s15_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0x2e002e002e002e002e002e002e002e
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,8,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0:=[([w1,w2,w0,w3],[1,2,4,5,3,6,7,8])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 5 (rfl)
def s19_T : Nat := 0x2a3c28002a3c28002a3c28002a3c28
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,2,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,2,4,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0x55555555555555555555555555555555,5,[3,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,4,1,2]),(0x55005500550055005500550055005500,4,[1,2,4]),(0xff000000ff000000ff000000ff,4,[0,1,2]),(0xcccccccccccccccccccccccccccccccc,4,[0,3,4,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,3,4])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s19_B s14_B s14_L rfl,mkSlice (w:=1) s19_B s16_B s16_L rfl,mkSlice (w:=0) s19_B s14_B s14_L rfl,mkSlice (w:=0) s19_B s12_B s12_L rfl,mkSlice (w:=0) s19_B s17_B s17_L rfl,mkSlice (w:=8) s19_B s10_B s10_L rfl,mkSlice (w:=0) s19_B s1_B s1_L rfl,mkSlice (w:=2) s19_B s18_B s18_L rfl,mkSlice (w:=2) s19_B s7_B s7_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (6,[])) (RL (8,[]))) (RN (RL (4,[])) (RL (0,[(2,1,3)])))) (RN (RN (RL (1,[])) (RL (2,[(2,0,2)]))) (RN (RL (2,[])) (RL (0,[(1,1,3)]))))) (RN (RN (RN (RL (5,[])) (RL (3,[]))) (RN (RL (0,[(2,0,2)])) (RL (1,[(1,1,2)])))) (RN (RN (RL (0,[])) (RL (1,[(1,0,1)]))) (RL (7,[])))))
def s19_t : Tabs := (15,23,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RL (17,16)) (RL (5,7))) (RL (21,23))) (RN (RN (RL (3,7)) (RL (17,24))) (RL (10,14)))) (RN (RN (RN (RL (3,2)) (RL (13,28))) (RL (10,26))) (RN (RN (RL (10,8)) (RL (12,28))) (RL (19,7))))) (RN (RN (RN (RN (RL (5,4)) (RL (5,1))) (RL (12,4))) (RN (RN (RL (17,25)) (RL (11,27))) (RL (11,26)))) (RN (RN (RN (RL (10,2)) (RL (12,14))) (RL (17,1))) (RN (RL (19,23)) (RL (10,6)))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D4 : BTree StP := BL []
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := levelEmpty
noncomputable def s19_G5x0:=[([w125,w1,w2,w0,w3,w4],[2,4,5,6,1,8,31,36,16]),([w81,w2,w0,w10,w3,w4],[12,14,3,4,2,5,1,17,21,29,7,16,15,28,25])]
noncomputable def s19_D5:=(BL s19_G5x0)
theorem s19_C5x0 : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_C5x0)
noncomputable def s19_G6x0:=[([w1,w2,w0,w10,w3,w4],[3,4,12,6,11,5,1,17,13,30,20,31,8,35,9,24,27,25,0]),([w1,w2,w0,w3,w4,w203],[32,2,10,24,13,18,6,1,27,22,11,15,33,26]),([w1,w2,w0,w3,w4,w204],[24,7,9,1,4,6,3,8,2,37,32,10,38]),([w81,w2,w0,w3,w4],[25,24,9,18,7,1,14,19,5,2,3,29,28,26,34,0])]
noncomputable def s19_D6:=(BL s19_G6x0)
set_option maxHeartbeats 0 in theorem s19_C6x0 : K true s19_T s19_t 5 s19_D5 s19_G6x0 = true := rfl
theorem s19_I6 : LevelNT true s19_T 6 s19_D6 := (LL s19_B s19_W s19_I5 s19_C6x0)
noncomputable def s19_G7x0:=[([w1,w2,w0,w3,w4],[2,7,9,4,5,11,26,10,23,24,3,6,27,8,25,1,30,28,0])]
noncomputable def s19_D7:=(BL s19_G7x0)
theorem s19_C7x0 : K true s19_T s19_t 6 s19_D6 s19_G7x0 = true := rfl
theorem s19_I7 : LevelNT true s19_T 7 s19_D7 := (LL s19_B s19_W s19_I6 s19_C7x0)
theorem s19_L : LowN true s19_R s19_T 8 := lowSearchT s19_B s19_I7 48 (rfl)
def s20_T : Nat := 0xaa8aafc0aa8aafc0aa8aafc0aa8aafc
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s20_B s4_B s4_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D6 : BTree StP := BL []
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := levelEmpty
noncomputable def s20_G7x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s20_D7:=(BL s20_G7x0)
theorem s20_C7x0 : K true s20_T s20_t 6 s20_D6 s20_G7x0 = true := rfl
theorem s20_I7 : LevelNT true s20_T 7 s20_D7 := (LL s20_B s20_W s20_I6 s20_C7x0)
theorem s20_L : LowN true s20_R s20_T 8 := lowSearchT s20_B s20_I7 48 (rfl)
def s21_T : Nat := 0xad80ad80ad80ad80ad80ad80ad80ad8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,3,2])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s5_B s5_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D4 : BTree StP := BL []
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := levelEmpty
noncomputable def s21_G5x0:=[([w1,w2,w0,w3],[1])]
noncomputable def s21_D5:=(BL s21_G5x0)
theorem s21_C5x0 : K true s21_T s21_t 4 s21_D4 s21_G5x0 = true := rfl
theorem s21_I5 : LevelNT true s21_T 5 s21_D5 := (LL s21_B s21_W s21_I4 s21_C5x0)
theorem s21_L : LowN true s21_R s21_T 6 := lowSearchT s21_B s21_I5 5 (rfl)
def s22_T : Nat := 0xaacd8800aacd8800aacd8800aacd88
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,1,17)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,4,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s6_B s6_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D5 : BTree StP := BL []
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := levelEmpty
noncomputable def s22_G6x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s22_D6:=(BL s22_G6x0)
theorem s22_C6x0 : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_C6x0)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 48 (rfl)
def s23_T : Nat := 0xaacf8a00aacf8a00aacf8a00aacf8a
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,5,21)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0x33333333333333333333333333333333,5,[0,4,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s8_B s8_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D4 : BTree StP := BL []
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := levelEmpty
noncomputable def s23_G5x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s23_D5:=(BL s23_G5x0)
theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
theorem s23_L : LowN true s23_R s23_T 6 := lowSearchT s23_B s23_I5 48 (rfl)
def s24_T : Nat := 0x6e7f6e006e7f6e006e7f6e006e7f6e
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,8,24)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,1,3,4])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s24_B s16_B s16_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D5 : BTree StP := BL []
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := levelEmpty
noncomputable def s24_G6x0:=[([w1,w2,w0,w3,w4],[1])]
noncomputable def s24_D6:=(BL s24_G6x0)
theorem s24_C6x0 : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := rfl
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_C6x0)
theorem s24_L : LowN true s24_R s24_T 7 := lowSearchT s24_B s24_I6 48 (rfl)
def stop_T : Nat := 0x7000f056660eee407000f056660eee4
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9),(4,2,18),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,9,[1,2,0,4,5]),(0xf0f0f0f000000000f0f0f0f,7,[3,1,0,4]),(0xffff0000ffff0000ffff0000ffff0000,8,[3,0,1,2,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,8,[3,5,1,0,4]),(0x3333000033330000333300003333,6,[0,3,5,2]),(0x33333333333333333333333333333333,7,[0,3,4,5,2]),(0xff000000ff000000ff000000ff000000,6,[0,1,5,2]),(0x55555555555555555555555555555555,6,[1,3,4,5,2]),(0xf000f00000000000f000f0,4,[0,1,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,7,[0,1,4,5,2]),(0x55550000555500005555000055550000,5,[1,3,5,2]),(0xf000f000f000f000f000f000f000f000,5,[0,1,4,5]),(0xf0f00000f0f00000f0f00000f0f0000,5,[3,5,0,1]),(0x3300000033000000330000003300,3,[0,5,2]),(0x33330000333300003333000033330000,5,[0,3,5,2]),(0x55000000550000005500000055,3,[1,5,2]),(0x5500000055000000550000005500,3,[1,5,2]),(0xf0000000f0000000f0000000f00000,4,[0,1,5]),(0x44440000444400004444000044440000,3,[3,2,5]),(0xf000f000f000f000f000f000f000f0,5,[0,1,4,5]),(0x55000000550000005500000055000000,3,[1,5,2]),(0x88888888888888888888888888888888,4,[3,2,5,4]),(0x2222000022220000222200002222,3,[3,2,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s13_B s13_L rfl,mkSlice (w:=0) stop_B s4_B s4_L rfl,mkSlice (w:=16) stop_B s19_B s19_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=0) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s22_B s22_L rfl,mkSlice (w:=24) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s23_B s23_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,mkSlice (w:=8) stop_B s24_B s24_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=12) stop_B s11_B s11_L rfl,mkSlice (w:=16) stop_B s17_B s17_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=16) stop_B s14_B s14_L rfl,mkSlice (w:=0) stop_B s7_B s7_L rfl,mkSlice (w:=8) stop_B s7_B s7_L rfl,mkSlice (w:=20) stop_B s10_B s10_L rfl,mkSlice (w:=18) stop_B s7_B s7_L rfl,mkSlice (w:=4) stop_B s11_B s11_L rfl,mkSlice (w:=24) stop_B s7_B s7_L rfl,mkSlice (w:=3) stop_B s18_B s18_L rfl,mkSlice (w:=1) stop_B s7_B s7_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (21,[])) (RL (0,[(2,0,4)]))) (RN (RL (2,[(1,1,2),(2,5,3),(1,4,6)])) (RL (1,[(3,1,2),(3,4,0)])))) (RN (RN (RL (5,[(1,1,4)])) (RL (0,[(1,0,2),(0,0,3)]))) (RL (2,[(1,1,2),(1,0,3)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(0,0,3)]))) (RN (RL (1,[(0,1,3),(3,1,2)])) (RL (9,[(3,0,1)])))) (RN (RN (RL (7,[(2,0,3)])) (RL (0,[(0,0,2),(1,5,4)]))) (RL (0,[(2,3,4)]))))) (RN (RN (RN (RN (RL (13,[])) (RL (0,[(1,0,4),(0,2,5)]))) (RN (RL (1,[(1,2,3)])) (RL (1,[(3,1,2),(3,4,3),(2,1,2)])))) (RN (RN (RL (2,[(1,2,4)])) (RL (2,[(1,0,3)]))) (RL (0,[(1,2,4),(2,0,5)])))) (RN (RN (RN (RL (15,[])) (RL (0,[(1,2,4),(1,5,0),(3,1,6)]))) (RL (2,[(3,1,3)]))) (RN (RN (RL (1,[(3,1,3),(1,4,2)])) (RL (0,[(0,2,3),(1,5,4)]))) (RL (1,[(0,0,1),(3,4,2)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (0,[(1,0,4),(2,2,5)]))) (RN (RL (0,[(1,0,2)])) (RL (1,[(3,1,2),(2,1,2),(2,1,3)])))) (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(1,2,4),(1,0,2)]))) (RL (0,[(1,2,4),(0,5,0)])))) (RN (RN (RN (RL (1,[(2,1,2)])) (RL (0,[(1,2,4),(1,5,0),(0,3,6)]))) (RL (1,[(2,1,3)]))) (RN (RN (RL (1,[(0,1,3),(3,4,2)])) (RL (0,[(3,2,3)]))) (RL (1,[(2,0,1)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (1,[(3,1,3),(2,4,2)]))) (RN (RL (0,[(1,0,2),(2,5,4)])) (RL (1,[(2,0,1),(1,1,2)])))) (RN (RN (RL (1,[(0,2,3)])) (RL (0,[(0,0,2),(1,0,2),(2,6,4)]))) (RL (0,[(1,2,4),(0,3,5)])))) (RN (RN (RN (RL (1,[(0,1,3)])) (RL (0,[(1,0,4),(1,0,2)]))) (RL (0,[(2,2,4),(1,5,0)]))) (RN (RN (RL (0,[(0,0,2),(1,2,4),(1,6,0)])) (RL (0,[(2,0,2),(2,2,4)]))) (RL (1,[(0,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (22,[])) (RL (1,[(0,1,3),(2,4,2)]))) (RN (RL (1,[(1,1,2),(0,3,4)])) (RL (0,[(1,2,4),(2,2,4)])))) (RN (RN (RL (1,[(1,1,2),(0,1,3)])) (RL (0,[(1,0,2),(1,4,5)]))) (RL (8,[(0,1,2)])))) (RN (RN (RN (RL (6,[(1,0,1)])) (RL (3,[(1,2,3),(2,2,3)]))) (RL (0,[(3,0,2),(1,0,4)]))) (RN (RN (RL (1,[(0,1,3),(1,4,2)])) (RL (1,[(2,1,3),(3,1,2)]))) (RL (1,[(2,1,2),(2,1,3)]))))) (RN (RN (RN (RN (RL (19,[])) (RL (0,[(3,0,3),(1,0,4)]))) (RN (RL (0,[(3,0,2),(3,5,3)])) (RL (0,[(3,0,2),(1,5,3),(1,0,4)])))) (RN (RN (RL (4,[(1,1,3),(0,4,0)])) (RL (0,[(0,0,2),(1,0,4)]))) (RL (0,[(1,2,4),(2,5,0)])))) (RN (RN (RN (RL (1,[(3,1,2),(2,3,4)])) (RL (0,[(1,0,2),(2,5,1),(1,4,6)]))) (RL (1,[(2,1,2),(1,1,2)]))) (RN (RN (RL (4,[(2,0,3)])) (RL (2,[(3,1,2),(1,0,3)]))) (RL (1,[(2,0,2)])))))) (RN (RN (RN (RN (RN (RL (7,[])) (RL (1,[(1,1,2),(2,1,3),(2,4,5)]))) (RN (RL (6,[(3,0,1)])) (RL (1,[(3,1,2),(0,1,2)])))) (RN (RN (RL (4,[(2,0,3),(1,4,2)])) (RL (0,[(1,1,2),(1,0,2)]))) (RL (0,[(1,2,4),(3,0,3)])))) (RN (RN (RN (RL (0,[])) (RL (0,[(1,2,4),(1,5,0),(3,1,6),(3,4,6)]))) (RL (0,[(1,0,4),(1,2,5)]))) (RN (RN (RL (1,[(3,1,2),(1,4,3)])) (RL (2,[(3,1,4)]))) (RL (1,[(2,0,1),(1,4,2)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,0,3),(3,5,2)]))) (RN (RL (1,[(2,2,3)])) (RL (1,[(2,0,1),(3,4,2),(1,1,2)])))) (RN (RN (RL (3,[(1,2,3)])) (RL (0,[(0,0,2),(1,0,2),(1,1,2)]))) (RL (0,[(2,2,4),(3,5,0)])))) (RN (RN (RN (RL (1,[(3,1,2),(2,1,2)])) (RL (0,[(1,0,2),(3,0,3),(3,6,2)]))) (RL (1,[(2,0,2),(3,4,3)]))) (RN (RN (RL (3,[(3,2,3)])) (RL (0,[(2,0,2)]))) (RL (1,[(0,0,2),(2,0,2),(3,5,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (18,[])) (RL (0,[(2,0,4),(1,5,2)]))) (RN (RL (0,[(3,0,2),(2,0,2)])) (RL (1,[(3,1,2),(0,4,0)])))) (RN (RN (RL (1,[(1,1,2),(3,1,2)])) (RL (0,[(1,0,1),(1,0,2)]))) (RL (0,[(1,2,4),(1,5,0),(3,1,6),(0,3,6)])))) (RN (RN (RN (RL (4,[(1,1,3)])) (RL (0,[(0,0,3),(1,0,4)]))) (RN (RL (3,[(0,2,3)])) (RL (0,[(1,0,2),(1,4,5),(3,1,6)])))) (RN (RN (RL (0,[(1,0,2),(3,0,2),(3,6,3)])) (RL (0,[(0,0,2)]))) (RL (0,[(2,2,4)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(3,0,3)]))) (RN (RL (0,[(0,0,2),(1,0,2)])) (RL (0,[(3,0,2),(1,3,5)])))) (RN (RN (RL (1,[(1,1,2),(3,1,3)])) (RL (1,[(0,1,2),(2,1,2)]))) (RL (0,[(0,0,3),(3,5,2)])))) (RN (RN (RN (RL (1,[(0,1,2),(1,1,2)])) (RL (0,[(1,0,2),(2,5,1)]))) (RL (0,[(1,0,2),(3,0,2)]))) (RN (RN (RL (1,[(1,1,2),(3,0,4)])) (RL (1,[(2,0,1),(2,1,2)]))) (RL (1,[(0,0,1),(1,4,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,1,2),(2,1,3)]))) (RN (RL (5,[(2,0,3)])) (RL (1,[(3,1,2),(2,1,2),(2,1,3),(1,4,6)])))) (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(1,0,2),(3,1,2)]))) (RL (0,[(0,0,3),(1,5,4)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(1,1,2),(0,4,3),(3,0,4)]))) (RL (1,[(0,1,3),(2,1,2)]))) (RN (RN (RL (1,[(1,1,2),(3,1,3),(3,5,2)])) (RL (0,[(0,2,3)]))) (RL (1,[(2,0,1),(3,4,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,3),(1,5,4)]))) (RN (RL (2,[(3,1,4),(1,5,2)])) (RL (1,[(2,0,1),(3,4,3),(1,1,2)])))) (RN (RN (RL (2,[(1,1,4)])) (RL (0,[(1,0,2),(2,5,4),(3,0,2)]))) (RL (0,[(1,2,4),(2,3,5)])))) (RN (RN (RN (RL (1,[(0,1,2)])) (RL (0,[(1,0,2),(3,0,3)]))) (RL (1,[(1,1,2),(0,0,4)]))) (RN (RN (RL (0,[(0,0,2),(1,5,1)])) (RL (0,[(1,2,4),(2,0,2)]))) (RL (1,[(0,0,2),(2,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,4),(3,2,5)]))) (RN (RL (0,[(0,0,2),(1,0,2),(3,5,6)])) (RL (1,[(3,1,2),(2,1,3),(1,4,5)])))) (RN (RN (RL (16,[])) (RL (0,[(1,0,2),(2,2,4)]))) (RL (0,[(1,2,4),(1,5,0)])))) (RN (RN (RN (RL (1,[(3,1,2)])) (RL (1,[(1,1,2),(3,3,4)]))) (RL (0,[(3,0,2),(3,5,3),(1,0,4)]))) (RN (RN (RL (1,[(1,1,2),(3,1,2),(3,5,3)])) (RL (0,[(1,2,4)]))) (RL (0,[(3,1,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(3,1,3),(2,1,2)]))) (RN (RL (12,[])) (RL (1,[(1,1,2),(3,4,0)])))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(1,0,4)]))) (RL (1,[(0,1,3),(3,4,2),(2,1,2)])))) (RN (RN (RN (RL (4,[(2,0,2)])) (RL (0,[(1,0,2),(1,1,5)]))) (RL (1,[(0,1,2),(2,1,3)]))) (RN (RN (RL (0,[(1,0,4),(0,3,5)])) (RL (1,[(2,1,2),(3,4,0)]))) (RL (1,[(2,0,2),(1,4,1)])))))) (RN (RN (RN (RN (RN (RL (17,[])) (RL (1,[(0,1,2),(0,1,3)]))) (RN (RL (0,[(1,0,4),(3,3,5)])) (RL (0,[(3,0,2),(1,5,4)])))) (RN (RN (RL (1,[(0,1,2),(1,1,2),(3,4,5)])) (RL (1,[(0,1,2),(3,4,0)]))) (RL (0,[(1,2,4),(0,0,3)])))) (RN (RN (RN (RL (14,[])) (RL (3,[(1,2,3),(1,5,1),(0,4,6)]))) (RL (1,[(2,0,1),(3,4,3)]))) (RN (RN (RL (1,[(3,1,3),(3,4,2)])) (RL (0,[(1,2,4),(0,2,3)]))) (RL (1,[(0,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,3),(1,5,2)]))) (RN (RL (3,[])) (RL (1,[(0,0,1),(1,1,2)])))) (RN (RN (RL (2,[(1,1,2),(2,5,4)])) (RL (3,[(0,2,3),(1,2,3),(3,5,6)]))) (RL (0,[(0,0,3),(1,5,2)])))) (RN (RN (RN (RL (0,[(3,0,2)])) (RL (10,[(2,0,2)]))) (RL (3,[(1,2,3),(1,5,1),(3,0,6)]))) (RN (RN (RL (2,[(1,1,2),(2,5,3)])) (RL (0,[(2,0,2),(1,5,4)]))) (RL (1,[(0,0,2),(1,4,1)])))))))))
def stop_t : Tabs := (210,84,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (7,3)) (RL (25,27))) (RL (41,45))) (RN (RN (RL (32,33)) (RL (34,38))) (RL (34,33)))) (RN (RN (RN (RL (32,36)) (RL (30,31))) (RL (43,27))) (RN (RL (41,33)) (RL (21,53))))) (RN (RN (RN (RN (RL (5,37)) (RL (25,24))) (RL (13,45))) (RN (RL (6,36)) (RL (32,1)))) (RN (RN (RN (RL (40,44)) (RL (32,49))) (RL (56,24))) (RN (RL (9,8)) (RL (56,52)))))) (RN (RN (RN (RN (RN (RL (21,23)) (RL (43,59))) (RL (32,8))) (RN (RN (RL (7,39)) (RL (34,48))) (RL (9,17)))) (RN (RN (RN (RL (2,3)) (RL (6,3))) (RL (26,27))) (RN (RL (5,1)) (RL (11,8))))) (RN (RN (RN (RN (RL (9,1)) (RL (58,54))) (RL (2,8))) (RN (RL (11,3)) (RL (42,46)))) (RN (RN (RN (RL (5,4)) (RL (5,17))) (RL (14,46))) (RN (RL (40,8)) (RL (6,20))))))) (RN (RN (RN (RN (RN (RN (RL (43,39)) (RL (57,53))) (RL (11,35))) (RN (RN (RL (2,1)) (RL (34,50))) (RL (10,8)))) (RN (RN (RN (RL (2,0)) (RL (6,0))) (RL (34,35))) (RN (RL (21,20)) (RL (41,8))))) (RN (RN (RN (RN (RL (32,48)) (RL (2,4))) (RL (32,16))) (RN (RL (22,23)) (RL (41,37)))) (RN (RN (RN (RL (56,48)) (RL (56,60))) (RL (22,20))) (RN (RL (7,4)) (RL (34,0)))))) (RN (RN (RN (RN (RN (RL (32,0)) (RL (10,3))) (RL (14,44))) (RN (RN (RL (6,4)) (RL (25,45))) (RL (21,17)))) (RN (RN (RN (RL (2,18)) (RL (22,4))) (RL (58,59))) (RN (RL (22,18)) (RL (22,54))))) (RN (RN (RN (RN (RL (7,23)) (RL (5,20))) (RL (56,59))) (RN (RL (11,27)) (RL (29,53)))) (RN (RN (RN (RL (57,59)) (RL (6,38))) (RL (25,17))) (RN (RL (26,18)) (RL (13,12)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0:=[([w19,w64,w28,w1,w2,w4],[11,3,5,12,8,7,13,2,6,25,21,1,18,86,180,97]),([w153,w6,w0,w7,w4,w5],[5,4,18,3,17,30,89,2,23,1,90]),([w1,w58,w51,w6,w0,w5],[3,2,5,4,9,12,18,93,10,38,88,89]),([w1,w22,w6,w0,w3,w30],[3,33,7,6,5,9,14,18,15,21,10,1,89]),([w99,w26,w0,w3,w5],[86,1,7,5,13,18,282,36,87,90]),([w47,w1,w0,w3,w4,w30],[16,8,18,7,12,3,30,9,5,31,40,2,51]),([w37,w6,w0,w3,w4,w30],[7,9,6,8,5,33,14,15,18,3,26,10,1,89]),([w28,w1,w2,w3,w60,w30],[15,3,7,12,11,16,8,14,9,2,1,5,37,92]),([w64,w28,w1,w2,w60,w5],[15,3,12,5,11,8,16,7,6,1,25,2,31,17,86])]
noncomputable def stop_D5:=(BL stop_G5x0)
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LL stop_B stop_W stop_I4 stop_C5x0)
noncomputable def stop_G6x0:=[([w1,w22,w0,w3,w53,w15],[87,86,111,12,1,5,13,21,89,11,23,85,93]),([w33,w47,w1,w0,w3,w4,w5],[14,12,5,7,8,9,4,124,87,11,15,13,38,0]),([w19,w47,w1,w0,w3,w4,w5],[9,25,8,3,18,40,1,6,7,85,87,12,2,51]),([w64,w28,w1,w2,w6,w4,w5],[5,8,6,14,2,13,7,3,11,1,16,31,18,15,42,20,86,97,0])]
noncomputable def stop_G6x1:=[([w47,w1,w0,w7,w4,w5],[124,30,8,12,4,56,3,48,10,18,2,40,61,54,1,85,87,91,152]),([w47,w1,w6,w0,w7,w4,w5],[8,5,4,6,3,18,2,14,13,87,11,10,16,12,30,1]),([w28,w1,w2,w3,w44,w5],[183,86,7,5,11,9,15,1,12,34,85,93,92]),([w45,w1,w2,w181,w0,w7,w5],[5,2,10,8,13,31,12,7,93,89,18,19,38,1,4,86,127]),([w152,w2,w0,w3,w4,w5],[86,124,30,58,8,1,16,13,24,53,85,100,88]),([w64,w28,w1,w2,w4,w5,w18],[12,11,5,3,8,7,13,2,17,6,1,25,15,21,20,86,180,178,92,0]),([w45,w1,w2,w51,w0,w4,w5],[2,8,5,13,31,10,3,12,11,93,14,19,38,89,127,85]),([w1,w2,w0,w3,w199,w32],[86,7,5,9,15,16,20,151,73,32,13,41,28,93,95,90]),([w45,w1,w70,w2,w0,w7,w5],[5,2,8,11,3,13,31,12,7,93,38,19,1,4,89,155,127,85])]
noncomputable def stop_G6x2:=[([w42,w1,w2,w51,w0,w4,w5],[10,2,8,5,89,3,12,4,14,85,22,19,127,95]),([w34,w1,w58,w6,w0,w7,w5],[4,5,8,18,10,2,12,13,93,38,1,89,88]),([w1,w22,w0,w3,w5,w18],[87,136,3,9,40,20,18,16,36,13,5,15,89,1,4]),([w26,w1,w22,w0,w3,w5],[86,1,7,5,285,12,13,85,36,18,87]),([w55,w1,w2,w0,w44,w5],[93,86,7,1,5,11,12,31,9,85,25,99,183]),([w34,w1,w2,w111,w0,w4,w5],[2,4,8,11,7,10,19,12,89,93,85,95]),([w48,w1,w70,w2,w0,w5],[109,3,211,5,6,2,25,11,19,99,17,4,85,93,86,95]),([w37,w0,w3,w4,w5,w18],[86,138,1,26,5,18,7,13,3,36,15,87,4,89,88]),([w42,w1,w105,w2,w0,w4,w5],[2,5,8,10,89,12,4,93,85,18,19,86,95]),([w23,w1,w6,w0,w3,w4,w30],[33,7,5,14,18,20,3,149,9,16,6,15,10,1,89,0])]
noncomputable def stop_G6x3:=[([w28,w1,w2,w3,w4,w30,w18],[12,7,11,16,3,8,9,33,14,5,1,18,15,6,20,37,110,92,86,94,0]),([w34,w1,w2,w51,w0,w4,w5],[11,2,8,4,13,6,19,14,93,85,89,127]),([w19,w28,w1,w2,w3,w4],[87,86,4,25,1,7,11,3,235,12,96,2,18,6,85,0]),([w28,w1,w2,w6,w3,w4,w30],[12,7,9,5,11,16,33,14,3,8,6,1,18,15,20,37,86,97,110]),([w55,w1,w2,w0,w60,w5],[86,234,5,7,13,1,11,3,31,87,18,85,99]),([w1,w25,w6,w0,w3,w4,w30],[7,9,5,18,22,14,6,3,16,33,20,15,46,8,63,10,84,1,89]),([w33,w1,w22,w6,w0,w3,w5],[14,5,12,7,18,9,6,4,85,10,15,3,13,136,0]),([w19,w1,w22,w6,w0,w3,w5],[9,25,12,1,18,6,7,14,85,4,10,17,3,2,91]),([w141,w1,w0,w3,w4,w5],[87,124,30,8,1,13,12,36,59,24,5,85,41]),([w128,w1,w2,w6,w0,w4,w30],[9,8,6,14,37,23,33,31,3,16,11,5,18,15,20]),([w54,w8,w26,w0,w3,w5],[86,281,1,6,59,13,15,16,23,21,36,85,17,0])]
noncomputable def stop_G6x4:=[([w33,w37,w6,w0,w3,w4,w5],[14,5,6,7,18,3,4,13,86,10,15,9,85,88,138,0]),([w19,w37,w6,w0,w3,w4,w5],[9,25,6,1,18,7,14,4,85,86,10,17,2,88]),([w1,w58,w6,w0,w7,w5],[290,3,6,5,22,4,18,10,2,103,13,102,1,86,85,0]),([w34,w1,w51,w6,w0,w4,w5],[3,8,14,6,2,5,4,13,18,93,85,0]),([w1,w22,w6,w0,w7,w5],[89,136,3,5,14,2,12,4,10,13,18,15,22,1,102,85]),([w1,w2,w0,w3,w4,w32,w208],[15,16,7,9,10,28,32,53,8,41,26,2,86]),([w19,w1,w22,w0,w3,w5],[136,16,25,12,9,17,1,10,40,14,7,4,28,45,13,89,85]),([w19,w37,w0,w3,w4,w5],[138,25,6,48,9,24,17,1,10,16,31,26,13,85,8,4,89,86]),([w65,w26,w0,w3,w4,w5],[87,192,86,1,13,3,15,36,5,18,88,108]),([w99,w1,w0,w3,w5,w15],[86,280,27,7,16,13,18,36,21,85,88,46,97,89,87,0])]
noncomputable def stop_G6x5:=[([w156,w1,w0,w3,w4,w5],[87,124,30,8,1,13,12,36,59,24,5,85,41]),([w102,w6,w0,w7,w4,w5],[93,291,14,23,19,2,4,3,18,13,89,17,1,0]),([w14,w1,w6,w0,w3,w4,w30],[12,33,7,5,8,31,9,14,16,3,6,11,15,0]),([w8,w1,w6,w0,w3,w4,w30],[7,8,33,5,9,14,6,3,89,18,30,21,10,1,110,0]),([w8,w1,w2,w0,w3,w4,w30],[9,23,8,5,6,33,14,20,7,11,89,15,3,74,1,123,149,85]),([w37,w6,w0,w7,w4,w5],[89,138,14,5,2,102,3,4,13,18,10,1,85]),([w28,w1,w2,w3,w60,w5],[86,7,5,1,11,87,9,25,15,182,85,2,92,236,0]),([w1,w2,w0,w3,w200,w5],[109,219,7,19,4,86,11,3,2,35,85,100,107,101]),([w45,w1,w2,w58,w0,w7,w5],[5,2,8,13,7,31,12,18,19,120,93,38,1,4,89,86,127])]
noncomputable def stop_D6:=(BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BL stop_G6x2)) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LL stop_B stop_W stop_I5 stop_C6x2)) (LN (LL stop_B stop_W stop_I5 stop_C6x3) (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5))))
noncomputable def stop_G7x0:=[([w122,w1,w2,w0,w3,w4,w5],[109,135,14,3,6,8,7,1,17,16,9,85,22,2,87]),([w65,w1,w0,w3,w4,w5,w15],[86,7,27,137,16,40,13,88,36,21,89,22,97,162,109,0]),([w8,w1,w0,w3,w4,w5,w95],[86,115,8,7,1,16,12,13,40,36,3,21,88,30,10,89]),([w19,w14,w1,w0,w3,w4,w5],[110,112,14,1,7,6,8,9,16,257,85,17,11,2,258]),([w19,w8,w1,w0,w3,w4,w5],[118,25,6,9,24,133,20,40,28,48,16,3,11,13,31,89,1,18,4,45,85,112,0]),([w123,w1,w2,w0,w3,w4,w32],[97,123,90,10,7,26,3,9,53,39,21,2,1,92,106,94,93]),([w42,w48,w1,w2,w0,w4,w5],[89,210,8,5,3,6,2,14,19,25,11,17,13,4,101,86,85,0]),([w1,w2,w22,w0,w3,w5,w53],[87,111,17,8,1,23,90,5,10,89,11,2,9,56,91,134,0]),([w65,w1,w2,w0,w7,w4,w5],[89,137,102,22,5,2,86,4,99,3,10,21,87,109]),([w144,w42,w1,w2,w0,w7,w4,w5],[8,47,55,4,10,2,12,155,11,120,14,5,1,103,93,0]),([w139,w1,w2,w0,w7,w4,w5],[89,205,8,5,22,102,4,86,3,87,2,21,109,95,99,120])]
noncomputable def stop_G7x1:=[([w33,w1,w25,w6,w0,w3,w4,w5],[14,5,18,6,7,3,22,4,13,86,10,15,46,63,20,9,88,85,119,0]),([w19,w1,w25,w6,w0,w3,w4,w5],[9,25,18,6,1,3,4,86,7,22,14,112,10,83,2,85,87,244]),([w28,w1,w2,w3,w4,w5,w15],[86,97,7,6,11,26,9,19,16,1,2,34,106,85,92,87,0]),([w23,w1,w0,w3,w4,w5,w18],[87,126,3,12,13,20,18,1,16,36,86,5,99,6,15,4,85,0]),([w1,w2,w22,w0,w3,w5,w17],[87,111,28,32,17,10,90,5,85,49,2,89,9,34,88,91,134,0]),([w1,w2,w0,w3,w4,w32,w214],[86,97,53,7,6,16,26,9,19,40,8,2,1,32,106,94,90,98,0]),([w1,w71,w2,w0,w7,w4,w5],[155,141,102,2,4,5,10,13,3,86,85,21,109]),([w26,w1,w2,w0,w3,w44,w5],[86,170,87,6,1,13,15,37,5,11,85,16,30,88])]
noncomputable def stop_G7x2:=[([w14,w1,w6,w0,w7,w4,w5],[89,110,8,6,14,2,5,4,16,13,85,11,1,117,0]),([w8,w1,w6,w0,w7,w4,w5],[89,118,8,14,5,6,2,3,4,13,87,18,30,1,117,0]),([w8,w1,w2,w6,w0,w7,w4,w5],[8,5,6,4,54,14,13,87,2,19,102,1,85,181]),([w45,w1,w2,w0,w7,w4,w5],[288,103,4,8,2,10,13,6,19,11,31,3,93,89,14,1,86,87,102,0]),([w45,w1,w2,w6,w0,w7,w4,w5],[8,5,6,2,13,31,7,3,11,103,14,18,19,1,4,93,89,102,85,0]),([w8,w13,w1,w0,w7,w4,w5],[89,115,8,5,12,3,2,102,4,91,87,11,20,10,21,1,0]),([w1,w25,w50,w0,w3,w4,w5],[86,92,18,7,4,10,1,119,16,5,2,35,91,98,85,99]),([w1,w25,w73,w0,w3,w4,w5],[86,119,17,1,43,4,7,10,6,89,3,2,19,35,92,85,99,112]),([w1,w2,w0,w3,w44,w5,w18],[86,119,17,1,6,13,7,37,5,87,11,15,10,4,144,85,93,90,0]),([w1,w2,w178,w0,w7,w4,w5],[89,208,22,17,6,8,4,19,2,13,103,87,85,1,95]),([w1,w170,w2,w0,w7,w4,w5],[93,203,3,8,10,12,4,19,15,103,2,86,85,1,38,89,95])]
noncomputable def stop_G7x3:=[([w37,w6,w0,w3,w4,w5],[90,7,1,5,10,243,9,4,3,14,138,88,26,16,2,85,0]),([w1,w2,w174,w0,w3,w4,w5],[86,92,135,15,4,44,7,13,10,9,35,88,101]),([w57,w2,w0,w3,w4,w5,w18],[86,110,12,9,16,15,24,47,18,53,85,13,29,10,4,90,0]),([w8,w26,w0,w3,w4,w5,w15],[86,115,12,27,7,16,13,24,36,15,21,30,17,85,59,91,87,0]),([w40,w1,w2,w0,w3,w116,w5],[87,92,11,1,4,10,15,7,86,33,25,6,88,94,97]),([w1,w70,w2,w0,w7,w5],[102,179,99,3,10,4,5,15,11,2,12,38,21,1,89,95,0])]
noncomputable def stop_G7x4:=[([w33,w1,w2,w6,w0,w3,w4,w30],[14,8,6,5,22,3,16,7,31,11,12,9,33,18,15,20,96,13,95]),([w1,w2,w111,w0,w7,w4,w5],[89,277,17,22,6,8,4,10,19,2,20,27,103,93,87,107,91,0]),([w119,w1,w2,w0,w3,w4,w94],[97,16,12,7,43,9,8,14,154,52,3,87,11,20,2,108,90]),([w48,w1,w2,w112,w0,w7,w4,w5],[12,5,2,4,3,8,13,11,14,6,89,93,68,16,86,85,109]),([w120,w1,w2,w0,w3,w4,w5],[109,141,108,17,3,7,1,9,86,2,35,88]),([w55,w1,w2,w0,w4,w5,w15],[86,142,8,25,29,1,6,11,9,171,16,93,2,24,85,94,99,0]),([w34,w1,w2,w58,w0,w7,w5],[93,172,8,11,2,4,12,19,99,120,15,38,1,102,86,85,0])]
noncomputable def stop_G7x5:=[([w42,w1,w2,w6,w0,w7,w4,w5],[8,5,6,2,13,4,3,89,103,17,11,16,1,102,87,91,85,0]),([w33,w14,w1,w6,w0,w3,w4,w5],[14,12,5,7,8,9,85,4,6,110,11,15,13,0]),([w19,w14,w1,w6,w0,w3,w4,w5],[9,25,8,6,1,4,14,85,7,91,10,11,17,2,0]),([w33,w8,w1,w6,w0,w3,w4,w5],[14,5,12,7,9,4,6,118,8,3,85,18,30,13,0]),([w19,w8,w1,w6,w0,w3,w4,w5],[9,25,12,1,3,11,6,14,7,4,87,8,10,18,40,2,91,110,0]),([w33,w8,w1,w2,w0,w3,w4,w5],[14,5,12,13,7,85,6,143,11,4,3,9,8,87,104,148,0]),([w19,w8,w1,w2,w0,w3,w4,w5],[9,25,12,1,11,6,85,7,112,14,87,3,2,8,132]),([w40,w1,w2,w109,w0,w3,w5],[87,111,15,86,1,33,12,31,5,11,92,10,85])]
noncomputable def stop_G7x6:=[([w1,w2,w22,w0,w11,w3,w5],[87,111,20,14,22,4,90,15,1,85,10,2,89,5,88,134]),([w1,w2,w109,w0,w11,w3,w5],[87,92,111,14,15,4,22,12,38,2,1,85,88,86]),([w1,w172,w2,w0,w3,w4,w5],[86,135,3,8,4,17,1,43,7,10,9,89,2,24,35,95,90,101,88]),([w41,w71,w2,w0,w3,w4,w5],[86,7,1,3,141,17,4,26,10,8,89,15,69,2,9,24,35,88,90,85]),([w42,w1,w70,w2,w0,w7,w5],[89,179,3,5,8,6,2,10,11,19,4,99,93,1,87,85,0]),([w1,w2,w0,w3,w63,w5,w53],[87,139,16,1,6,42,20,5,23,9,24,89,2,56,91,92])]
noncomputable def stop_G7x7:=[([w24,w2,w6,w0,w3,w4,w5],[86,110,6,24,5,1,3,17,11,29,89,15,7,2,4,35,85,95]),([w57,w2,w6,w0,w3,w4,w5],[85,110,90,9,4,7,15,18,29,11,17,89,2,1,8,24,35,98,91]),([w19,w1,w2,w0,w3,w4,w15],[86,7,27,19,6,96,17,24,25,4,13,47,45,16,11,58,85,154]),([w1,w2,w0,w3,w4,w5,w211],[87,140,16,10,1,108,5,91,2,89,9,95,34,85,101,88]),([w54,w14,w1,w0,w3,w5,w15],[85,176,12,27,7,13,17,36,29,88,23,24,21,11,3,46,89]),([w19,w1,w25,w0,w3,w4,w5],[119,112,25,22,9,16,6,1,7,3,43,10,132,13,86,17,8,31,4,89,87,133]),([w80,w8,w1,w0,w3,w63,w5],[87,139,1,8,31,23,11,13,20,5,88,133,3,24,89,85]),([w54,w8,w1,w0,w3,w5,w15],[86,263,27,7,8,13,16,11,36,24,21,46,12,88,85,156,89,0]),([w23,w26,w1,w0,w3,w4,w5],[87,224,15,36,86,3,26,16,1,13,5,108,6,18,88])]
noncomputable def stop_G7x8:=[([w1,w2,w180,w0,w7,w4,w5],[103,206,4,10,13,12,19,2,8,14,3,93,85,22,6,1,89]),([w1,w22,w6,w0,w3,w5],[88,14,1,5,134,9,4,3,136,7,22,16,91,20,49,2,98,85,0]),([w1,w2,w50,w0,w3,w4,w32],[86,97,42,6,7,8,9,15,16,94,2,1,95,98]),([w1,w2,w113,w0,w7,w4,w5],[103,135,4,10,13,8,19,2,6,14,3,93,85,22,109,89])]
noncomputable def stop_G7x9:=[([w1,w25,w6,w0,w7,w4,w5],[119,103,102,14,2,5,4,13,18,89,3,22,16,86,8,1,85]),([w23,w1,w2,w0,w3,w4,w32],[86,92,53,7,9,26,10,123,28,32,6,49,2,108,106,94,97,0]),([w61,w26,w2,w0,w3,w4,w5],[86,115,8,7,58,9,15,19,11,16,30,13,3,29,72,1,24,90,85,87,0]),([w1,w107,w6,w0,w7,w4,w5],[292,103,49,2,6,8,4,13,5,117,14,89,22,87,16,9,85]),([w1,w2,w22,w0,w59,w3,w5],[87,111,15,20,4,90,27,23,89,11,21,54,5,35,91,92,134]),([w13,w42,w1,w2,w0,w7,w4,w5],[8,47,55,4,6,3,2,89,93,5,12,17,1,103,85,91,271,87,0]),([w37,w2,w0,w3,w4,w5,w17],[87,32,140,10,1,26,90,5,85,49,3,15,2,89,9,34,91,88,0]),([w45,w42,w1,w2,w0,w7,w4,w5],[31,8,2,19,13,10,3,12,103,4,120,11,1,93,86,0]),([w98,w34,w1,w2,w0,w7,w4,w5],[5,8,54,4,11,2,12,10,89,93,103,14,19,1,120,0])]
noncomputable def stop_G7x10:=[([w1,w2,w51,w6,w0,w7,w4,w5],[5,6,8,4,3,11,22,13,2,14,18,89,16,9,103,93,85,0]),([w55,w1,w2,w6,w0,w4,w5],[86,142,6,1,7,5,3,31,11,12,87,2,18,29,145,89,85,94]),([w57,w1,w2,w0,w3,w44,w5],[109,220,85,16,7,9,86,1,91,11,2,35]),([w61,w1,w2,w0,w3,w44,w5],[86,165,27,7,17,4,109,15,11,2,19,35,90,85,119,87,0]),([w55,w1,w2,w0,w4,w5,w17],[87,142,8,50,3,9,44,17,5,24,12,89,1,2,25,6,145,94,85]),([w28,w1,w2,w6,w3,w4,w5],[86,7,5,9,12,96,294,6,11,85,2,18,3,15,20,34,87,94,0]),([w121,w1,w2,w0,w3,w4,w32],[97,123,32,41,22,9,7,16,105,8,6,2,96,133,87]),([w26,w1,w25,w0,w3,w4,w5],[87,86,1,13,7,36,3,15,5,26,170,18,162,88,85,0]),([w13,w48,w1,w2,w0,w7,w4,w5],[8,47,6,55,5,14,2,3,89,4,93,12,17,9,103,86,85]),([w142,w1,w2,w0,w3,w4,w5],[87,137,17,86,12,1,13,10,6,22,37,5,3,98])]
noncomputable def stop_G7x11:=[([w14,w1,w0,w3,w4,w5,w18],[87,110,8,145,12,9,14,1,20,11,17,15,2,50,41,46,4,85,0]),([w8,w1,w0,w3,w4,w5,w18],[87,118,8,9,36,20,3,11,40,13,24,5,18,30,1,89,41,4,85,0]),([w1,w2,w0,w3,w60,w5,w18],[86,151,6,1,3,37,11,7,13,233,18,12,15,10,4,85,100,0]),([w34,w1,w6,w0,w7,w4,w5],[103,289,4,8,5,2,13,6,18,10,3,93,89,1,117,86,85,0]),([w98,w1,w2,w0,w7,w4,w5],[89,278,8,5,14,6,2,11,17,13,19,3,85,1,4,103,93,107,87,102]),([w8,w34,w1,w2,w0,w7,w4,w5],[5,8,54,4,11,2,89,93,12,10,103,19,1,102,85,0]),([w34,w13,w1,w0,w7,w4,w5],[93,270,8,17,12,2,47,3,10,4,103,89,15,5,1,38,102,95,86,85]),([w149,w1,w2,w0,w3,w4,w5],[86,97,7,10,1,4,3,11,92,88,2,85,164,94]),([w45,w34,w1,w2,w0,w7,w4,w5],[31,8,2,19,13,11,23,103,10,93,4,1,89,87,86,0]),([w102,w1,w2,w0,w7,w4,w5],[89,202,8,19,12,15,4,2,93,10,11,101,3,85,91,109,0]),([w1,w2,w0,w3,w4,w5,w215],[86,135,3,6,1,10,37,7,13,17,5,15,87,95,4,101,85,88,100]),([w150,w1,w2,w0,w3,w4,w5],[87,225,15,45,3,13,1,108,10,29,5,85,95,101,90,88])]
noncomputable def stop_G7x12:=[([w28,w1,w2,w3,w4,w5,w18],[86,7,5,1,12,3,96,237,11,2,9,18,15,6,20,34,85,87,94,92,0]),([w19,w1,w2,w0,w3,w4,w17],[87,28,8,96,14,6,4,5,17,7,13,85,44,31,62,24,12,89]),([w96,w56,w1,w0,w3,w4,w5],[87,115,8,17,9,20,3,37,50,12,59,13,24,5,85,11,1,41,86,88,0]),([w37,w1,w2,w0,w7,w4,w5],[89,140,102,26,5,2,12,8,10,4,99,21,91,85,109,0])]
noncomputable def stop_G7x13:=[([w8,w1,w0,w3,w63,w5,w15],[86,139,27,7,287,11,9,10,16,88,85,30,2,21,23,34,90]),([w8,w1,w104,w0,w3,w4,w5],[87,118,14,8,9,4,3,11,43,10,13,88,1,24,31,38,89,85]),([w1,w2,w0,w3,w4,w95,w17],[87,86,105,12,80,1,17,3,7,13,40,6,32,85,98,97,89,93,90]),([w1,w25,w2,w0,w3,w4,w32],[86,92,53,7,9,22,123,28,32,8,10,2]),([w37,w1,w0,w3,w4,w5,w15],[86,7,27,140,12,16,26,13,36,88,21,89,85,3,109,0]),([w1,w2,w112,w0,w7,w4,w5],[103,212,17,2,6,8,4,19,13,14,11,89,85,3,1,93]),([w23,w1,w6,w0,w7,w4,w5],[103,126,102,14,2,5,4,48,13,3,16,6,1,89,0])]
noncomputable def stop_G7x14:=[([w26,w2,w0,w3,w4,w5,w18],[86,175,6,1,7,13,15,37,3,11,5,29,85,18,30,26,58,87]),([w56,w1,w0,w3,w4,w5,w18],[87,118,6,86,1,13,20,37,5,50,85,18,30,46,62]),([w8,w1,w0,w3,w44,w5,w15],[86,165,27,7,16,11,13,36,12,10,21,88,85,30,50,144,90]),([w8,w138,w1,w0,w3,w4,w5],[87,118,8,4,9,40,65,10,11,3,13,24,31,1,89,38,88]),([w148,w1,w2,w0,w3,w4,w5],[87,97,45,10,11,92,1,108,85,2,7,90,94,88]),([w145,w48,w1,w2,w0,w7,w4,w5],[8,47,6,55,5,14,2,3,11,93,12,4,86,109,103,89,87])]
noncomputable def stop_G7x15:=[([w1,w25,w0,w3,w4,w5,w18],[87,119,22,86,20,18,1,13,36,5,50,15,46,4,100,85]),([w33,w23,w1,w6,w0,w3,w4,w5],[14,5,7,16,18,13,20,3,148,4,85,10,6,15,9,88,126,0]),([w19,w23,w1,w6,w0,w3,w4,w5],[9,25,3,18,1,16,14,4,132,7,112,85,10,6,2,0]),([w48,w1,w2,w6,w0,w7,w4,w5],[12,5,2,4,3,8,13,14,6,89,22,68,11,16,9,293,86,85]),([w1,w2,w51,w0,w7,w4,w5],[103,178,17,2,10,4,12,19,13,8,14,11,3,6,9,93,89,85,0]),([w1,w2,w0,w3,w4,w53,w15],[86,87,104,12,17,6,1,5,13,23,11,7,90,85,97,93,89]),([w8,w1,w0,w3,w4,w53,w15],[87,86,104,12,21,5,1,13,36,89,17,16,11,85,0]),([w8,w57,w0,w3,w4,w5,w15],[86,283,12,27,16,7,13,11,36,15,24,21,10,85,30,4,89]),([w1,w72,w2,w0,w3,w4,w32],[86,97,41,53,7,22,13,4,8,6,9,94]),([w1,w2,w0,w3,w4,w5,w206],[87,137,16,20,17,9,90,5,22,1,2,89,95,34,88,101]),([w55,w1,w2,w0,w4,w5,w18],[86,142,6,13,7,1,5,11,3,37,85,18,29,50,31,87,145,94,99,0]),([w140,w1,w2,w0,w3,w4,w5],[87,92,15,86,22,1,33,10,7,25,88])]
noncomputable def stop_G7x16:=[([w61,w19,w1,w2,w0,w3,w4,w5],[27,7,12,11,9,25,6,86,112,2,110,85,132,87]),([w19,w23,w1,w0,w3,w4,w5],[112,126,48,9,16,1,25,8,82,3,17,43,10,13,86,6,24,31,4,99,85,133,0]),([w1,w105,w2,w0,w7,w4,w5],[93,272,3,8,10,12,17,4,19,15,2,28,38,103,89,86,107,98,0])]
noncomputable def stop_G7x17:=[([w1,w22,w0,w3,w5,w15],[111,88,168,13,29,16,27,17,7,86,34,10,39,98,176,85,97,0]),([w8,w1,w22,w0,w3,w5,w15],[86,111,27,7,168,11,21,88,16,85,30,2,9,34,90,98,0]),([w8,w36,w2,w0,w3,w4,w5],[87,115,86,1,33,85,31,5,15,3,29,11,59,40,90,92]),([w8,w26,w1,w0,w3,w4,w5],[87,86,1,13,12,7,36,5,115,85,15,3,11,0]),([w8,w26,w2,w0,w3,w4,w5],[87,115,6,86,1,13,37,5,85,17,3,72,15,98]),([w14,w6,w0,w11,w3,w4,w5],[87,110,8,14,4,15,1,12,33,259,30,11,26,38,85,91]),([w1,w2,w0,w3,w60,w5,w17],[87,151,10,28,24,32,17,13,3,14,44,37,5,41,85,182,93,88,100,86]),([w1,w2,w0,w3,w4,w94,w213],[87,97,16,12,14,20,9,17,7,8,2,1,85,106,94,88,108,91]),([w54,w1,w2,w0,w3,w5,w18],[86,218,17,1,6,13,24,16,3,47,19,23,11,15,46,92,45,99,85,0]),([w54,w26,w1,w2,w0,w3,w5],[86,199,6,1,24,13,23,16,19,15,3,47,85,11,88,0])]
noncomputable def stop_G7x18:=[([w126,w1,w2,w0,w3,w5,w18],[87,232,6,3,13,11,1,86,37,5,12,18,26,46,92,45,99,85,88]),([w19,w1,w2,w0,w3,w4,w18],[86,5,25,9,12,96,7,11,3,4,45,87,37,13,1,18,58,6,62,85,0]),([w1,w2,w0,w3,w4,w17,w117],[87,86,113,16,10,17,1,60,41,7,13,6,32,91,93,97,89,88]),([w151,w1,w2,w0,w3,w4,w5],[86,215,87,15,1,13,3,10,26,37,5,17,88])]
noncomputable def stop_G7x19:=[([w26,w14,w1,w0,w3,w4,w5],[87,254,8,9,12,21,85,20,29,15,13,24,36,18,30,1,41,89]),([w155,w1,w2,w0,w7,w4,w5],[89,252,15,8,4,11,10,102,2,5,12,21,1,253]),([w40,w1,w6,w0,w3,w4,w5],[87,118,14,6,4,8,1,33,3,22,15,43,10,74,50,24,31,88,85]),([w56,w1,w6,w0,w3,w4,w5],[87,118,6,14,9,85,13,1,86,17,10,50,62,37,5,98]),([w36,w2,w6,w0,w3,w4,w5],[86,31,7,33,11,12,29,1,6,5,87,17,25,231,59,98,95]),([w26,w2,w6,w0,w3,w4,w5],[86,175,6,13,1,12,87,29,15,37,5,11,30,58,98,85]),([w34,w1,w2,w6,w0,w7,w4,w5],[8,4,6,5,2,13,11,93,19,103,102,1,89,85,0]),([w1,w2,w22,w0,w7,w5],[102,111,12,15,5,4,11,10,89,2,99,39,21,38,1,91,85,95,134,0]),([w8,w1,w2,w22,w0,w7,w5],[89,111,102,54,5,11,8,12,10,4,91,87,2,21,1,99,0]),([w40,w13,w1,w0,w3,w4,w5],[87,115,86,1,33,15,3,10,26,31,5,20,11,85,88,92]),([w56,w13,w1,w0,w3,w4,w5],[87,115,86,12,1,13,37,5,85,3,11,88,0]),([w28,w1,w2,w3,w4,w5,w17],[87,97,6,14,17,1,3,20,7,9,12,85,2,106,94,86])]
noncomputable def stop_G7x20:=[([w47,w1,w0,w3,w4,w5],[88,152,13,27,16,5,91,8,3,7,6,124,25,85,12,30,49,51,260,87,0]),([w47,w1,w6,w0,w3,w4,w5],[87,14,9,4,6,8,3,152,1,124,5,88,2,7,91,85,0]),([w1,w108,w0,w3,w4,w5,w18],[87,110,8,9,14,3,44,20,18,13,1,50,85,15,12,24,36,5,41,4,108,0])]
noncomputable def stop_G7x21:=[([w1,w2,w0,w3,w4,w30],[97,11,12,7,26,9,20,3,96,14,123,8,23,6,149,2,95,101,0]),([w1,w2,w6,w0,w3,w4,w30],[96,8,14,6,23,9,3,22,239,33,123,149,18,85,20,81,31,0]),([w28,w1,w2,w3,w4,w5],[97,17,6,7,1,86,20,3,5,9,14,26,11,12,23,21,85,101]),([w23,w1,w50,w0,w3,w4,w5],[92,85,126,4,16,90,1,7,26,18,6,10,2,35,99]),([w23,w1,w73,w0,w3,w4,w5],[85,126,90,45,3,19,12,1,65,24,6,92,2,99,88,89]),([w1,w2,w58,w0,w7,w5],[102,172,99,2,11,4,8,12,5,15,21,38,1,120,86,85,0]),([w1,w2,w6,w0,w3,w4,w32],[86,33,7,4,6,8,96,28,3,32,22,16,14,89,15,73,9,41,91,95,105]),([w1,w2,w0,w3,w4,w205],[92,11,10,7,97,91,9,6,15,94,106,85,21,2]),([w8,w1,w2,w0,w7,w63,w5],[89,139,23,54,8,5,11,19,102,2,10,4,3,87,30,1,181,91]),([w13,w1,w2,w0,w3,w4,w32],[86,7,5,9,8,105,6,3,15,32,12,89,22,64,2,28,41,91,95]),([w71,w2,w0,w3,w4,w5,w17],[87,141,3,32,44,13,8,10,1,26,17,37,5,24,41,85,90,93,88])]
noncomputable def stop_D7:=(BN (BN (BN (BL stop_G7x0) (BN (BL stop_G7x1) (BN (BL stop_G7x2) (BL stop_G7x3)))) (BN (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BL stop_G7x6)) (BN (BL stop_G7x7) (BN (BL stop_G7x8) (BL stop_G7x9))))) (BN (BN (BL stop_G7x10) (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14)))) (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BN (BN (BL stop_G7x17) (BN (BL stop_G7x18) (BL stop_G7x19))) (BN (BL stop_G7x20) (BL stop_G7x21))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LN (LL stop_B stop_W stop_I6 stop_C7x1) (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)) (LL stop_B stop_W stop_I6 stop_C7x6)) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LN (LL stop_B stop_W stop_I6 stop_C7x8) (LL stop_B stop_W stop_I6 stop_C7x9))))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x10) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LL stop_B stop_W stop_I6 stop_C7x12)) (LN (LL stop_B stop_W stop_I6 stop_C7x13) (LL stop_B stop_W stop_I6 stop_C7x14)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LN (LL stop_B stop_W stop_I6 stop_C7x18) (LL stop_B stop_W stop_I6 stop_C7x19))) (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21))))))
noncomputable def stop_G8x0:=[([w1,w2,w0,w189,w3,w4,w5],[92,88,11,7,10,4,97,52,5,94,3,21,66,91,164,101,107]),([w23,w1,w2,w0,w3,w4,w5,w17],[87,121,17,28,14,10,12,57,187,85,52,6,88,49,9,76,2,90,108,99,0]),([w1,w2,w0,w3,w4,w5,w95],[105,88,276,1,8,6,9,23,17,25,3,30,29,86,21,2,51,96,0]),([w1,w2,w0,w192,w3,w4,w5],[92,113,17,88,4,10,94,3,5,21,71,28,107,101,95,91,0]),([w33,w1,w2,w0,w3,w4,w5],[97,16,11,7,12,5,14,20,26,13,143,4,6,131,8,148,1,23,19,9,106,0]),([w19,w1,w2,w0,w3,w4,w5],[96,25,6,17,161,8,1,16,9,112,14,132,23,11,5,4,2,91,0]),([w69,w1,w2,w0,w11,w3,w4,w5],[87,92,10,14,129,3,4,90,57,15,39,21,2,1,85,173,94,88]),([w1,w2,w0,w3,w4,w5,w209],[90,128,88,1,10,17,16,7,60,29,8,6,2,9,25,89,107,101])]
noncomputable def stop_G8x1:=[([w16,w1,w2,w6,w0,w3,w4,w5],[86,96,6,24,13,7,5,250,3,22,14,4,16,91,105,85,0]),([w41,w1,w2,w6,w0,w3,w4,w5],[86,96,8,6,7,1,4,3,248,42,9,14,91,2,105,85]),([w16,w13,w1,w2,w0,w3,w4,w5],[86,7,105,6,24,5,13,3,15,16,12,9,64,4,35,89,131,91,85,93,150,95,0]),([w41,w13,w1,w2,w0,w3,w4,w5],[86,105,8,7,1,6,4,3,273,90,12,17,2,9,35,96,85]),([w1,w2,w0,w186,w3,w4,w5],[97,108,4,11,10,78,52,3,94,5,88,21,91,107,101,100,0]),([w1,w2,w0,w187,w3,w4,w5],[92,88,11,90,7,10,4,97,53,21,61,28,94,100])]
noncomputable def stop_G8x2:=[([w14,w1,w0,w3,w4,w5,w15],[114,88,14,255,1,8,17,9,12,7,46,16,15,85,11,3,21,2,27,41,104,105,0]),([w1,w2,w6,w0,w3,w4,w5,w15],[86,96,6,27,7,241,12,11,9,14,88,2,85,104,122,0]),([w8,w1,w0,w3,w4,w5,w15],[104,167,8,86,27,16,40,7,9,10,88,12,23,30,2,51,34,41,21,90,85,0]),([w8,w1,w2,w0,w3,w4,w5,w15],[86,104,7,27,12,19,11,167,98,16,2,9,34,88,90,85,125,96,0]),([w23,w1,w2,w0,w11,w3,w4,w5],[87,92,45,14,10,15,121,8,26,6,22,2,1,85,88,108,90]),([w16,w1,w72,w2,w0,w3,w4,w5],[86,97,7,6,16,5,8,15,13,105,9,4,131,91,87,108,88,94,0]),([w41,w1,w173,w2,w0,w3,w4,w5],[86,105,8,7,1,6,4,3,195,17,12,91,2,9,35,96,87]),([w1,w2,w0,w3,w4,w5,w117],[113,88,186,26,28,16,17,25,67,1,10,86,7,9,29,6,2,91,0]),([w1,w2,w0,w3,w4,w5,w15,w18],[86,96,6,27,17,7,171,12,9,11,15,16,2,34,104,85,88,125,87,0])]
noncomputable def stop_G8x3:=[([w14,w1,w2,w0,w7,w4,w5],[102,114,8,23,19,26,4,12,10,2,17,89,11,3,18,1,38,91,116,117,101,146,0]),([w1,w2,w6,w0,w7,w4,w5],[96,8,6,14,23,103,4,13,42,2,19,102,3,18,10,1,116,158,0]),([w8,w1,w2,w0,w7,w4,w5],[104,8,7,6,89,5,22,54,10,4,11,102,2,90,19,99,3,30,39,1,85,131,116,0]),([w13,w1,w2,w0,w7,w4,w5],[102,105,32,47,8,55,12,3,15,17,4,11,10,30,2,5,1,38,85,93,131,117,95,150,0]),([w69,w1,w2,w0,w3,w4,w5,w17],[87,129,3,10,28,268,57,48,17,16,130,52,2,9,34,91,85,267,99,88]),([w8,w1,w2,w0,w3,w63,w5],[90,27,7,5,20,286,8,6,139,22,1,9,23,25,4,88,85,3,30,42,21,2,122,92,0]),([w1,w2,w0,w3,w44,w5],[113,88,144,1,16,9,14,8,10,7,12,5,4,2,98]),([w1,w2,w0,w114,w3,w4,w5],[114,88,146,8,5,4,26,23,3,10,12,7,91,29,1,21,2,51,35,38]),([w26,w1,w2,w0,w3,w4,w5,w15],[86,105,6,7,27,216,15,16,85,9,11,2,34,98,91,87,0])]
noncomputable def stop_G8x4:=[([w1,w2,w22,w0,w3,w5],[88,159,1,29,8,6,9,7,5,4,111,15,17,20,25,18,91,39,21,2,101,0]),([w8,w1,w2,w22,w0,w3,w5],[90,88,27,7,5,20,159,22,4,111,9,25,42,1,39,21,2,100,0]),([w1,w25,w0,w3,w4,w5,w15],[113,88,230,28,29,17,16,27,125,7,86,19,40,8,3,2,9,34,90,169,99,0]),([w164,w1,w2,w0,w3,w4,w5],[90,163,88,1,16,5,10,26,43,2,4,35,101,107,89,100]),([w1,w2,w0,w39,w3,w4,w5],[92,105,88,4,20,94,3,5,21,55,28,107,101,95,100]),([w33,w1,w2,w6,w0,w3,w4,w5],[96,14,8,7,6,5,3,22,238,4,143,12,86,16,18,20,13,148,85,95,0]),([w19,w1,w2,w6,w0,w3,w4,w5],[96,25,6,8,9,42,16,1,14,161,112,86,7,43,18,2,132,85,0]),([w16,w1,w2,w0,w3,w4,w32],[97,90,16,7,41,5,6,13,106,33,22,15,9,94,86,0])]
noncomputable def stop_G8x5:=[([w97,w1,w2,w0,w3,w4,w5],[97,92,7,91,1,5,11,10,15,9,6,94,29,16,27,21,2,85,131,100,88,106,0]),([w61,w1,w2,w0,w3,w4,w5],[90,104,7,27,19,8,11,10,4,17,43,1,89,15,3,5,39,85,2,24,35,154,96,95,101,100,88]),([w24,w1,w2,w0,w3,w4,w5],[90,114,5,3,8,1,7,6,94,9,95,29,39,85,21,2,35,98,101,107,89,0]),([w37,w1,w2,w0,w3,w4,w5],[90,88,1,5,7,227,26,20,4,140,9,25,100,39,21,2,95,0]),([w57,w1,w2,w0,w3,w4,w5],[90,114,1,6,24,7,4,15,9,10,89,85,11,98,18,29,53,39,21,2,35,101,107,109,0]),([w68,w1,w2,w0,w7,w4,w5],[102,128,99,10,61,45,46,11,5,2,90,12,3,21,1,4,85]),([w1,w2,w0,w3,w198,w4,w5,w17],[87,129,3,10,14,28,44,13,193,16,57,17,52,32,130,85,88,90]),([w1,w2,w0,w3,w4,w5,w210],[114,88,261,1,8,16,7,17,9,12,10,27,23,91,29,19,2,51,34,41]),([w1,w2,w6,w0,w10,w3,w4,w5],[86,96,6,14,12,4,11,246,5,88,85,20,2,95,0]),([w8,w1,w2,w0,w10,w3,w4,w5],[86,104,12,7,5,1,11,31,88,55,92,3,98,85,90,94,116,89,0]),([w54,w1,w2,w0,w3,w5,w15],[169,15,156,11,1,23,86,7,27,16,88,12,24,17,9,29,2,34,98,125,90,85,0])]
noncomputable def stop_G8x6:=[([w23,w1,w6,w0,w3,w4,w5],[88,14,1,5,242,9,4,126,3,122,7,16,22,49,20,85,90,2,98,0]),([w36,w1,w2,w0,w10,w3,w4,w5],[86,97,7,6,4,29,3,20,5,1,70,16,2,92,91,94,88,87]),([w1,w25,w2,w0,w7,w4,w5],[102,113,22,99,32,60,71,10,4,17,2,5,8,1,87,0]),([w1,w2,w50,w0,w3,w4,w5],[96,14,6,23,8,15,86,5,9,16,92,1,94,42,13,143,19,91,0]),([w16,w1,w25,w2,w0,w3,w4,w5],[86,92,7,15,4,113,22,13,88,5,8,10,9,35,99,87,0]),([w1,w2,w73,w0,w3,w4,w5],[96,177,6,8,86,17,25,9,1,43,4,65,19,91,7,88,2,51,100,0]),([w41,w1,w25,w2,w0,w3,w4,w5],[86,7,1,113,44,112,4,10,6,90,17,8,9,2,35,99,89,92,87,0]),([w42,w1,w2,w0,w7,w4,w5],[207,99,10,4,2,8,17,13,50,6,19,11,31,3,89,1,117,91,87,85,0]),([w1,w107,w2,w0,w7,w4,w5],[204,99,117,2,11,19,8,4,22,12,10,13,14,23,9,87,0])]
noncomputable def stop_G8x7:=[([w1,w2,w0,w78,w3,w4,w5],[95,96,6,14,16,20,4,7,15,85,26,42,86,29,10,9,2,1,105,147,88,100]),([w1,w2,w6,w0,w78,w3,w4,w5],[86,96,6,14,12,4,240,5,11,3,87,18,15,20,9,2,85,95,0]),([w1,w108,w2,w0,w3,w4,w5,w17],[87,114,6,28,24,42,32,13,185,12,85,17,14,3,10,4,104,98,0]),([w24,w1,w2,w0,w10,w3,w4,w5],[86,97,6,7,5,29,3,20,4,1,85,70,10,9,2,105,94])]
noncomputable def stop_G8x8:=[([w80,w8,w1,w0,w3,w4,w5],[104,88,23,1,8,31,5,11,7,40,13,16,133,20,27,24,87,3,21,38,97,98,89,0]),([w16,w23,w1,w2,w0,w3,w4,w5],[86,92,7,15,121,45,26,22,5,13,88,108,6,10,9,85,94,0]),([w41,w23,w1,w2,w0,w3,w4,w5],[86,121,17,52,7,8,45,10,44,4,48,90,88,89,6,2,9,24,108,85,92,99,97,0]),([w1,w38,w2,w0,w11,w3,w4,w5],[87,97,12,14,4,15,22,1,85,10,75,29,92,9,2,7,147]),([w16,w1,w2,w50,w0,w3,w4,w5],[86,97,24,7,5,6,16,15,13,96,9,4,94,91,98,85,0]),([w69,w1,w2,w0,w7,w4,w5],[102,129,99,10,3,66,48,56,4,8,15,17,21,1,89,91]),([w41,w1,w2,w73,w0,w3,w4,w5],[86,96,8,6,25,1,17,177,9,4,91,3,7,2,98,85]),([w1,w46,w2,w0,w3,w4,w5],[96,88,14,23,1,8,13,6,20,4,5,94,95,21]),([w1,w104,w2,w0,w3,w4,w5],[96,88,14,214,1,6,8,9,23,19,4,11,2,91,0]),([w16,w1,w2,w11,w3,w4,w5],[95,90,16,106,7,24,6,9,33,5,1,22,15,10,86,13,94]),([w48,w1,w2,w0,w7,w4,w5],[209,99,10,3,4,8,19,6,2,13,17,11,89,7,14,9,117,86,0]),([w1,w166,w2,w0,w3,w4,w5],[157,88,14,3,9,6,1,10,5,120,43,26,4,85,107,101,39,21,2,8,24])]
noncomputable def stop_G8x9:=[([w1,w2,w0,w3,w4,w5,w18],[96,184,6,13,24,86,16,17,43,1,7,37,15,10,8,88,100,4,105,104,101,0]),([w1,w2,w6,w0,w3,w4,w5,w18],[86,96,6,9,14,247,12,1,11,87,18,3,17,2,4,85,88,122,0]),([w68,w1,w2,w0,w3,w4,w5,w17],[87,128,3,32,28,10,90,5,89,44,17,77,2,9,34,85,91,88,92]),([w23,w1,w0,w3,w4,w5,w15],[121,88,26,48,52,223,17,13,16,12,86,125,29,34,90,98,85,99,0]),([w34,w1,w2,w0,w7,w4,w5],[201,99,11,15,4,8,2,5,13,10,12,117,19,1,93,86,85,0]),([w1,w25,w2,w0,w11,w3,w4,w5],[87,92,14,15,10,113,4,22,60,39,2,1,79,88,100,85,90,94,0])]
noncomputable def stop_G8x10:=[([w68,w1,w2,w0,w11,w3,w4,w5],[87,92,10,14,128,4,90,3,15,1,2,85,91,88]),([w1,w2,w113,w0,w3,w4,w5],[88,196,43,1,13,5,16,4,8,6,14,135,10,7,22,44,85,109,3,95,0]),([w1,w25,w6,w0,w3,w4,w5],[88,14,22,5,9,245,1,4,119,7,16,122,3,49,20,90,87,8,2,0]),([w118,w1,w2,w0,w3,w4,w5,w17],[87,28,32,10,128,3,6,194,46,9,12,90,17,2,34,85,157,88,130]),([w1,w2,w0,w3,w44,w5,w15],[113,88,144,1,11,29,14,9,16,8,7,12,17,27,86,2,19,156,98,0]),([w23,w1,w2,w0,w7,w4,w5],[102,121,99,61,56,10,4,26,11,2,108,6,21,1,90,85,0]),([w1,w25,w2,w0,w3,w4,w5,w17],[87,28,32,113,17,44,6,10,19,188,88,9,63,2,34,90,85,100,0]),([w1,w2,w0,w3,w4,w5,w17,w18],[87,96,6,28,32,17,184,12,13,44,3,14,10,105,85,130,86,0]),([w96,w1,w2,w0,w3,w4,w5,w17],[87,28,32,12,105,6,189,17,3,9,10,40,2,34,4,96,85,98,0])]
noncomputable def stop_G8x11:=[([w1,w2,w0,w59,w3,w4,w5],[92,11,4,10,97,6,94,19,27,15,147,3,8,87,54,107,101,91]),([w8,w1,w2,w0,w59,w3,w4,w5],[87,104,90,20,4,11,27,23,22,89,15,3,30,21,54,5,35,91,88,92,116,0]),([w87,w1,w2,w0,w3,w4,w5],[90,104,88,27,3,5,7,8,13,94,39,21,35,91,95,98]),([w65,w1,w2,w0,w3,w4,w5],[90,88,1,5,7,190,22,20,4,137,9,25,3,44,39,21,2,100,95,0]),([w57,w1,w2,w0,w3,w4,w5,w15],[86,114,6,27,16,7,85,221,9,11,15,2,34,4,90,105,0]),([w61,w1,w2,w0,w3,w4,w5,w15],[86,27,7,104,6,17,217,16,9,15,12,2,34,4,96,90,85,125,88,0]),([w165,w1,w2,w0,w3,w4,w5],[90,104,88,27,5,43,10,7,3,11,1,39,89,21,2,4,35,100,95,101]),([w1,w2,w0,w3,w4,w5,w53],[104,8,284,6,16,87,17,1,9,43,23,90,10,7,2,51,56,88,96,0]),([w8,w1,w2,w0,w3,w4,w5,w53],[87,104,8,1,90,23,5,11,20,89,17,16,30,2,9,56,91,116,88,0]),([w1,w2,w0,w3,w4,w5,w207],[108,121,11,1,16,7,226,9,14,10,17,88,57,45,2,91,0])]
noncomputable def stop_G8x12:=[([w1,w71,w2,w0,w3,w4,w5],[108,9,4,228,16,69,10,1,7,5,88,141,26,25,3,90,2,85,100,95,101,0]),([w14,w1,w2,w0,w11,w3,w4,w5],[87,114,6,24,20,14,1,33,15,4,85,22,3,10,89,8,91,147,146,0]),([w14,w1,w2,w0,w3,w4,w5,w17],[87,114,6,28,24,32,85,17,5,10,12,89,42,3,49,2,9,34,91,104,98,146,0]),([w1,w2,w6,w0,w11,w3,w4,w5],[87,96,6,14,8,4,3,251,22,5,15,2,85,91,98,95,0]),([w1,w2,w6,w0,w3,w4,w5,w17],[87,96,6,28,14,8,249,9,42,3,32,12,49,17,2,91,98,85,0]),([w8,w1,w2,w0,w11,w3,w4,w5],[87,104,14,20,4,90,22,1,33,85,15,3,30,10,89,91,166,92,116,88,0]),([w8,w1,w2,w0,w3,w4,w5,w17],[87,104,32,28,42,10,90,5,85,17,3,40,2,89,9,34,88,91,130,114,116,0]),([w13,w1,w2,w0,w11,w3,w4,w5],[87,105,6,24,47,3,14,4,15,12,33,1,95,22,30,64,8,85,91,94,98,150,93,0]),([w13,w1,w2,w0,w3,w4,w5,w17],[87,105,6,28,32,12,274,17,3,9,42,40,2,34,85,91,96,98,0]),([w1,w168,w2,w0,w3,w4,w5],[160,88,157,44,200,1,10,9,14,4,3,7,5,39,21,2,173,101])]
noncomputable def stop_G8x13:=[([w40,w1,w2,w0,w3,w4,w5],[104,14,6,15,87,1,8,4,92,33,10,7,94,19,11,88,86,5,39,100,0]),([w1,w2,w0,w3,w4,w5,w212],[129,88,269,16,28,10,48,17,9,67,1,7,12,91,29,57,2,56]),([w41,w1,w2,w0,w3,w4,w17],[90,1,7,3,106,8,279,6,10,32,4,87,28,42,17,2,12,86,85]),([w56,w1,w2,w0,w3,w4,w5],[104,6,24,17,87,1,43,46,86,50,13,5,7,19,37,3,107,101,88,8,100,96,0]),([w36,w1,w2,w0,w3,w4,w5],[105,8,20,23,86,5,33,12,17,92,28,47,6,94,7,3,88,29,51,107,101,0]),([w26,w1,w2,w0,w3,w4,w5],[105,6,24,23,86,1,5,3,15,13,16,87,29,26,37,88,11,107,101,30,58,8,100,96,0])]
noncomputable def stop_G8x14:=[([w40,w1,w2,w0,w11,w3,w4,w5],[87,97,12,14,4,22,15,1,10,92,75,11,2,7,85,98,86,0]),([w56,w1,w2,w0,w3,w4,w5,w17],[87,104,6,28,32,24,17,13,191,12,42,3,14,10,85,98,86,0]),([w1,w2,w0,w3,w4,w94],[88,106,26,14,5,3,7,8,11,27,13,94,12,20,97,23,91,0]),([w14,w1,w6,w0,w3,w4,w5],[88,1,14,158,9,8,5,6,4,110,7,16,91,3,20,11,49,2,85,0]),([w8,w1,w6,w0,w3,w4,w5],[91,7,5,1,8,174,6,10,9,14,118,4,3,89,88,16,22,20,42,2,85,0]),([w8,w1,w2,w6,w0,w3,w4,w5],[87,14,9,6,4,8,85,174,1,5,7,91,88,2,104,122,0]),([w8,w13,w1,w0,w3,w4,w5],[90,88,5,7,20,1,150,3,40,16,4,10,30,9,25,115,11,39,21,2,0]),([w1,w2,w0,w3,w4,w32],[106,3,8,7,32,6,15,19,90,33,22,16,94,28,97,10,98,0]),([w162,w1,w2,w0,w3,w4,w5],[90,163,88,1,5,3,7,10,94,39,21,2,35,95,160,100,89])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BL stop_G8x4) (BN (BL stop_G8x5) (BL stop_G8x6)))) (BN (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BN (BL stop_G8x9) (BL stop_G8x10))) (BN (BL stop_G8x11) (BN (BN (BL stop_G8x12) (BL stop_G8x13)) (BL stop_G8x14)))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LL stop_B stop_W stop_I7 stop_C8x1)) (LN (LL stop_B stop_W stop_I7 stop_C8x2) (LL stop_B stop_W stop_I7 stop_C8x3))) (LN (LL stop_B stop_W stop_I7 stop_C8x4) (LN (LL stop_B stop_W stop_I7 stop_C8x5) (LL stop_B stop_W stop_I7 stop_C8x6)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x7) (LL stop_B stop_W stop_I7 stop_C8x8)) (LN (LL stop_B stop_W stop_I7 stop_C8x9) (LL stop_B stop_W stop_I7 stop_C8x10))) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13)) (LL stop_B stop_W stop_I7 stop_C8x14)))))
noncomputable def stop_G9x0:=[([w1,w2,w0,w7,w4,w5],[106,15,3,14,8,6,10,5,23,99,4,11,2,13,19,107,0]),([w23,w1,w2,w0,w3,w4,w5],[88,26,52,48,45,222,10,9,17,121,5,14,100,20,18,39,21,2,98,0]),([w1,w2,w0,w3,w4,w5,w15],[106,15,14,8,256,6,11,1,16,7,88,9,125,17,27,19,47,23,2,100,0]),([w16,w1,w2,w0,w3,w4,w5],[106,16,14,8,10,23,5,15,90,24,9,6,22,94,28,13,95,88,1,4,19,107,101,100,0]),([w69,w1,w2,w0,w3,w4,w5],[88,52,48,57,10,11,16,266,4,9,129,100,3,15,17,25,91,8,29,2,0]),([w41,w1,w2,w0,w3,w4,w5],[106,3,25,8,198,6,10,1,9,90,44,17,23,47,4,88,5,14,2,100,0]),([w124,w1,w2,w0,w3,w4,w5],[88,106,26,3,28,48,10,197,14,5,4,100,1,39,21,2,0]),([w1,w2,w0,w10,w3,w4,w5],[106,15,14,8,23,6,92,4,19,20,29,88,28,11,94,3,55,1,107,101,100,0])]
noncomputable def stop_G9x1:=[([w9,w1,w2,w0,w3,w4,w5],[88,106,8,11,23,27,14,13,12,3,5,94,20,4,1,21,38,95,101,107,0]),([w80,w1,w2,w0,w3,w4,w5],[88,106,8,213,1,16,9,14,11,23,12,5,4,98,19,2,38,0]),([w1,w25,w2,w0,w3,w4,w5],[88,22,28,32,60,229,17,113,9,20,100,1,14,7,4,5,8,2,0]),([w68,w1,w2,w0,w3,w4,w5],[88,28,14,45,10,11,265,5,16,128,46,15,100,1,7,17,9,12,2,90,0]),([w1,w2,w0,w11,w3,w4,w5],[106,3,14,8,23,6,10,5,92,4,15,1,94,33,22,19,88,9,52,107,101,100,0]),([w1,w2,w0,w3,w4,w5,w17],[106,3,14,8,264,10,1,12,44,9,23,17,6,130,19,5,28,32,88,2,4,0]),([w136,w1,w2,w0,w3,w4,w5],[88,106,43,14,16,10,45,1,15,5,100,48,99,9,2,95,107,0]),([w14,w1,w2,w0,w3,w4,w5],[88,1,23,19,8,26,6,262,17,9,10,114,25,91,11,3,18,29,20,2,51,166,116,0]),([w1,w2,w6,w0,w3,w4,w5],[9,14,12,4,23,1,153,19,6,96,88,22,3,8,122,42,16,18,10,2,116,0]),([w8,w1,w2,w0,w3,w4,w5],[27,7,8,5,116,90,6,11,10,88,4,1,22,14,104,19,23,42,20,9,3,100,30,2,153,0]),([w13,w1,w2,w0,w3,w4,w5],[88,28,32,47,275,12,29,6,3,105,15,8,17,4,1,5,9,25,11,10,30,16,2,153,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BL stop_G9x1))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LL stop_B stop_W stop_I8 stop_C9x1))
noncomputable def stop_G10x0:=[([w1,w2,w0,w3,w4,w5],[15,10,9,7,12,4,16,107,1,19,14,8,106,6,100,11,3,17,23,2,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (17942324399577174299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 330977466286474528996624717967146291483
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨2, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨2, by omega⟩ ⟨3, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨3, by omega⟩ ⟨7, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨2, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨3, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨7, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127610__k13

theorem PEqualNP.Outside.V_meta_127610__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942324399577174299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17942324399577174299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127610__k13.Main.upper, PEqualNP.Outside.V_meta_127610__k13.LB.lower⟩

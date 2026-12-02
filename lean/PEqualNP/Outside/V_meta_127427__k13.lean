import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127427__k13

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
def w0:=0xcccccccccccccccccccccccccccccccc
def w1:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w4:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w5:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w6:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w7:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w8:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w9:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w10:=0xfff00000fff00000fff00000fff0
def w11:=0xcccc0000cccc0000cccc0000cccc
def w12:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w13:=0xfffc0000fffc0000fffc0000fffc
def w14:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w15:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w16:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w17:=0xfffffff0fffffff0fffffff0fffffff0
def w18:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w19:=0xfff0fffcfff0fffcfff0fffcfff0fffc
def w20:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w21:=0xffffccccffffccccffffccccffffcccc
def w22:=0xfffafffafffafffafffafffafffafffa
def w23:=0xc000c000c000c000c000c000c000c
def w24:=0x88888888888888888888888888888888
def w25:=0xeeee0000eeee0000eeee0000eeee
def w26:=0xe0e00000e0e00000e0e00000e0e
def w27:=0xe000e000e000e000e000e000e000e
def w28:=0xaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaae
def w29:=0xffff0a0affff0a0affff0a0affff0a0a
def w30:=0x33333030333330303333303033333030
def w31:=0x44444444444444444444444444444444
def w32:=0x55505550555055505550555055505550
def w33:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w34:=0x50505050505050505050505050505050
def w35:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w36:=0x33303330333033303330333033303330
def w37:=0xff00ffccff00ffccff00ffccff00ffcc
def w38:=0x30303030303030303030303030303030
def w39:=0xfafafafafafafafafafafafafafafafa
def w40:=0x55555050555550505555505055555050
def w41:=0x22222222222222222222222222222222
def w42:=0xfffffcfcfffffcfcfffffcfcfffffcfc
def w43:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w44:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w45:=0x55005500550055005500550055005500
def w46:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w47:=0xccccc0c0ccccc0c0ccccc0c0ccccc0c0
def w48:=0xfff0fffefff0fffefff0fffefff0fffe
def w49:=0xffff0e0effff0e0effff0e0effff0e0e
def w50:=0x5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a
def w51:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w52:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w53:=0xfff03330fff03330fff03330fff03330
def w54:=0xc0c00000c0c00000c0c00000c0c
def w55:=0xfcfc0000fcfc0000fcfc0000fcfc
def w56:=0xfffa0000fffa0000fffa0000fffa
def w57:=0xf0f00000f0f00000f0f00000f0f0
def w58:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w59:=0xf0f0fefef0f0fefef0f0fefef0f0fefe
def w60:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w61:=0xff00ffeeff00ffeeff00ffeeff00ffee
def w62:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w63:=0xfffffafafffffafafffffafafffffafa
def w64:=0xaaaaaeaeaaaaaeaeaaaaaeaeaaaaaeae
def w65:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w66:=0xf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
def w67:=0xff00ff0eff00ff0eff00ff0eff00ff0e
def w68:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w69:=0xffff3330ffff3330ffff3330ffff3330
def w70:=0xf000f0e0f000f0e0f000f0e0f000f0e
def w71:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0
def w72:=0xffff5550ffff5550ffff5550ffff5550
def w73:=0xaeae0000aeae0000aeae0000aeae
def w74:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w75:=0xeee0eee0eee0eee0eee0eee0eee0eee0
def w76:=0xeeeee0e0eeeee0e0eeeee0e0eeeee0e0
def w77:=0xfff01110fff01110fff01110fff01110
def w78:=0xfffefffefffefffefffefffefffefffe
def w79:=0xffff000cffff000cffff000cffff000c
def w80:=0xffff0c0cffff0c0cffff0c0cffff0c0c
def w81:=0xffffccc0ffffccc0ffffccc0ffffccc0
def w82:=0xfffe0000fffe0000fffe0000fffe
def w83:=0x33323332333233323332333233323332
def w84:=0x33332020333320203333202033332020
def w85:=0x33333c3c33333c3c33333c3c33333c3c
def w86:=0x333c333c333c333c333c333c333c333c
def w87:=0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e
def w88:=0xbabababababababababababababababa
def w89:=0xcececececececececececececececece
def w90:=0xffff5050ffff5050ffff5050ffff5050
def w91:=0xfffff4f4fffff4f4fffff4f4fffff4f4
def w92:=0x33333330333333303333333033333330
def w93:=0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
def w94:=0x54545454545454545454545454545454
def w95:=0x55545554555455545554555455545554
def w96:=0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a
def w97:=0x66666666666666666666666666666666
def w98:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w99:=0xecececececececececececececececec
def w100:=0xff00ff0cff00ff0cff00ff0cff00ff0c
def w101:=0xffff4444ffff4444ffff4444ffff4444
def w102:=0xf0c00000f0c00000f0c00000f0c
def w103:=0x4c4c00004c4c00004c4c00004c4c
def w104:=0xaaae0000aaae0000aaae0000aaae
def w105:=0xc4c40000c4c40000c4c40000c4c4
def w106:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w107:=0xee00ee00ee00ee00ee00ee00ee00ee
def w108:=0xa0e0a0e0a0e0a0e0a0e0a0e0a0e0a0e
def w109:=0x33330202333302023333020233330202
def w110:=0x55555550555555505555555055555550
def w111:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w112:=0xaaaafffaaaaafffaaaaafffaaaaafffa
def w113:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w114:=0xbbbabbbabbbabbbabbbabbbabbbabbba
def w115:=0xbbbbb0b0bbbbb0b0bbbbb0b0bbbbb0b0
def w116:=0xcccc0808cccc0808cccc0808cccc0808
def w117:=0xcccc8080cccc8080cccc8080cccc8080
def w118:=0xccccfffcccccfffcccccfffcccccfffc
def w119:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w120:=0xeeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea
def w121:=0xfefefefefefefefefefefefefefefefe
def w122:=0xff00ffaeff00ffaeff00ffaeff00ffae
def w123:=0xff00fffcff00fffcff00fffcff00fffc
def w124:=0xffaaffeeffaaffeeffaaffeeffaaffee
def w125:=0xffccffccffccffccffccffccffccffcc
def w126:=0xffffceceffffceceffffceceffffcece
def w127:=0xffffececffffececffffececffffecec
def w128:=0xfffffffcfffffffcfffffffcfffffffc
def w129:=0xf000a000f000a000f000a000f000a
def w130:=0xf000c000f000c000f000c000f000c
def w131:=0x32323232323232323232323232323232
def w132:=0x33003300330033003300330033003300
def w133:=0x33332222333322223333222233332222
def w134:=0x33333232333332323333323233333232
def w135:=0x33333332333333323333333233333332
def w136:=0x5f5e5f5e5f5e5f5e5f5e5f5e5f5e5f5e
def w137:=0x70707070707070707070707070707070
def w138:=0xa0a2a0a2a0a2a0a2a0a2a0a2a0a2a0a2
def w139:=0xa0aca0aca0aca0aca0aca0aca0aca0ac
def w140:=0xaaaaa0a2aaaaa0a2aaaaa0a2aaaaa0a2
def w141:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w142:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w143:=0xdddcdddcdddcdddcdddcdddcdddcdddc
def w144:=0xdddddcdcdddddcdcdddddcdcdddddcdc
def w145:=0xeeee000eeeee000eeeee000eeeee000e
def w146:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w147:=0xff50ffdcff50ffdcff50ffdcff50ffdc
def w148:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w149:=0xfff4fff4fff4fff4fff4fff4fff4fff4
def w150:=0xfffa3332fffa3332fffa3332fffa3332
def w151:=0xfffc0000fffc0000fffc0000fffc0000
def w152:=0xfffffffafffffffafffffffafffffffa
def w153:=0xc0000000c0000000c0000000c
def w154:=0x4e4e00004e4e00004e4e00004e4e
def w155:=0x5550000055500000555000005550
def w156:=0x5f5a00005f5a00005f5a00005f5a
def w157:=0x5f5c00005f5c00005f5c00005f5c
def w158:=0x8c8c00008c8c00008c8c00008c8c
def w159:=0xaaaa0000aaaa0000aaaa0000aaaa
def w160:=0xbbba0000bbba0000bbba0000bbba
def w161:=0xcece0000cece0000cece0000cece
def w162:=0xdddc0000dddc0000dddc0000dddc
def w163:=0xf4f40000f4f40000f4f40000f4f4
def w164:=0xfefe0000fefe0000fefe0000fefe
def w165:=0xff500000ff500000ff500000ff50
def w166:=0xfff40000fff40000fff40000fff4
def w167:=0xa000e000a000e000a000e000a000e
def w168:=0x440044004400440044004400440044
def w169:=0xa0a0e0e0a0a0e0e0a0a0e0e0a0a0e0e
def w170:=0xc0c08080c0c08080c0c08080c0c0808
def w171:=0xf000f0c0f000f0c0f000f0c0f000f0c
def w172:=0xf0a0f0e0f0a0f0e0f0a0f0e0f0a0f0e
def w173:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w174:=0xf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e
def w175:=0x11101110111011101110111011101110
def w176:=0x11111010111110101111101011111010
def w177:=0x20202020202020202020202020202020
def w178:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w179:=0x33223322332233223322332233223322
def w180:=0x33336c6c33336c6c33336c6c33336c6c
def w181:=0x3333c6c63333c6c63333c6c63333c6c6
def w182:=0x40404040404040404040404040404040
def w183:=0x4444fff44444fff44444fff44444fff4
def w184:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w185:=0x55445544554455445544554455445544
def w186:=0x55505554555055545550555455505554
def w187:=0x55554444555544445555444455554444
def w188:=0x55555454555554545555545455555454
def w189:=0x5f505f5c5f505f5c5f505f5c5f505f5c
def w190:=0x5f5c5f5c5f5c5f5c5f5c5f5c5f5c5f5c
def w191:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w192:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w193:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w194:=0xaaeeaaaeaaeeaaaeaaeeaaaeaaeeaaae
def w195:=0xaeaea0a0aeaea0a0aeaea0a0aeaea0a0
def w196:=0xbbb0bbb0bbb0bbb0bbb0bbb0bbb0bbb0
def w197:=0xbbbbbababbbbbababbbbbababbbbbaba
def w198:=0xc0c0c4c4c0c0c4c4c0c0c4c4c0c0c4c4
def w199:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w200:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w201:=0xcccc000ccccc000ccccc000ccccc000c
def w202:=0xccccccc0ccccccc0ccccccc0ccccccc0
def w203:=0xccccccc8ccccccc8ccccccc8ccccccc8
def w204:=0xeeeeaaaeeeeeaaaeeeeeaaaeeeeeaaae
def w205:=0xeeeeeaeaeeeeeaeaeeeeeaeaeeeeeaea
def w206:=0xf1f1a0a0f1f1a0a0f1f1a0a0f1f1a0a0
def w207:=0xf5f5f4f4f5f5f4f4f5f5f4f4f5f5f4f4
def w208:=0xfafafefefafafefefafafefefafafefe
def w209:=0xff00ffceff00ffceff00ffceff00ffce
def w210:=0xff00fffeff00fffeff00fffeff00fffe
def w211:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w212:=0xffa0ffecffa0ffecffa0ffecffa0ffec
def w213:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w214:=0xffccfffcffccfffcffccfffcffccfffc
def w215:=0xffeeffeeffeeffeeffeeffeeffeeffee
def w216:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w217:=0xfff3aaa2fff3aaa2fff3aaa2fff3aaa2
def w218:=0xfffafffefffafffefffafffefffafffe
def w219:=0xfffc0f0cfffc0f0cfffc0f0cfffc0f0c
def w220:=0xfffc3330fffc3330fffc3330fffc3330
def w221:=0xffff000effff000effff000effff000e
def w222:=0xffff0f0cffff0f0cffff0f0cffff0f0c
def w223:=0xffff4e4effff4e4effff4e4effff4e4e
def w224:=0xffff5554ffff5554ffff5554ffff5554
def w225:=0xffff5f5affff5f5affff5f5affff5f5a
def w226:=0xffffeeeeffffeeeeffffeeeeffffeeee
def w227:=0xfffffefefffffefefffffefefffffefe
def w228:=0xe0000000e0000000e0000000e
def w229:=0xa0e00000a0e00000a0e00000a0e
def w230:=0xf0e00000f0e00000f0e00000f0e
def w231:=0x3330000033300000333000003330
def w232:=0x5f5000005f5000005f5000005f50
def w233:=0xdcdc0000dcdc0000dcdc0000dcdc
def w234:=0xecec0000ecec0000ecec0000ecec
def w235:=0xeeea0000eeea0000eeea0000eeea
def w236:=0xf5f40000f5f40000f5f40000f5f4
def w237:=0xf000e000f000e000f000e000f000e
def w238:=0x8c008c008c008c008c008c008c008c
def w239:=0xaa002200aa002200aa002200aa0022
def w240:=0xcc000c00cc000c00cc000c00cc000c
def w241:=0xf0003000f0003000f0003000f00030
def w242:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w243:=0x2020202020202020202020202020202
def w244:=0x4040404040404040404040404040404
def w245:=0x5040504050405040504050405040504
def w246:=0x8080808080808080808080808080808
def w247:=0xa0a5f5a0a0a5f5a0a0a5f5a0a0a5f5a
def w248:=0xa0acece0a0acece0a0acece0a0acece
def w249:=0xd0c0d0c0d0c0d0c0d0c0d0c0d0c0d0c
def w250:=0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w251:=0x10101010101010101010101010101010
def w252:=0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def w253:=0x33003330330033303300333033003330
def w254:=0x3333333c3333333c3333333c3333333c
def w255:=0x333f222a333f222a333f222a333f222a
def w256:=0x33663366336633663366336633663366
def w257:=0x33cc33cc33cc33cc33cc33cc33cc33cc
def w258:=0x4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a
def w259:=0x4c484c484c484c484c484c484c484c48
def w260:=0x5050dcdc5050dcdc5050dcdc5050dcdc
def w261:=0x5550dddc5550dddc5550dddc5550dddc
def w262:=0x5f005f4e5f005f4e5f005f4e5f005f4e
def w263:=0x5f5a5f5e5f5a5f5e5f5a5f5e5f5a5f5e
def w264:=0x76767676767676767676767676767676
def w265:=0x80808080808080808080808080808080
def w266:=0x80848084808480848084808480848084
def w267:=0xa0a0ececa0a0ececa0a0ececa0a0ecec
def w268:=0xa0afa0aca0afa0aca0afa0aca0afa0ac
def w269:=0xaaaaaaaeaaaaaaaeaaaaaaaeaaaaaaae
def w270:=0xaaae0a0eaaae0a0eaaae0a0eaaae0a0e
def w271:=0xaaaea0a0aaaea0a0aaaea0a0aaaea0a0
def w272:=0xaaafa0a0aaafa0a0aaafa0a0aaafa0a0
def w273:=0xaea0aea0aea0aea0aea0aea0aea0aea0
def w274:=0xafaaafaeafaaafaeafaaafaeafaaafae
def w275:=0xafaeafaeafaeafaeafaeafaeafaeafae
def w276:=0xbb00bb00bb00bb00bb00bb00bb00bb00
def w277:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w278:=0xbbbbbbb0bbbbbbb0bbbbbbb0bbbbbbb0
def w279:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w280:=0xcc00ccc0cc00ccc0cc00ccc0cc00ccc0
def w281:=0xcc40cc40cc40cc40cc40cc40cc40cc40
def w282:=0xcccc4040cccc4040cccc4040cccc4040
def w283:=0xcccceeeecccceeeecccceeeecccceeee
def w284:=0xccccfcfcccccfcfcccccfcfcccccfcfc
def w285:=0xddccddccddccddccddccddccddccddcc
def w286:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w287:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w288:=0xeeee2222eeee2222eeee2222eeee2222
def w289:=0xeeeeeee0eeeeeee0eeeeeee0eeeeeee0
def w290:=0xf0f0f4f4f0f0f4f4f0f0f4f4f0f0f4f4
def w291:=0xf0f0fffcf0f0fffcf0f0fffcf0f0fffc
def w292:=0xf0fff0faf0fff0faf0fff0faf0fff0fa
def w293:=0xf3f3a2a2f3f3a2a2f3f3a2a2f3f3a2a2
def w294:=0xf3f3f2f2f3f3f2f2f3f3f2f2f3f3f2f2
def w295:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w296:=0xfcfc3030fcfc3030fcfc3030fcfc3030
def w297:=0xff00ff4cff00ff4cff00ff4cff00ff4c
def w298:=0xff00ff8cff00ff8cff00ff8cff00ff8c
def w299:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w300:=0xff00ffc4ff00ffc4ff00ffc4ff00ffc4
def w301:=0xff00ffdcff00ffdcff00ffdcff00ffdc
def w302:=0xff00ffecff00ffecff00ffecff00ffec
def w303:=0xff00fff4ff00fff4ff00fff4ff00fff4
def w304:=0xff0affceff0affceff0affceff0affce
def w305:=0xff11ff10ff11ff10ff11ff10ff11ff10
def w306:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w307:=0xff503310ff503310ff503310ff503310
def w308:=0xffc0ffc4ffc0ffc4ffc0ffc4ffc0ffc4
def w309:=0xfff05150fff05150fff05150fff05150
def w310:=0xfff0b3b0fff0b3b0fff0b3b0fff0b3b0
def w311:=0xfff0fff4fff0fff4fff0fff4fff0fff4
def w312:=0xfff3fff2fff3fff2fff3fff2fff3fff2
def w313:=0xfff5fff4fff5fff4fff5fff4fff5fff4
def w314:=0xfffabbbafffabbbafffabbbafffabbba
def w315:=0xffff0022ffff0022ffff0022ffff0022
def w316:=0xffff008cffff008cffff008cffff008c
def w317:=0xffff0a0effff0a0effff0a0effff0a0e
def w318:=0xffff1110ffff1110ffff1110ffff1110
def w319:=0xffff2222ffff2222ffff2222ffff2222
def w320:=0xffff3030ffff3030ffff3030ffff3030
def w321:=0xffff3332ffff3332ffff3332ffff3332
def w322:=0xffff5454ffff5454ffff5454ffff5454
def w323:=0xffff5f5cffff5f5cffff5f5cffff5f5c
def w324:=0xffff8888ffff8888ffff8888ffff8888
def w325:=0xffffa0acffffa0acffffa0acffffa0ac
def w326:=0xffffbbb0ffffbbb0ffffbbb0ffffbbb0
def w327:=0xffffc0c0ffffc0c0ffffc0c0ffffc0c0
def w328:=0xffffcc40ffffcc40ffffcc40ffffcc40
def w329:=0xffffeee0ffffeee0ffffeee0ffffeee0
def w330:=0xffffff30ffffff30ffffff30ffffff30
def w331:=0xffffff50ffffff50ffffff50ffffff50
def w332:=0xffffffc0ffffffc0ffffffc0ffffffc0
def w333:=0xfffffff4fffffff4fffffff4fffffff4
def w334:=0xffffffff00000000ffffffff00000000
def s1_T : Nat := 0x86868686868686868686868686868686
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,12,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RN (RL (1,0)) (RL (7,4))) (RL (2,3))) (RN (RN (RL (2,0)) (RL (1,4))) (RL (7,5)))) (RN (RN (RN (RL (2,6)) (RL (7,3))) (RL (7,6))) (RN (RN (RL (1,5)) (RL (2,4))) (RL (1,3))))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w8,w52],[1,5]),([w16,w51],[1,5]),([w12,w24],[1,5,9]),([w252,w1],[1,5]),([w258,w0],[1,5]),([w264,w3],[1,9]),([w96,w65],[1,5]),([w93,w88],[1,5]),([w97,w74],[1,2,9])]
noncomputable def s1_D1:=(BL s1_G1x0)
set_option maxHeartbeats 0 in theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w8,w96,w0],[3,8,1]),([w96,w0,w3],[1,3,7,5,4,2]),([w93,w1,w3],[1,3,6,5,2,4]),([w8,w137,w0],[3,4,1,5,2,0]),([w24,w89,w3],[2,9,5,6,1,0]),([w12,w24,w3],[5,9,2]),([w16,w38,w51],[1,5,12,4]),([w16,w51,w3],[1,5,9,2]),([w38,w93,w1],[1,5,4,12,0]),([w51,w0,w3],[1,2,5,4,3,0]),([w8,w52,w3],[3,9,1,5,4])]
noncomputable def s1_G2x1:=[([w16,w38,w1],[1,5,12,4,0]),([w16,w38,w88],[1,5,0]),([w24,w20,w3],[5,7,1,9,2,0]),([w52,w9,w1],[3,7,0]),([w52,w3,w39],[3,9,0]),([w16,w177,w1],[1,5,0]),([w16,w51,w1],[3,8,1]),([w16,w51,w0],[1,5,3])]
noncomputable def s1_G2x2:=[([w52,w1,w3],[1,3,4,5,2,0]),([w8,w52],[1,5,3,8]),([w8,w34,w52],[1,5,11,2]),([w24,w74,w7],[5,6,0]),([w12,w24],[1,10,9,5]),([w24,w3,w121],[5,9,0]),([w51,w3,w18],[1,9,0])]
noncomputable def s1_G2x3:=[([w34,w96,w0],[3,2,11,5,1,0]),([w8,w16,w24],[1,3,5,8,0]),([w1,w142,w18],[1,9,0]),([w16,w137,w1],[1,5,2,4,0]),([w1,w46,w99],[1,6,0]),([w16,w51],[1,5,3,8])]
noncomputable def s1_G2x4:=[([w16,w1,w89],[5,2,8,3,1,0]),([w1,w65,w3],[1,4,2,5]),([w41,w94,w3],[4,2,0]),([w16,w93,w1],[1,5,3])]
noncomputable def s1_G2x5:=[([w8,w182,w0],[1,5,0]),([w8,w52,w0],[1,5,3]),([w8,w52,w1],[3,8,1]),([w8,w20,w0],[8,1,4,5,3,0]),([w1,w0,w74],[1,4,2,5]),([w88,w0,w3],[1,4,2,5]),([w131,w31,w3],[4,2,0]),([w96,w1,w0],[2,4,3,8]),([w8,w34,w65],[1,5,0]),([w93,w1,w0],[1,5,4,2])]
noncomputable def s1_G2x6:=[([w12,w24,w7],[2,5,6,1,9]),([w12,w24,w0],[1,2,5,6,8]),([w12,w24,w1],[3,4,8,7,5]),([w12,w41,w1],[3,4,0]),([w12,w31,w0],[1,2,0]),([w12,w1,w0],[2,4,5,8,0]),([w113,w0,w39],[3,9,0])]
noncomputable def s1_G2x7:=[([w9,w0,w119],[3,6,4,5,1,0]),([w1,w0,w3],[1,4,2,5]),([w24,w7,w3],[2,9,5,6,1,0]),([w97,w7,w3],[2,1,5,6,9,0]),([w97,w24,w3],[2,10,5]),([w97,w0,w3],[1,6,2,4]),([w97,w1,w3],[3,7,2,4]),([w8,w34,w0],[3,11,1,5,2,0]),([w51,w46,w0],[1,6,0])]
noncomputable def s1_D2:=(BN (BL s1_G2x0) (BN (BN (BL s1_G2x1) (BL s1_G2x2)) (BN (BL s1_G2x3) (BN (BN (BL s1_G2x4) (BL s1_G2x5)) (BN (BL s1_G2x6) (BL s1_G2x7))))))
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x1 : K true s1_T s1_t 1 s1_D1 s1_G2x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x2 : K true s1_T s1_t 1 s1_D1 s1_G2x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x3 : K true s1_T s1_t 1 s1_D1 s1_G2x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x4 : K true s1_T s1_t 1 s1_D1 s1_G2x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x5 : K true s1_T s1_t 1 s1_D1 s1_G2x5 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x6 : K true s1_T s1_t 1 s1_D1 s1_G2x6 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C2x7 : K true s1_T s1_t 1 s1_D1 s1_G2x7 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LN (LL s1_B s1_W s1_I1 s1_C2x0) (LN (LN (LL s1_B s1_W s1_I1 s1_C2x1) (LL s1_B s1_W s1_I1 s1_C2x2)) (LN (LL s1_B s1_W s1_I1 s1_C2x3) (LN (LN (LL s1_B s1_W s1_I1 s1_C2x4) (LL s1_B s1_W s1_I1 s1_C2x5)) (LN (LL s1_B s1_W s1_I1 s1_C2x6) (LL s1_B s1_W s1_I1 s1_C2x7))))))
noncomputable def s1_G3x0:=[([w8,w24,w0,w3],[1,2,3,6,4,8,0]),([w8,w31,w0,w3],[8,9,2,5,4,3,6,0]),([w8,w1,w0,w3],[3,8,2,1,4,6,7,0]),([w9,w1,w0,w3],[3,7,6,4,11,2,1]),([w1,w0,w3,w60],[1,6,8,7,4])]
noncomputable def s1_G3x1:=[([w24,w1,w3,w18],[2,10,1,5,8,3,4,0]),([w41,w1,w3,w18],[2,3,7,9,1,5,4,0]),([w1,w0,w3,w18],[1,6,12,7,2,3,4]),([w38,w88,w0,w3],[1,6,9,4,3,2,0]),([w177,w1,w0,w3],[1,6,3,7,4,2,0]),([w243,w1,w0,w3],[3,7,5,6,1,8,4]),([w193,w1,w0,w3],[3,7,2,10,5]),([w51,w1,w0,w3],[3,2,8,10,1,0])]
noncomputable def s1_G3x2:=[([w1,w0,w99,w3],[1,6,2,3,7,4,0]),([w1,w0,w89,w3],[5,2,8,1,6,3,4,0]),([w38,w1,w0,w3],[1,6,7,4,3,2,0]),([w9,w0,w3,w39],[3,7,4,2,0]),([w16,w38,w1,w3],[1,5,6,2,9,4,0])]
noncomputable def s1_G3x3:=[([w8,w34,w0,w3],[3,7,1,5,4,9,2,0]),([w1,w0,w3,w295],[1,6,3,7,2]),([w137,w1,w0,w3],[1,3,10,6,7,2,5,0]),([w1,w0,w74,w3],[1,6,3,7,2]),([w51,w0,w3],[1,6,3,2,8,10,0]),([w12,w1,w0,w3],[6,7,5,8,2,0]),([w1,w113,w0,w3],[1,3,7,6,2,4,0]),([w1,w46,w3,w18],[1,6,2,4,0])]
noncomputable def s1_G3x4:=[([w16,w38,w1],[1,5,4,3,8,12,0]),([w34,w1,w0,w3],[3,7,6,2,5,4,0]),([w9,w1,w46,w0],[2,3,4,1,6,5,7,0]),([w8,w1,w46,w0],[3,8,2,1,10,6,7,0]),([w1,w0,w119,w3],[3,7,4,1,6,2,0]),([w8,w16,w1,w0],[2,7,4,6,1,3,0]),([w182,w1,w0,w3],[1,4,5,6,2,7,3,0]),([w244,w1,w0,w3],[1,6,8,7,5,3,2]),([w34,w1,w65,w3],[7,3,9,2,1,4,0]),([w52,w1,w0,w3],[1,4,5,10,3,0]),([w1,w46,w0,w3],[1,6,7,2,12,4,3])]
noncomputable def s1_G3x5:=[([w8,w9,w0,w3],[3,7,1,5,11,0]),([w38,w1,w46,w0],[1,6,4,12,0]),([w38,w51,w0,w3],[1,6,3,2,0]),([w1,w0,w74,w7],[4,2,5,8,1,3,0]),([w34,w0,w3,w39],[3,7,9,11,0]),([w1,w0,w3,w121],[5,8,4,2,1,3,0]),([w1,w0,w142,w3],[1,6,3,7,4,2,0])]
noncomputable def s1_G3x6:=[([w12,w1,w0,w7],[2,4,5,8,0]),([w1,w199,w0,w3],[1,6,4,10,8]),([w52,w1,w3],[1,3,7,4,5,10,0]),([w1,w20,w0,w3],[8,4,5,1,3,2,7,0]),([w9,w1,w0,w39],[3,7,6,1,0]),([w8,w1,w0,w39],[3,8,11,0]),([w16,w24,w1,w3],[3,4,1,7,2,5,0]),([w16,w41,w1,w3],[5,9,4,8,2,1,7,0]),([w8,w34,w1,w0],[3,8,1,6,2,0]),([w16,w1,w0,w3],[1,5,4,3,2,6,7,0])]
noncomputable def s1_G3x7:=[([w34,w9,w1,w0],[3,7,11,2,0]),([w34,w52,w1,w3],[3,7,1,4,0]),([w38,w1,w3,w18],[1,6,9,12,0]),([w16,w38,w1,w0],[1,5,3,4,7,0]),([w265,w1,w0,w3],[1,4,2,5,6,7,10]),([w246,w1,w0,w3],[1,6,3,5,8,10,2,4]),([w1,w0,w3,w146],[3,7,5,6,2]),([w184,w1,w0,w3],[1,4,2,5,3]),([w178,w1,w0,w3],[3,2,4,8,1]),([w192,w1,w0,w3],[3,7,2,4,1]),([w1,w279,w0,w3],[1,6,4,2,3]),([w16,w1,w0,w18],[1,5,12,0])]
noncomputable def s1_G3x8:=[([w24,w0,w3,w39],[4,10,1,8,5,3,2,0]),([w31,w0,w3,w39],[4,1,6,9,3,8,2,0]),([w1,w0,w3,w39],[3,7,11,6,4,1,2]),([w251,w1,w0,w3],[1,4,2,5,0]),([w131,w1,w0,w3],[5,2,4,1,8,3,0]),([w1,w65,w3],[1,9,3,7,2,4]),([w1,w0,w65,w3],[1,4,2,5,3]),([w94,w1,w0,w3],[8,4,2,5,3,1,0]),([w1,w0,w74],[1,6,3,7,2,4]),([w88,w0,w3],[1,6,3,9,2,4]),([w1,w88,w0,w3],[3,2,4,8,1])]
noncomputable def s1_G3x9:=[([w1,w46,w0,w18],[1,6,7,3,0]),([w12,w1,w0],[2,4,6,7,5,8,0]),([w16,w1,w46,w3],[1,6,5,12,0])]
noncomputable def s1_G3x10:=[([w16,w9,w1,w0],[1,5,4,10,3,6,7,0])]
noncomputable def s1_G3x11:=[([w41,w1,w0,w3],[2,4,1,8,3,5,9]),([w41,w24,w0,w3],[4,2,9,6,5,0]),([w31,w1,w0,w3],[4,2,5,3,1,8,9]),([w31,w24,w1,w3],[2,4,9,7,8,0]),([w24,w7,w3],[2,10,1,5,6,9,0]),([w24,w0,w7,w3],[4,2,8,5,6,3,1,0]),([w24,w1,w7,w3],[2,4,5,8,7,1,3,0]),([w41,w1,w7,w3],[4,2,9,3,0]),([w31,w0,w7,w3],[2,4,9,1,0]),([w24,w1,w0,w3],[2,10,3,5,8,1,4,0]),([w1,w0,w7,w3],[4,2,5,8,1,3,0]),([w41,w31,w0,w3],[4,2,8,3,0]),([w41,w31,w1,w3],[4,2,1,5,0]),([w8,w34,w0],[3,8,2,1,5,11,0])]
noncomputable def s1_D3:=(BN (BN (BN (BL s1_G3x0) (BN (BL s1_G3x1) (BL s1_G3x2))) (BL s1_G3x3)) (BN (BN (BL s1_G3x4) (BN (BL s1_G3x5) (BL s1_G3x6))) (BN (BL s1_G3x7) (BN (BL s1_G3x8) (BN (BL s1_G3x9) (BN (BL s1_G3x10) (BL s1_G3x11)))))))
set_option maxHeartbeats 0 in theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x1 : K true s1_T s1_t 2 s1_D2 s1_G3x1 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x2 : K true s1_T s1_t 2 s1_D2 s1_G3x2 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x3 : K true s1_T s1_t 2 s1_D2 s1_G3x3 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x4 : K true s1_T s1_t 2 s1_D2 s1_G3x4 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x5 : K true s1_T s1_t 2 s1_D2 s1_G3x5 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x6 : K true s1_T s1_t 2 s1_D2 s1_G3x6 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x7 : K true s1_T s1_t 2 s1_D2 s1_G3x7 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x8 : K true s1_T s1_t 2 s1_D2 s1_G3x8 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x9 : K true s1_T s1_t 2 s1_D2 s1_G3x9 = true := rfl
theorem s1_C3x10 : K true s1_T s1_t 2 s1_D2 s1_G3x10 = true := rfl
set_option maxHeartbeats 0 in theorem s1_C3x11 : K true s1_T s1_t 2 s1_D2 s1_G3x11 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LN (LN (LN (LL s1_B s1_W s1_I2 s1_C3x0) (LN (LL s1_B s1_W s1_I2 s1_C3x1) (LL s1_B s1_W s1_I2 s1_C3x2))) (LL s1_B s1_W s1_I2 s1_C3x3)) (LN (LN (LL s1_B s1_W s1_I2 s1_C3x4) (LN (LL s1_B s1_W s1_I2 s1_C3x5) (LL s1_B s1_W s1_I2 s1_C3x6))) (LN (LL s1_B s1_W s1_I2 s1_C3x7) (LN (LL s1_B s1_W s1_I2 s1_C3x8) (LN (LL s1_B s1_W s1_I2 s1_C3x9) (LN (LL s1_B s1_W s1_I2 s1_C3x10) (LL s1_B s1_W s1_I2 s1_C3x11)))))))
noncomputable def s1_G4x0:=[([w9,w1,w0,w3],[3,7,1,2,5,6,4,11,0]),([w8,w1,w0,w3],[3,8,2,6,7,1,4,0]),([w34,w1,w0,w3],[3,7,1,4,5,10,6,2,0]),([w1,w0,w3,w39],[3,7,6,4,10,11,1,2,0]),([w38,w1,w0,w3],[1,6,3,2,8,10,7,4,0]),([w1,w0,w3,w18],[1,6,7,2,10,12,3,4,0]),([w1,w46,w0,w3],[1,6,3,4,8,7,2,12,0]),([w16,w1,w0,w3],[1,5,4,7,6,3,2,0]),([w24,w1,w0,w3],[2,10,3,1,4,5,8,0]),([w1,w0,w7,w3],[2,4,5,8,6,7,1,3,0]),([w41,w1,w0,w3],[2,4,3,5,6,1,8,9,0]),([w31,w1,w0,w3],[4,2,1,8,7,5,3,9,0])]
noncomputable def s1_D4:=(BL s1_G4x0)
set_option maxHeartbeats 0 in theorem s1_C4x0 : K true s1_T s1_t 3 s1_D3 s1_G4x0 = true := rfl
theorem s1_I4 : LevelNT true s1_T 4 s1_D4 := (LL s1_B s1_W s1_I3 s1_C4x0)
noncomputable def s1_G5x0:=[([w1,w0,w3],[1,6,3,7,2,4,0])]
noncomputable def s1_D5:=(BL s1_G5x0)
theorem s1_C5x0 : K true s1_T s1_t 4 s1_D4 s1_G5x0 = true := rfl
theorem s1_I5 : LevelNT true s1_T 5 s1_D5 := (LL s1_B s1_W s1_I4 s1_C5x0)
theorem s1_L : LowN true s1_R s1_T 6 := lowSearchT s1_B s1_I5 63 (rfl)
def s2_T : Nat := 0x18181818181818181818181818181818
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,9,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RN (RL (4,5)) (RL (4,2))) (RL (4,0))) (RN (RL (4,6)) (RL (3,0)))) (RN (RN (RL (3,2)) (RL (3,7))) (RN (RL (3,1)) (RL (4,1))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0:=[([w1,w99,w3],[3,2,6,5,1]),([w193,w0,w3],[1,2,5,6]),([w1,w0,w146],[1,2,4,3,6]),([w1,w0,w142],[3,4,2,1,5])]
noncomputable def s2_G2x1:=[([w16,w38,w1],[1,2,9]),([w1,w113,w0],[2,1,3,4,5]),([w1,w199,w3],[1,4,3,5,6]),([w0,w119,w3],[1,2,4,6,5]),([w184,w1,w3],[1,2,4,3]),([w178,w0,w3],[1,2,4,3]),([w1,w0,w60],[1,4,3,2,6]),([w131,w1,w3],[3,4,1,2]),([w94,w0,w3],[1,2,3,4]),([w24,w7,w3],[6,5,7]),([w8,w34,w0],[3,4,8])]
noncomputable def s2_D2:=(BN (BL s2_G2x0) (BL s2_G2x1))
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
set_option maxHeartbeats 0 in theorem s2_C2x1 : K true s2_T s2_t 1 s2_D1 s2_G2x1 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LN (LL s2_B s2_W s2_I1 s2_C2x0) (LL s2_B s2_W s2_I1 s2_C2x1))
noncomputable def s2_G3x0:=[([w9,w1,w0,w3],[3,4,1,6,2,8,5,0]),([w8,w1,w0,w3],[3,4,2,6,5,1,0]),([w34,w1,w0,w3],[4,3,1,5,2,6,0]),([w1,w0,w3,w39],[4,3,1,8,6,2,5,0]),([w38,w1,w0,w3],[2,1,3,5,4,6,0]),([w1,w0,w3,w18],[1,2,9,3,6,4,5,0]),([w1,w46,w0,w3],[1,2,3,6,9,5,4,0]),([w16,w1,w0,w3],[1,2,4,6,5,3,0]),([w24,w1,w0,w3],[5,6,2,4,3,1,0]),([w1,w0,w7,w3],[6,5,2,4,1,3,0]),([w41,w1,w0,w3],[5,6,1,4,3,2,7,0]),([w31,w1,w0,w3],[5,6,2,3,1,4,7,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
set_option maxHeartbeats 0 in theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
noncomputable def s2_G4x0:=[([w1,w0,w3],[1,2,3,4,5,6,0])]
noncomputable def s2_D4:=(BL s2_G4x0)
theorem s2_C4x0 : K true s2_T s2_t 3 s2_D3 s2_G4x0 = true := rfl
theorem s2_I4 : LevelNT true s2_T 4 s2_D4 := (LL s2_B s2_W s2_I3 s2_C4x0)
theorem s2_L : LowN true s2_R s2_T 5 := lowSearchT s2_B s2_I4 63 (rfl)
def s3_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w65,w3],[1,2]),([w0,w74],[1,6])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w9,w0,w3],[1,4,3]),([w34,w0,w3],[1,4,2,7,0]),([w0,w7,w3],[3,5,1,6,2,0]),([w41,w0,w3],[7,3,1])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w1,w0,w3],[2,5,4,8,3,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := []
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  intro s hs; cases hs
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s4_t : Tabs := (0,8,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D0 : BTree StP := BL []
theorem s4_I0 : LevelNT true s4_T 0 s4_D0 := levelEmpty
noncomputable def s4_G1x0:=[([w119,w3],[1,2]),([w1,w113],[1,3,2])]
noncomputable def s4_D1:=(BL s4_G1x0)
theorem s4_C1x0 : K true s4_T s4_t 0 s4_D0 s4_G1x0 = true := rfl
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := (LL s4_B s4_W s4_I0 s4_C1x0)
noncomputable def s4_G2x0:=[([w1,w46,w3],[1,2,3,4,6,0]),([w38,w1,w3],[1,5,3]),([w1,w7,w3],[3,4,1]),([w31,w1,w3],[3,4,7,2,0])]
noncomputable def s4_D2:=(BL s4_G2x0)
set_option maxHeartbeats 0 in theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w1,w0,w3],[1,2,4,6,8,5,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
theorem s4_L : LowN true s4_R s4_T 4 := lowSearchT s4_B s4_I3 63 (rfl)
def s5_T : Nat := 0xacacacacacacacacacacacacacacacac
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D1 : BTree StP := BL []
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := levelEmpty
noncomputable def s5_G2x0:=[([w1,w0,w3],[2,4,5,1,3,6])]
noncomputable def s5_D2:=(BL s5_G2x0)
theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
theorem s5_L : LowN true s5_R s5_T 3 := lowSearchT s5_B s5_I2 63 (rfl)
def s6_T : Nat := 0x9e209e209e209e209e209e209e209e2
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,3,1]),(0x55555555555555555555555555555555,5,[1,2,3]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,3,[2,0,1])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s1_B s1_L rfl,mkSlice (w:=0) s6_B s2_B s2_L rfl,mkSlice (w:=2) s6_B s3_B s3_L rfl,mkSlice (w:=0) s6_B s4_B s4_L rfl,mkSlice (w:=0) s6_B s5_B s5_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,2)]))) (RL (0,[(2,1,2),(1,3,0)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(0,1,2)])))) (RN (RN (RN (RL (2,[(3,0,2)])) (RL (0,[]))) (RL (0,[(1,1,2),(0,0,1)]))) (RN (RL (3,[(3,1,2)])) (RL (0,[(1,0,1),(3,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,0,2),(2,3,1),(3,0,1)]))) (RL (0,[(3,1,2),(2,1,2)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(1,0,2)])))) (RN (RN (RL (1,[(2,0,2)])) (RL (0,[(1,1,2),(2,3,0)]))) (RN (RL (0,[(0,1,2),(1,3,0)])) (RL (2,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,2),(2,3,1)]))) (RL (1,[(2,0,2),(3,0,2)]))) (RN (RL (0,[(1,0,2),(3,0,1)])) (RL (0,[(3,0,1)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (1,[(1,0,2),(2,3,1)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(3,0,2),(3,3,1)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (0,[(1,0,2),(0,3,1)]))) (RL (0,[(3,1,2)]))) (RN (RL (0,[(3,1,2),(1,3,0)])) (RL (0,[(1,0,1),(0,3,2)])))) (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(1,1,2),(0,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(3,0,2),(1,3,1)])))))))
def s6_t : Tabs := (37,25,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (8,12)) (RL (5,4))) (RN (RL (1,3)) (RL (7,2)))) (RN (RN (RL (6,4)) (RL (5,15))) (RL (11,3)))) (RN (RN (RN (RL (11,9)) (RL (11,15))) (RL (8,0))) (RN (RN (RL (1,9)) (RL (7,14))) (RL (5,12))))) (RN (RN (RN (RN (RL (7,3)) (RL (1,2))) (RL (8,9))) (RN (RN (RL (1,0)) (RL (11,2))) (RL (6,2)))) (RN (RN (RN (RL (11,10)) (RL (7,13))) (RL (8,10))) (RN (RN (RL (6,14)) (RL (8,2))) (RL (6,3)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w256,w1,w3,w5],[18,5,7,2,1,4,11])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w58,w1,w275,w0,w5],[5,3,8,13,25,2,4,6,28]),([w58,w45,w1,w0,w5],[1,2,5,12,3,4,8,6,13,22]),([w249,w45,w1,w0,w5],[1,2,5,12,6,4,8,7,22,30]),([w245,w58,w1,w0,w5],[5,8,12,6,2,4,16,19,3,15,28,38,46]),([w58,w1,w0,w5,w43],[2,5,3,1,14,4,15,13,6,8])]
noncomputable def s6_G4x1:=[([w107,w45,w0,w3],[3,1,16,6,10,18,12,17,31,60,56]),([w98,w0,w3,w5,w43],[10,2,9,1,3,14,28,11,27,30]),([w45,w191,w7,w3,w5],[16,1,6,12,3,11,5,7,26,28]),([w45,w98,w0,w3,w5],[12,16,1,18,11,7,30,28]),([w107,w98,w0,w3,w5],[18,1,16,3,10,7,11,30,28]),([w1,w200,w3,w5,w215],[2,1,4,18,3,6,5,11,26,53,0]),([w107,w45,w0,w3,w5],[16,1,18,3,10,11,31,26]),([w257,w1,w3,w5],[6,9,19,20,10,1,24,5,17,26,29]),([w168,w179,w1,w3,w5],[1,14,4,9,7,8,11,2,15,30,27,0]),([w185,w0,w3,w5,w43],[4,1,9,2,6,3,28,17,8,26]),([w250,w1,w0,w5,w43],[2,5,3,1,14,4,7,15,17,8])]
noncomputable def s6_D4:=(BN (BL s6_G4x0) (BL s6_G4x1))
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C4x1 : K true s6_T s6_t 3 s6_D3 s6_G4x1 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LN (LL s6_B s6_W s6_I3 s6_C4x0) (LL s6_B s6_W s6_I3 s6_C4x1))
noncomputable def s6_G5x0:=[([w58,w1,w0,w5],[6,4,2,5,3,8,26,13,47,39,38,0])]
noncomputable def s6_G5x1:=[([w1,w0,w287,w3,w5],[9,1,2,11,5,7,4,27,40,3,29,28]),([w98,w0,w3,w5],[37,18,27,16,12,1,11,7,28,26,32,30,0]),([w1,w98,w0,w3,w5],[9,7,2,1,12,32,37,27,26,0]),([w1,w0,w286,w3,w5],[6,5,3,1,4,2,11,19,36,61,26]),([w107,w1,w0,w3,w5],[4,9,1,2,32,59,26,27,0]),([w45,w1,w0,w285,w3,w5],[1,12,6,7,29,30,4,8,16,22,27,35,0])]
noncomputable def s6_G5x2:=[([w1,w276,w0,w3,w5],[6,9,1,2,10,3,8,5,27,55,34]),([w106,w45,w1,w0,w3,w5],[1,2,6,3,12,7,31,4,11,29,32,0]),([w185,w1,w0,w3,w5],[9,2,1,7,8,12,6,26,48,31,27,0]),([w45,w191,w1,w0,w3,w5],[1,2,12,6,13,7,10,29,11,22,26,28,0]),([w1,w277,w0,w3,w5],[5,3,1,8,7,2,10,14,26,42,29,28]),([w45,w0,w7,w3,w5],[30,1,16,18,6,35,3,28,27,0]),([w1,w0,w3,w5,w43,w125],[2,10,1,3,13,14,4,23,6,28,20,5,8,7,27,26,33,0]),([w106,w132,w1,w3,w5],[10,1,2,29,9,5,3,21,27,44,12,26,43,0]),([w1,w0,w3,w5,w43,w215],[2,1,3,10,7,14,4,15,9,5,8,30,32,33,0])]
noncomputable def s6_G5x3:=[([w1,w141,w0,w3,w5,w43],[2,4,1,10,5,7,19,14,15,6,3,13,20,11,34,26,27]),([w106,w1,w0,w3,w5,w43],[1,2,4,3,7,14,28,5,13,10,15,6,21,11,26,27,0]),([w1,w200,w0,w3,w5,w43],[2,1,4,7,10,13,14,15,6,9,5,11,26,27,0]),([w168,w1,w0,w3,w5,w43],[1,14,3,10,7,5,4,2,15,6,9,11,31,27,0]),([w179,w1,w0,w3,w5,w43],[2,1,10,13,4,7,14,9,15,5,8,30,27,0]),([w1,w0,w3,w5,w306],[4,17,9,1,2,12,8,27,57,31]),([w45,w0,w3,w5,w43],[5,12,2,1,54,17,10,4,28,7,13,14,30]),([w45,w1,w0,w3,w5,w125],[1,6,3,12,13,29,4,8,32,16,22,30,35,0]),([w1,w141,w3,w5,w125],[4,17,1,49,29,5,9,19,26,3,12,20,24,27,0]),([w132,w1,w0,w3,w5,w43],[2,1,10,4,5,13,14,3,7,23,6,21,8,36,26,27])]
noncomputable def s6_D5:=(BN (BL s6_G5x0) (BN (BN (BL []) (BN (BL s6_G5x1) (BL s6_G5x2))) (BL s6_G5x3)))
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x1 : K true s6_T s6_t 4 s6_D4 s6_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x2 : K true s6_T s6_t 4 s6_D4 s6_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s6_C5x3 : K true s6_T s6_t 4 s6_D4 s6_G5x3 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LN (LL s6_B s6_W s6_I4 s6_C5x0) (LN (LN levelEmpty (LN (LL s6_B s6_W s6_I4 s6_C5x1) (LL s6_B s6_W s6_I4 s6_C5x2))) (LL s6_B s6_W s6_I4 s6_C5x3)))
noncomputable def s6_G6x0:=[([w1,w0,w7,w3,w5],[26,1,11,28,2,52,9,4,6,7,3,0]),([w31,w1,w0,w3,w5],[27,14,8,58,28,17,9,10,3,1,26,0]),([w1,w0,w3,w5,w125],[26,6,1,39,2,4,12,13,31,3,20,5,27,0]),([w132,w1,w0,w3,w5],[26,10,1,41,2,6,5,8,13,3,9,34,21,27,29,0]),([w1,w141,w0,w3,w5],[27,4,19,17,50,9,36,2,7,3,20,26,29,0]),([w106,w1,w0,w3,w5],[27,2,4,45,1,6,3,11,7,32,5,21,26,28,0]),([w1,w0,w3,w5,w43],[9,2,33,28,5,7,1,3,13,14,4,10,6,27,26,0]),([w45,w1,w0,w3,w5],[5,51,28,12,2,1,7,6,13,29,4,18,27,26,0])]
noncomputable def s6_D6:=(BL s6_G6x0)
set_option maxHeartbeats 0 in theorem s6_C6x0 : K true s6_T s6_t 5 s6_D5 s6_G6x0 = true := rfl
theorem s6_I6 : LevelNT true s6_T 6 s6_D6 := (LL s6_B s6_W s6_I5 s6_C6x0)
noncomputable def s6_G7x0:=[([w1,w0,w3,w5],[6,5,3,2,1,7,8,62,4,28,0])]
noncomputable def s6_D7:=(BL s6_G7x0)
theorem s6_C7x0 : K true s6_T s6_t 6 s6_D6 s6_G7x0 = true := rfl
theorem s6_I7 : LevelNT true s6_T 7 s6_D7 := (LL s6_B s6_W s6_I6 s6_C7x0)
theorem s6_L : LowN true s6_R s6_T 8 := lowSearchT s6_B s6_I7 5 (rfl)
def s7_T : Nat := 0x87868786878687868786878687868786
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,1,2])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D5 : BTree StP := BL []
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := levelEmpty
noncomputable def s7_G6x0:=[([w1,w0,w3,w5],[1])]
noncomputable def s7_D6:=(BL s7_G6x0)
theorem s7_C6x0 : K true s7_T s7_t 5 s7_D5 s7_G6x0 = true := rfl
theorem s7_I6 : LevelNT true s7_T 6 s7_D6 := (LL s7_B s7_W s7_I5 s7_C6x0)
theorem s7_L : LowN true s7_R s7_T 7 := lowSearchT s7_B s7_I6 5 (rfl)
def s8_T : Nat := 0x3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e3e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := []
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  intro s hs; cases hs
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s8_t : Tabs := (0,7,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RL (1,0)) (RL (3,6))) (RN (RL (5,6)) (RL (3,7)))) (RN (RN (RL (2,0)) (RL (5,7))) (RL (4,0)))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D0 : BTree StP := BL []
theorem s8_I0 : LevelNT true s8_T 0 s8_D0 := levelEmpty
noncomputable def s8_G1x0:=[([w89,w3],[1,3]),([w0,w146],[1,3,2])]
noncomputable def s8_D1:=(BL s8_G1x0)
theorem s8_C1x0 : K true s8_T s8_t 0 s8_D0 s8_G1x0 = true := rfl
theorem s8_I1 : LevelNT true s8_T 1 s8_D1 := (LL s8_B s8_W s8_I0 s8_C1x0)
noncomputable def s8_G2x0:=[([w8,w0,w3],[2,3,1,5,0]),([w0,w3,w39],[2,3,4]),([w0,w7,w3],[4,5,2]),([w41,w0,w3],[4,5,3,1,0])]
noncomputable def s8_D2:=(BL s8_G2x0)
set_option maxHeartbeats 0 in theorem s8_C2x0 : K true s8_T s8_t 1 s8_D1 s8_G2x0 = true := rfl
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := (LL s8_B s8_W s8_I1 s8_C2x0)
noncomputable def s8_G3x0:=[([w1,w0,w3],[1,2,6,4,7,0])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
theorem s8_L : LowN true s8_R s8_T 4 := lowSearchT s8_B s8_I3 63 (rfl)
def s9_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  intro s hs; cases hs
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,4,s9_C.map (mkCut true s9_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0:=[([w1,w0,w3],[1,2,4,3])]
noncomputable def s9_D2:=(BL s9_G2x0)
theorem s9_C2x0 : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_C2x0)
theorem s9_L : LowN true s9_R s9_T 3 := lowSearchT s9_B s9_I2 63 (rfl)
def s10_T : Nat := 0x25e025e025e025e025e025e025e025e
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[1,0,2]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s10_B s8_B s8_L rfl,mkSlice (w:=0) s10_B s4_B s4_L rfl,mkSlice (w:=0) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (0,[]))) (RN (RL (1,[])) (RL (0,[(1,0,2)]))))
def s10_t : Tabs := (4,16,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (2,0)) (RL (1,0))) (RN (RL (4,0)) (RL (9,8)))) (RN (RN (RL (3,11)) (RL (9,5))) (RN (RL (1,5)) (RL (9,13))))) (RN (RN (RN (RL (9,11)) (RL (6,5))) (RN (RL (4,5)) (RL (6,10)))) (RN (RN (RL (2,10)) (RL (4,8))) (RN (RL (3,5)) (RL (4,12)))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0:=[([w8,w1,w18,w5],[2,1,4,3,17]),([w242,w1,w3,w18],[9,10,15,17,18,19])]
noncomputable def s10_D3:=(BL s10_G3x0)
theorem s10_C3x0 : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_C3x0)
noncomputable def s10_G4x0:=[([w1,w3,w18,w5],[10,13,4,8,1,2,3,17,14,18,20,0]),([w8,w1,w0,w3,w5],[2,4,1,3,5,7,6,12,17,0]),([w1,w0,w3,w39,w5],[1,3,2,4,7,6,8,5,11,17])]
noncomputable def s10_D4:=(BL s10_G4x0)
set_option maxHeartbeats 0 in theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
noncomputable def s10_G5x0:=[([w1,w0,w3,w5],[9,1,5,4,18,19,6,2,7,3,16,8,17,0])]
noncomputable def s10_D5:=(BL s10_G5x0)
theorem s10_C5x0 : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_C5x0)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 5 (rfl)
def s11_T : Nat := 0x3880388038803880388038803880388
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s11_B s4_B s4_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s11_t : Tabs := (1,0,s11_C.map (mkCut true s11_Z),RE,RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0:=[([w1,w0,w3,w5],[1])]
noncomputable def s11_D4:=(BL s11_G4x0)
theorem s11_C4x0 : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := rfl
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_C4x0)
theorem s11_L : LowN true s11_R s11_T 5 := lowSearchT s11_B s11_I4 5 (rfl)
def s12_T : Nat := 0xe9392000e9392000e9392000e9392
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,8,[0,1,4,2]),(0xffff0000ffff0000ffff0000ffff,7,[0,2,1,3]),(0xff000000ff000000ff000000ff,6,[0,2,1]),(0x5050505050505050505050505050505,5,[1,4,3]),(0x33333333333333333333333333333333,6,[0,3,2,4]),(0x550055005500550055005500550055,5,[1,4,2]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x88888888888888888888888888888888,4,[2,3,4]),(0x3333000033330000333300003333,4,[3,0,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc,4,[0,4,2]),(0x330033003300330033003300330033,4,[0,4,2]),(0xf000f000f000f000f000f000f000f,3,[4,0,1]),(0x3030303030303030303030303030303,3,[0,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s12_B s6_B s6_L rfl,mkSlice (w:=0) s12_B s7_B s7_L rfl,mkSlice (w:=0) s12_B s1_B s1_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=0) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s2_B s2_L rfl,mkSlice (w:=2) s12_B s11_B s11_L rfl,mkSlice (w:=3) s12_B s4_B s4_L rfl,mkSlice (w:=0) s12_B s8_B s8_L rfl,mkSlice (w:=2) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s4_B s4_L rfl,mkSlice (w:=0) s12_B s5_B s5_L rfl,mkSlice (w:=0) s12_B s9_B s9_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (1,[(2,0,1),(1,4,2)]))) (RL (1,[(1,1,3),(0,0,4)]))) (RN (RL (1,[(0,0,1),(1,1,3),(1,0,5)])) (RL (0,[(3,0,3),(1,4,2),(2,0,3)])))) (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(1,2,3),(1,1,4)]))) (RN (RL (2,[(2,1,2),(1,1,2)])) (RL (0,[(3,0,1),(1,4,2),(1,2,3)]))))) (RN (RN (RN (RL (2,[(3,1,2),(1,3,0)])) (RL (1,[(2,0,1),(1,1,3),(0,5,0)]))) (RN (RL (1,[(1,2,3),(1,4,1),(3,1,4),(2,0,6)])) (RL (0,[(1,0,3),(3,0,3)])))) (RN (RN (RL (1,[(1,0,2)])) (RL (0,[(1,0,2),(1,0,1)]))) (RN (RL (0,[(1,0,1)])) (RL (0,[(1,1,3),(2,4,0),(1,2,5)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (0,[(2,1,3),(3,0,3)]))) (RL (3,[(2,1,2)]))) (RN (RL (2,[(0,0,1),(1,0,1),(2,4,2)])) (RL (0,[(1,2,3),(0,1,3)])))) (RN (RN (RL (3,[(3,0,1)])) (RL (0,[(1,1,2),(2,4,0),(1,3,5)]))) (RN (RL (1,[(1,1,3),(2,4,2),(1,2,4)])) (RL (0,[(1,0,1),(1,2,3),(0,4,5)]))))) (RN (RN (RN (RL (1,[(1,1,3),(1,2,4)])) (RL (1,[(3,0,1),(2,0,1)]))) (RN (RL (1,[(3,0,2),(1,1,3)])) (RL (0,[(2,1,2),(1,1,3),(1,0,2),(0,6,3)])))) (RN (RN (RL (4,[(2,0,2)])) (RL (0,[(3,1,3),(1,4,2),(2,1,3)]))) (RN (RL (0,[(1,1,3),(3,0,3)])) (RL (0,[(1,1,2),(1,0,1),(1,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (1,[(1,0,1)]))) (RL (0,[(2,1,3),(1,4,0)]))) (RN (RL (1,[(1,0,2),(0,0,1),(1,1,3)])) (RL (1,[(1,2,3),(2,0,4)])))) (RN (RN (RL (1,[(1,1,3),(2,0,1)])) (RL (0,[(1,0,1),(2,1,2),(3,2,3),(2,6,0)]))) (RN (RL (1,[(0,0,1),(1,4,3)])) (RL (0,[(0,0,3),(1,4,2),(2,1,2),(1,0,1)]))))) (RN (RN (RN (RL (3,[(1,0,2)])) (RL (4,[(0,0,2),(1,4,3),(1,1,2)]))) (RN (RL (2,[(0,1,2),(3,1,2)])) (RL (0,[(1,1,2),(3,0,3)])))) (RN (RN (RL (2,[(3,1,2)])) (RL (0,[(2,1,3),(1,4,2)]))) (RN (RL (1,[(1,1,3),(2,4,2),(0,0,1)])) (RL (0,[(1,0,2),(1,3,4)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (1,[(3,0,1),(1,4,3),(1,2,5)]))) (RN (RL (0,[(1,1,2),(2,1,3),(1,5,0)])) (RL (0,[(2,1,2),(1,4,0)])))) (RN (RN (RL (2,[(1,0,1),(2,3,2)])) (RL (0,[(1,0,2),(1,0,1),(2,5,3)]))) (RN (RL (1,[(1,0,2),(1,1,3),(3,4,5)])) (RL (0,[(2,0,2),(1,0,1)]))))) (RN (RN (RN (RL (3,[(2,0,2)])) (RL (0,[(1,0,1),(3,0,3)]))) (RN (RL (0,[(1,2,3),(3,1,4)])) (RL (0,[(2,1,3),(1,4,0),(3,0,3)])))) (RN (RN (RL (0,[(1,0,1),(0,1,3),(2,5,0)])) (RL (0,[(2,1,3),(2,0,3)]))) (RN (RL (0,[(2,1,2),(1,0,1)])) (RL (0,[(1,0,2),(2,1,3)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (2,[(0,0,2),(2,3,1)]))) (RL (1,[(1,1,2),(1,1,3),(2,5,2)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(2,1,2),(1,0,1),(2,5,3),(3,0,3)])))) (RN (RN (RL (2,[(3,0,1)])) (RL (2,[(3,1,2),(3,3,0)]))) (RN (RL (9,[(3,0,2)])) (RL (0,[(2,1,2),(1,0,1),(1,5,3),(1,0,2),(0,7,3)]))))) (RN (RN (RN (RL (4,[(2,0,2),(1,1,2)])) (RL (1,[(1,1,3),(2,4,2),(1,0,5)]))) (RN (RL (0,[(1,2,3),(1,4,0)])) (RL (1,[(1,2,3),(0,0,1)])))) (RN (RN (RL (2,[(2,0,1),(2,1,2)])) (RL (0,[(1,2,3),(1,1,3),(2,5,2)]))) (RN (RL (0,[(3,2,3),(2,4,0)])) (RL (0,[(0,1,3),(1,4,2)])))))) (RN (RN (RN (RN (RL (3,[(2,0,1)])) (RL (0,[(1,1,2),(2,4,3)]))) (RN (RL (1,[(2,0,1)])) (RL (0,[(2,1,2),(1,4,3)])))) (RN (RN (RL (1,[(1,1,2),(1,1,3)])) (RL (4,[(3,0,2)]))) (RN (RL (0,[(1,2,3),(2,1,3)])) (RL (0,[(1,2,3),(1,0,1)]))))) (RN (RN (RN (RL (3,[(3,1,2)])) (RL (0,[(2,1,2),(1,0,1),(2,5,3),(3,2,3),(2,7,0)]))) (RN (RL (3,[(1,1,2),(2,3,0)])) (RL (0,[(1,0,1),(2,1,2),(1,0,2),(0,6,3)])))) (RN (RN (RL (0,[(1,0,1),(2,4,3)])) (RL (0,[(1,0,1),(0,3,4),(3,0,3)]))) (RN (RL (0,[(0,0,3),(2,1,2),(1,0,1)])) (RL (0,[(1,0,1),(0,0,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (1,[(1,1,3),(2,0,2)]))) (RL (0,[(1,1,2),(2,1,3)]))) (RN (RL (6,[(0,0,1)])) (RL (0,[(1,2,3),(0,0,3)])))) (RN (RN (RL (7,[(3,1,2)])) (RL (1,[(2,0,2)]))) (RN (RL (1,[(2,0,1),(1,1,3),(3,0,5)])) (RL (0,[(1,0,2),(2,0,1)]))))) (RN (RN (RN (RL (2,[(1,1,2),(1,3,0)])) (RL (1,[(1,0,2),(1,3,4)]))) (RN (RL (2,[(1,1,2)])) (RL (0,[(0,0,3),(1,4,2),(1,0,1)])))) (RN (RN (RL (1,[(1,2,3),(1,4,1)])) (RL (0,[(1,2,3),(0,4,1),(1,1,4),(3,5,6)]))) (RN (RL (1,[(1,0,2),(0,0,1),(1,1,3),(1,4,6),(3,5,7)])) (RL (0,[(1,0,2),(1,1,3)])))))) (RN (RN (RN (RN (RL (8,[(1,0,2)])) (RL (0,[(2,0,3),(2,1,2),(1,5,3)]))) (RN (RL (3,[(2,0,1),(3,3,2)])) (RL (0,[(1,1,3),(2,4,2),(3,0,3)])))) (RN (RN (RL (0,[(0,0,3),(1,0,1),(2,5,3)])) (RL (0,[(1,0,2),(1,0,1),(1,5,3)]))) (RN (RL (0,[(1,0,1),(2,4,3),(3,2,3),(2,6,0)])) (RL (0,[(1,1,2),(1,0,1)]))))) (RN (RN (RN (RL (1,[(1,0,2),(1,1,3),(1,4,5)])) (RL (1,[(0,0,1),(1,1,2)]))) (RN (RL (0,[(3,0,1),(1,4,3),(3,2,5)])) (RL (0,[(1,2,3),(3,0,1)])))) (RN (RN (RL (0,[(1,1,3),(2,4,2)])) (RL (0,[(1,0,3),(1,1,3)]))) (RN (RL (0,[(2,1,2),(1,0,1),(2,5,3)])) (RL (1,[(2,0,2),(1,0,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(1,1,2),(3,3,0)]))) (RL (0,[(1,1,3),(2,1,2)]))) (RN (RL (0,[(1,1,3),(2,4,2),(3,3,5)])) (RL (1,[(1,2,3),(2,4,1)])))) (RN (RN (RL (2,[(1,0,2),(2,3,1)])) (RL (0,[(2,1,2),(3,2,3),(2,5,0)]))) (RN (RL (0,[(3,0,1),(1,4,3)])) (RL (0,[(3,0,1),(1,4,2),(2,2,3)]))))) (RN (RN (RN (RL (5,[])) (RL (1,[(2,1,2)]))) (RN (RL (2,[(1,0,2),(2,3,1),(3,0,1)])) (RL (0,[(2,1,2),(3,0,3)])))) (RN (RN (RL (1,[(0,0,1),(1,2,3),(1,5,1)])) (RL (0,[(2,1,3),(1,4,2),(1,2,3)]))) (RN (RL (0,[(1,0,1),(2,4,3),(1,0,5)])) (RL (0,[(1,1,3),(2,4,0)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (4,[(1,0,2)]))) (RN (RL (1,[(1,2,3),(1,4,1),(2,0,1)])) (RL (0,[(0,0,1)])))) (RN (RN (RL (3,[(3,0,2)])) (RL (0,[(3,1,3),(1,4,2)]))) (RN (RL (0,[(3,1,3)])) (RL (1,[(1,0,2),(0,4,1)]))))) (RN (RN (RN (RL (3,[(1,1,2)])) (RL (0,[(1,0,1),(0,0,3),(2,4,5)]))) (RN (RL (1,[(1,1,3),(2,4,0),(1,2,5)])) (RL (0,[(2,1,2),(1,0,3),(1,0,2),(0,6,3)])))) (RN (RN (RL (1,[(0,0,1),(1,1,3)])) (RL (0,[(1,0,1),(2,1,2),(3,0,3)]))) (RN (RL (1,[(1,2,3),(1,4,1),(3,0,5)])) (RL (0,[(1,2,3),(1,0,1),(0,5,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (0,[(1,0,3)]))) (RL (0,[(2,1,3)]))) (RN (RL (1,[(1,1,3),(2,1,2)])) (RL (1,[(1,1,2),(1,3,4)])))) (RN (RN (RL (3,[(0,0,1)])) (RL (0,[(1,0,1),(2,4,2)]))) (RN (RL (5,[(1,0,1)])) (RL (1,[(3,0,2),(1,4,1),(1,1,3)]))))) (RN (RN (RN (RL (4,[(1,1,2),(3,3,4)])) (RL (0,[(3,0,1),(1,4,2)]))) (RN (RL (2,[(3,0,2),(2,3,1)])) (RL (0,[(1,0,1),(1,4,3)])))) (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(2,1,2),(2,1,3),(1,5,0)]))) (RN (RL (5,[(3,1,2)])) (RL (3,[(0,1,2)])))))) (RN (RN (RN (RN (RL (4,[(1,1,2)])) (RL (1,[(2,0,1),(1,2,3),(1,5,1),(3,0,6)]))) (RN (RL (1,[(0,0,1)])) (RL (0,[(2,0,1)])))) (RN (RN (RL (1,[(1,1,3),(3,2,4)])) (RL (0,[(0,0,1),(1,4,2)]))) (RN (RL (1,[(1,1,3),(1,0,2),(0,5,1)])) (RL (0,[(1,1,2),(1,0,1),(2,5,3)]))))) (RN (RN (RN (RL (0,[])) (RL (1,[(1,2,3),(1,4,0)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(3,0,1),(1,2,3),(3,4,5)])))) (RN (RN (RL (1,[(1,0,2),(1,1,3)])) (RL (3,[(2,0,2),(3,0,2)]))) (RN (RL (2,[(1,0,2),(3,0,2),(3,4,1)])) (RL (0,[(3,0,3),(2,1,2),(1,4,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,3),(2,1,2)]))) (RL (0,[(0,0,3),(1,1,2),(1,0,1)]))) (RN (RL (0,[(1,2,3),(1,1,3)])) (RL (1,[(1,1,3),(1,0,1)])))) (RN (RN (RL (6,[(0,0,1),(1,1,2)])) (RL (0,[(1,2,3),(3,4,1),(3,1,4)]))) (RN (RL (3,[(0,0,2),(1,3,1)])) (RL (0,[(3,0,1)]))))) (RN (RN (RN (RL (1,[])) (RL (0,[(2,1,3),(1,4,0),(1,3,5)]))) (RN (RL (1,[(1,0,2),(2,4,1),(1,1,3)])) (RL (0,[(0,0,3),(2,1,2),(1,5,3)])))) (RN (RN (RL (1,[(1,0,2),(0,0,1)])) (RL (0,[(1,2,3),(0,4,1),(1,1,4)]))) (RN (RL (4,[(0,0,2),(1,1,2)])) (RL (0,[(0,1,3)])))))) (RN (RN (RN (RN (RL (3,[(1,0,1)])) (RL (0,[(1,1,2),(1,0,1),(2,5,3),(3,0,3)]))) (RN (RL (1,[(1,0,2),(0,0,1),(1,1,3),(1,4,6)])) (RL (2,[(1,0,1),(0,3,2)])))) (RN (RN (RL (1,[(1,1,2)])) (RL (1,[(2,1,2),(1,4,3)]))) (RN (RL (0,[(1,0,1),(1,4,3),(3,2,5)])) (RL (1,[(2,0,2),(1,4,1)]))))) (RN (RN (RN (RL (3,[(1,0,2),(2,3,1)])) (RL (0,[(3,0,1),(1,4,3),(1,1,2)]))) (RN (RL (1,[(0,0,1),(1,1,3),(1,0,5),(3,4,6)])) (RL (0,[(1,1,2),(1,4,0)])))) (RN (RN (RL (1,[(1,1,3),(1,0,4)])) (RL (0,[(1,2,3),(2,4,0),(2,0,4)]))) (RN (RL (4,[(0,0,2)])) (RL (0,[(1,0,2),(2,1,3),(2,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[(1,0,1)])) (RL (1,[(0,0,1),(1,1,3),(2,5,2),(1,0,6)]))) (RL (0,[(1,0,1),(1,1,2),(3,0,3)]))) (RN (RL (4,[(2,0,3),(1,4,1)])) (RL (0,[(1,2,3),(3,1,3)])))) (RN (RN (RL (4,[(1,1,2),(1,2,3)])) (RL (0,[(1,1,2),(2,4,0)]))) (RN (RL (2,[(1,0,1),(3,0,1)])) (RL (0,[(2,0,1),(1,4,2)]))))) (RN (RN (RN (RL (2,[(1,0,2),(3,0,1)])) (RL (4,[(0,0,2),(1,4,3)]))) (RN (RL (0,[(1,0,1),(1,4,3),(3,0,3)])) (RL (0,[(2,1,2),(1,0,2),(0,5,3)])))) (RN (RN (RL (1,[(1,0,2),(2,4,1)])) (RL (1,[(1,2,3),(2,1,4)]))) (RN (RL (0,[(1,0,1),(3,2,3),(2,5,0)])) (RL (1,[(1,1,3),(1,4,0),(0,0,4)])))))) (RN (RN (RN (RN (RL (3,[(2,0,1),(1,3,2)])) (RL (1,[(1,0,1),(2,4,2)]))) (RN (RL (1,[(1,2,3),(1,4,1),(3,1,4)])) (RL (0,[(1,0,1),(1,4,3),(1,0,2),(0,6,3)])))) (RN (RN (RL (1,[(0,0,1),(1,1,3),(2,0,2)])) (RL (0,[(1,2,3),(0,1,4)]))) (RN (RL (0,[(1,0,1),(2,4,3),(3,0,3)])) (RL (0,[(2,1,2),(1,1,3),(2,5,0)]))))) (RN (RN (RN (RL (10,[(3,1,2)])) (RL (0,[(3,1,3),(2,1,3)]))) (RN (RL (0,[(3,0,1),(1,4,3),(1,2,5)])) (RL (0,[(1,1,2),(3,0,1)])))) (RN (RN (RL (5,[(2,0,1)])) (RL (0,[(0,1,3),(2,0,3)]))) (RN (RL (0,[(2,1,2),(1,0,1),(1,5,3)])) (RL (1,[(1,1,2),(2,0,1)]))))))))))
def s12_t : Tabs := (265,76,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RN (RL (7,6)) (RL (1,5))) (RL (1,25))) (RN (RL (7,5)) (RL (17,0)))) (RN (RN (RN (RL (19,3)) (RL (15,29))) (RL (8,16))) (RN (RL (15,31)) (RL (18,14))))) (RN (RN (RN (RN (RL (1,3)) (RL (8,14))) (RL (15,14))) (RN (RL (7,11)) (RL (8,11)))) (RN (RN (RL (8,0)) (RL (8,6))) (RN (RL (9,10)) (RL (9,21)))))) (RN (RN (RN (RN (RN (RL (19,27)) (RL (12,6))) (RL (1,11))) (RN (RL (18,22)) (RL (12,16)))) (RN (RN (RN (RL (4,0)) (RL (12,14))) (RL (12,10))) (RN (RL (9,13)) (RL (17,27))))) (RN (RN (RN (RN (RL (18,16)) (RL (9,3))) (RL (9,0))) (RN (RL (17,25)) (RL (4,2)))) (RN (RN (RL (7,3)) (RL (7,13))) (RN (RL (19,22)) (RL (15,11))))))) (RN (RN (RN (RN (RN (RN (RL (4,6)) (RL (18,0))) (RL (8,13))) (RN (RL (15,23)) (RL (17,20)))) (RN (RN (RN (RL (9,5)) (RL (19,16))) (RL (7,2))) (RN (RL (7,22)) (RL (1,21))))) (RN (RN (RN (RN (RL (17,16)) (RL (8,2))) (RL (9,11))) (RN (RL (7,21)) (RL (12,22)))) (RN (RN (RL (12,13)) (RL (15,27))) (RN (RL (8,24)) (RL (17,2)))))) (RN (RN (RN (RN (RN (RL (4,20)) (RL (7,31))) (RL (1,2))) (RN (RL (8,10)) (RL (18,23)))) (RN (RN (RN (RL (17,21)) (RL (8,22))) (RL (19,26))) (RN (RL (18,24)) (RL (17,24))))) (RN (RN (RN (RN (RL (1,0)) (RL (19,11))) (RL (17,13))) (RN (RL (18,2)) (RL (15,30)))) (RN (RN (RL (9,25)) (RL (4,5))) (RN (RL (18,26)) (RL (1,16)))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w10,w27,w0,w14],[5,9,14,2,40]),([w263,w0,w19,w2],[2,7,1,6,9,4,80]),([w181,w1,w4,w2],[1,2,7,6,9,8,3,11]),([w11,w10,w27,w9],[5,2,1,14,11,12,152,231]),([w180,w1,w4,w2],[8,2,3,11,6,79,78]),([w87,w0,w77,w2],[8,3,11,9,4,1]),([w11,w27,w4,w14],[5,1,2,8,14,3,6,11,231]),([w11,w136,w4,w2],[8,3,1,6,2,5,9,195]),([w0,w145,w4,w14],[8,5,1,2,9,14,3,11]),([w11,w4,w78,w14],[1,5,2,14,11,15,6,149,303]),([w0,w4,w150,w14],[7,3,14,24,12,2,79,77])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w1,w0,w4,w221,w6],[2,5,1,24,10,6,3,13]),([w70,w1,w0,w48,w2],[1,2,16,6,15,7,5,4,11,12,152]),([w10,w20,w0,w4,w6],[1,8,2,5,10,9,82]),([w162,w1,w0,w4,w6],[1,8,7,20,3,78,15,81,79,83]),([w104,w108,w0,w4,w2],[3,2,10,6,5,11,1,9,4,105,84]),([w73,w12,w0,w4,w2],[2,3,10,6,5,11,1,9,4,158,84]),([w10,w28,w0,w4,w6],[1,8,2,5,10,9,82]),([w10,w64,w0,w4,w6],[1,8,2,5,10,9,82])]
noncomputable def s12_G4x1:=[([w26,w1,w0,w48,w2],[1,2,6,7,15,11,3,5,16,152,106]),([w13,w1,w0,w4,w14],[18,8,2,3,7,6,77,29,19,126]),([w20,w0,w4,w2,w49],[2,1,6,11,3,5,9,16,4]),([w12,w1,w0,w48,w2],[1,15,2,11,16,5,4,80,6,22]),([w70,w1,w0,w59,w2],[1,15,2,11,6,13,7,3,12]),([w157,w1,w0,w4,w2],[8,2,3,7,6,1,9,29,19,40,18,83,78]),([w139,w1,w4,w2,w21],[15,8,11,9,6,5,79,22,81,83]),([w189,w1,w0,w19,w2],[8,2,4,7,18,12,1,29,52,40,83,77]),([w26,w10,w1,w0,w4],[10,1,5,2,6,85,8,11]),([w28,w0,w4,w2,w317],[2,1,6,11,3,5,9,16,4]),([w108,w194,w0,w68,w2],[5,11,3,9,30,2,77])]
noncomputable def s12_G4x2:=[([w87,w0,w75,w4,w2],[8,9,1,16,5,29,6,3]),([w105,w109,w1,w4,w2],[1,6,3,5,7,11,2,15,18,10,0]),([w135,w1,w4,w2,w29],[5,6,1,3,2,7,9,16,15,10,4]),([w13,w140,w0,w4,w2],[1,6,2,7,3,157,4]),([w11,w10,w9,w7,w4],[5,4,29,8,1,10,2,16,11,14,12,3,241,0]),([w11,w27,w9,w4,w2],[5,4,2,1,8,14,9,3,6,11,258,271,0]),([w13,w9,w1,w0,w19],[2,18,4,8,19,15,1,10,12,29,7,78,80]),([w13,w8,w1,w0,w19],[2,15,1,7,16,4,19,8,10,14,80,78]),([w13,w138,w0,w4,w2],[1,6,2,7,3,157,9])]
noncomputable def s12_G4x3:=[([w166,w1,w0,w4,w6],[1,8,10,9,5,2,79,78]),([w11,w190,w1,w4,w2],[7,8,19,2,4,5,29,9,6,40,81,78,85,80]),([w1,w116,w4,w2,w126],[1,11,3,5,7,6,8,4,79,0]),([w11,w7,w4,w14],[3,4,1,11,5,22,8,6,2,225,114,295,241,0]),([w11,w0,w4,w22,w14],[14,26,7,3,8,1,2,12,11,6,78,294,0]),([w0,w4,w22,w2,w225],[5,6,3,7,14,9,2,1,19,4,64,26,77])]
noncomputable def s12_G4x4:=[([w12,w0,w4,w2,w72],[8,5,3,2,6,4,10,51,1,84,77]),([w8,w86,w1,w4,w2],[9,5,4,7,10,1,78,80,79]),([w86,w1,w4,w2,w6],[5,1,2,6,4,10,78,7,8]),([w85,w1,w4,w2,w6],[5,8,3,7,6,82,2,1,79]),([w1,w0,w4,w29,w81],[14,11,3,5,6,18,9,1,2,83]),([w8,w1,w53,w15,w2],[9,4,5,7,3,2,79]),([w10,w0,w7,w4,w14],[1,5,8,29,9,26,11,2,10,3,14,0]),([w50,w0,w4,w2,w72],[8,2,3,42,7,6,5,78]),([w10,w27,w1,w0,w6],[1,2,5,10,24,40,13,26,3,78]),([w50,w0,w4,w2,w17],[8,2,1,7,6,5,78,4,42])]
noncomputable def s12_G4x5:=[([w10,w1,w0,w76,w4],[8,1,5,9,20,85,11,2]),([w56,w50,w0,w4,w2],[6,1,7,2,3,168,9]),([w181,w1,w3,w5,w2],[20,36,3,9,14,11,7,12,6,13,0]),([w20,w0,w3,w48,w2],[2,1,6,4,5,16,22,11,80,82])]
noncomputable def s12_G4x6:=[([w27,w0,w4,w2,w14],[5,8,11,6,2,1,26,3,14,9,187,0]),([w12,w0,w71,w4,w2],[8,5,9,16,10,2,6,1,14,80]),([w183,w1,w0,w4,w6],[1,8,10,9,5,2,78,79]),([w167,w9,w0,w4,w2],[9,2,4,5,1,14,52,26,83,80]),([w1,w0,w311,w2,w29],[2,1,6,7,3,11,4]),([w86,w1,w3,w4,w151],[8,5,9,2,4,1,7,81]),([w28,w0,w3,w48,w2],[2,1,6,4,5,16,22,11,80,82]),([w10,w0,w204,w4,w6],[2,5,1,8,10,9,82]),([w85,w1,w3,w4,w2],[5,1,6,4,2,79,12,3,82]),([w254,w1,w3,w4,w2],[5,8,4,2,1,16,7,12,41,3])]
noncomputable def s12_G4x7:=[([w25,w87,w0,w4,w2],[3,6,1,5,11,14,9,4,112,0]),([w9,w0,w7,w48,w2],[4,5,11,3,1,16,10,14,12,26,2,22]),([w12,w136,w0,w4,w2],[2,4,9,5,1,31,8,112,26,77]),([w1,w0,w53,w14],[5,3,11,8,4,15,7,6,78,79]),([w27,w9,w0,w2,w17],[5,8,3,1,2,4,12,14,26,22,9,158]),([w12,w0,w206,w4,w2],[5,11,9,26,2,1,8,6,16,80,77,187]),([w156,w50,w0,w4,w2],[7,2,3,6,18,9,19,26,24,85,78,77]),([w28,w0,w4,w2,w29],[2,1,6,3,11,5,9,16,4]),([w104,w8,w0,w4,w2],[2,11,10,6,5,7,3,1,9,77]),([w13,w140,w0,w4,w15],[1,8,24,2,3,28,7,12,83,239])]
noncomputable def s12_G4x8:=[([w270,w28,w0,w4,w2],[5,11,3,9,4,2,77]),([w26,w1,w0,w4,w49],[1,2,5,11,3,9,6,24,16,106]),([w0,w7,w4,w2,w223],[3,11,5,14,6,7,9,16,1,4,77]),([w25,w1,w0,w4,w49],[6,1,7,17,3,16,4,9,11,106]),([w8,w0,w4,w2,w224],[8,5,3,7,6,2,10,51,4,1,9,77]),([w11,w10,w12,w1,w4],[5,2,10,1,4,16,3,11,8,44,85])]
noncomputable def s12_G4x9:=[([w82,w1,w0,w3,w48],[6,1,7,2,16,4,12,96]),([w1,w203,w4,w2,w29],[1,6,5,11,3,7,4,83,81]),([w11,w10,w27,w1,w3],[5,2,1,13,10,16,11,3,8,12,107,0]),([w13,w1,w0,w4,w222],[8,2,9,7,1,3,6,83,15,81]),([w13,w1,w0,w4,w219],[8,10,1,2,3,104,28,79,78]),([w189,w1,w0,w4,w2],[8,18,2,12,7,1,9,29,52,6,40,77,83,85]),([w10,w9,w1,w0,w19],[2,8,16,7,17,10,15,4,11,1,12,3,19]),([w10,w8,w1,w0,w19],[2,16,3,4,38,19,7,11,8]),([w30,w1,w4,w80,w6],[8,5,14,3,2,7,82,6,79,81])]
noncomputable def s12_G4x10:=[([w259,w50,w0,w4,w2],[4,9,8,7,17,2,36,80,11,6,81,78,77]),([w23,w50,w0,w4,w2],[4,1,9,6,78,2,77,112,80]),([w26,w1,w0,w77,w2],[1,7,5,3,11,6,15,8,9,92]),([w82,w1,w0,w4,w6],[1,2,4,5,10,6,107,7,15,104]),([w11,w50,w0,w4,w2],[1,6,42,50,2,9,7,4,54])]
noncomputable def s12_G4x11:=[([w262,w0,w7,w3,w2],[1,31,11,4,16,5,14,8,3,20,22,86]),([w136,w0,w4,w2],[17,1,6,18,3,9,5,4,112,195,97,0]),([w12,w1,w0,w77,w2],[1,15,3,11,9,4,10,8,36,5]),([w83,w0,w4,w2,w14],[3,8,7,6,12,149,2,14,9,81]),([w114,w0,w4,w2,w14],[7,8,3,5,6,78,12,18,15,77]),([w154,w0,w7,w4,w2],[3,11,5,4,10,8,9,7,22,6,14,77,202]),([w25,w0,w7,w4,w14],[3,1,4,11,26,5,8,40,87]),([w1,w0,w310,w2,w14],[5,3,11,7,8,6,79]),([w56,w1,w0,w3,w19],[6,1,2,7,4,15,12,79,80,82])]
noncomputable def s12_G4x12:=[([w56,w40,w0,w4,w6],[8,2,4,5,3,1,7,6,24,49,15]),([w13,w86,w1,w3,w4],[7,8,14,83,81,78,85]),([w247,w0,w4,w2],[7,2,19,26,6,9,23,16,42,77,81]),([w13,w138,w0,w4],[8,1,18,7,17,3,9,12,108,157]),([w230,w82,w1,w0,w4],[1,5,3,7,6,10,2,4,11,104,107]),([w1,w117,w4,w2,w127],[8,3,11,6,17,7,79,0]),([w195,w20,w0,w4,w2],[11,3,5,18,4,2,1,10,77]),([w13,w140,w0,w4],[8,1,18,7,17,3,24,19,108,157]),([w271,w28,w0,w4,w2],[17,11,3,18,4,2,1]),([w11,w1,w4,w15,w14],[8,22,3,2,7,6,5,19,15,124,79,78,293,0]),([w1,w0,w4,w69,w14],[8,5,3,7,6,78,19,12,11,15])]
noncomputable def s12_G4x13:=[([w9,w0,w19,w22,w2],[2,4,7,8,1,14,12,42,26,6,80,77,78]),([w13,w1,w0,w4,w29],[1,6,9,7,2,3,10,16,15,77]),([w8,w186,w0,w19,w2],[2,4,7,8,15,16,9,77,80,0]),([w268,w1,w0,w4,w2],[6,2,15,9,11,8,7,29,12,85,79]),([w139,w0,w4,w22,w2],[1,9,2,4,8,78,11,6,175]),([w23,w83,w9,w4,w2],[4,9,2,14,5,175,26,78,80]),([w11,w9,w4,w78,w2],[4,2,1,5,14,9,15,11,3,6,149,152,0]),([w13,w1,w3,w53,w15],[8,1,2,3,15,5,108,78])]
noncomputable def s12_G4x14:=[([w103,w84,w1,w4,w2],[8,3,6,10,7,11,2,5,9,0]),([w56,w0,w4,w22,w14],[7,2,1,24,26,8,19,78]),([w11,w84,w1,w4,w14],[8,3,5,6,11,2,12,22,79,81]),([w9,w0,w124,w19,w2],[4,20,7,11,1,6,48,12,56,8,80,83]),([w172,w1,w0,w19,w2],[15,16,2,1,11,4,7,79,14,80]),([w156,w0,w4,w22,w2],[2,7,3,26,24,14,8,9,19,78]),([w9,w0,w19,w218,w2],[2,4,7,1,14,12,26,9,8,6,77,80,0])]
noncomputable def s12_G4x15:=[([w0,w120,w4,w2,w14],[3,11,7,5,8,6,79]),([w1,w0,w4,w79,w14],[2,8,3,11,6,7,79,29]),([w50,w266,w0,w4,w2],[9,52,18,2,8,74,80,7,5,4,81]),([w157,w13,w1,w0,w4],[8,7,2,3,18,104,1,15,40,29,126]),([w55,w30,w1,w4,w6],[1,20,3,8,2,7,5,14,79,81,82]),([w13,w1,w3,w4,w220],[8,14,5,20,7,2,83,81])]
noncomputable def s12_G4x16:=[([w26,w20,w0,w4,w2],[2,3,5,11,4,8,15,9,1,6,22,153]),([w70,w20,w0,w3,w2],[1,2,4,5,6,3,8,15,11,22,12,82]),([w27,w9,w4,w2,w21],[9,22,2,5,3,1,14,4,153,216]),([w10,w27,w9,w0,w2],[2,1,5,9,11,4,12,3,14,152,187,0]),([w26,w64,w0,w4,w2],[2,3,5,11,1,6,7,15,9,77,93]),([w9,w0,w4,w150,w2],[4,7,24,14,1,50,15,2,79,80,77,0]),([w50,w0,w4,w2,w225],[2,3,42,7,17,6,61,9,18,85]),([w229,w28,w0,w4,w2],[5,3,2,11,4,8,15,9,1,6,22,83])]
noncomputable def s12_G4x17:=[([w64,w0,w3,w67,w2],[2,1,11,3,6,7,12,5,15,82,77]),([w40,w0,w3,w67,w2],[5,6,14,2,12,27,7,8,3]),([w1,w0,w4,w2,w325],[2,8,15,11,6,9,79,29,3,81]),([w20,w0,w3,w67,w2],[2,1,11,4,5,3,6,8,22,15,12,82]),([w11,w8,w95,w4,w2],[3,8,1,7,5,2,6,9,10,218,0]),([w236,w13,w1,w0,w4],[8,1,7,2,3,10,15,16,9,77])]
noncomputable def s12_G4x18:=[([w82,w1,w0,w3,w19],[6,1,2,7,4,15,12,79,89,96]),([w9,w0,w145,w4,w2],[2,9,8,4,1,5,14,12,3,11,93,0]),([w11,w12,w32,w4,w2],[8,2,5,4,16,10,9,1,11,3,158,0]),([w160,w1,w0,w4,w6],[7,6,3,5,24,10,14,12,78,77]),([w0,w4,w78,w2,w14],[5,1,26,3,8,6,2,7,14,11,40,9,284,0]),([w70,w274,w0,w3,w2],[2,16,5,11,12,15,9,3,1,6,7,77]),([w180,w1,w3,w5,w2],[20,12,8,3,11,13,6,79,106,0]),([w28,w0,w4,w2,w14],[3,11,8,2,6,17,22,79]),([w1,w0,w4,w2,w323],[8,2,3,6,7,29,19,9,4,18,77,81]),([w20,w0,w3,w309,w2],[15,9,4,6,5,2,158,89,82,83,77]),([w9,w0,w7,w77,w2],[9,3,11,1,4,10,40,7,202,0]),([w8,w0,w4,w217,w2],[2,11,10,9,16,38,6,1,8,35,80])]
noncomputable def s12_D4:=(BN (BN (BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BN (BL s12_G4x2) (BL s12_G4x3))) (BN (BN (BL s12_G4x4) (BN (BN (BL s12_G4x5) (BL s12_G4x6)) (BL s12_G4x7))) (BN (BL s12_G4x8) (BL s12_G4x9)))) (BN (BN (BN (BN (BL s12_G4x10) (BL s12_G4x11)) (BL s12_G4x12)) (BL s12_G4x13)) (BN (BN (BL s12_G4x14) (BL s12_G4x15)) (BN (BN (BL s12_G4x16) (BL s12_G4x17)) (BL s12_G4x18)))))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x3 : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x4 : K true s12_T s12_t 3 s12_D3 s12_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x5 : K true s12_T s12_t 3 s12_D3 s12_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x6 : K true s12_T s12_t 3 s12_D3 s12_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x7 : K true s12_T s12_t 3 s12_D3 s12_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x8 : K true s12_T s12_t 3 s12_D3 s12_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x9 : K true s12_T s12_t 3 s12_D3 s12_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x10 : K true s12_T s12_t 3 s12_D3 s12_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x11 : K true s12_T s12_t 3 s12_D3 s12_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x12 : K true s12_T s12_t 3 s12_D3 s12_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x13 : K true s12_T s12_t 3 s12_D3 s12_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x14 : K true s12_T s12_t 3 s12_D3 s12_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x15 : K true s12_T s12_t 3 s12_D3 s12_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x16 : K true s12_T s12_t 3 s12_D3 s12_G4x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x17 : K true s12_T s12_t 3 s12_D3 s12_G4x17 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x18 : K true s12_T s12_t 3 s12_D3 s12_G4x18 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LN (LL s12_B s12_W s12_I3 s12_C4x2) (LL s12_B s12_W s12_I3 s12_C4x3))) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x4) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x5) (LL s12_B s12_W s12_I3 s12_C4x6)) (LL s12_B s12_W s12_I3 s12_C4x7))) (LN (LL s12_B s12_W s12_I3 s12_C4x8) (LL s12_B s12_W s12_I3 s12_C4x9)))) (LN (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x10) (LL s12_B s12_W s12_I3 s12_C4x11)) (LL s12_B s12_W s12_I3 s12_C4x12)) (LL s12_B s12_W s12_I3 s12_C4x13)) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x14) (LL s12_B s12_W s12_I3 s12_C4x15)) (LN (LN (LL s12_B s12_W s12_I3 s12_C4x16) (LL s12_B s12_W s12_I3 s12_C4x17)) (LL s12_B s12_W s12_I3 s12_C4x18)))))
noncomputable def s12_G5x0:=[([w25,w87,w0,w3,w5,w2],[3,6,1,5,31,13,14,11,48,9,4,77,147,0]),([w9,w0,w7,w59,w5,w2],[4,3,5,11,13,31,1,27,14,12,26,2,22,6,49,0]),([w10,w13,w1,w0,w3,w4],[8,1,7,2,10,108,99,104,85,98]),([w12,w0,w3,w206,w5,w2],[3,9,5,26,13,2,14,11,1,80,16,0]),([w11,w1,w0,w4,w14],[79,3,11,18,8,7,87,6,2,85,78,81,292,238,0]),([w1,w35,w18,w4,w2,w6],[1,6,21,4,7,78,5,8,20,3,22,2,28,79]),([w1,w47,w18,w4,w2,w6],[1,3,8,4,79,43,6,7,2,82,77,81]),([w55,w1,w0,w4,w6],[79,1,3,18,8,13,17,30,7,16,85,81,77,0]),([w13,w1,w0,w4,w6],[8,1,18,7,3,10,20,104,85,17,12,131,81,142]),([w1,w0,w3,w100,w2,w63],[2,3,13,12,1,6,20,27,7,8,11,30])]
noncomputable def s12_G5x1:=[([w20,w0,w3,w59,w5,w2],[2,1,3,6,4,30,5,13,22,11,10,15,83,77,0]),([w10,w23,w1,w0,w4,w6],[1,10,9,8,2,78,101,82,103,0]),([w40,w1,w0,w3,w100,w2],[2,32,27,16,4,20,8,1,80,29,34,7,12,79,82]),([w10,w16,w1,w0,w4,w6],[1,10,9,8,2,78,46,3,12,79,82,103,0]),([w1,w0,w4,w15,w2,w222],[1,6,9,3,16,83,81,7,15,93,0]),([w1,w0,w4,w219,w15,w2],[8,9,1,10,16,97,2,28,3,93,78,83,0])]
noncomputable def s12_G5x2:=[([w0,w7,w3,w5,w2,w223],[31,3,11,13,5,14,6,7,9,16,1,4,86,0]),([w1,w0,w3,w48,w2],[107,6,7,92,18,15,10,14,11,89,0]),([w1,w0,w7,w3,w48,w2],[16,15,1,5,4,80,82,36,14,2,10,22,11,92,0]),([w1,w0,w3,w37,w147,w2],[1,6,20,15,12,7,4,16,79,81,85]),([w20,w3,w4,w2,w21],[84,93,6,5,22,9,81,8,83]),([w1,w35,w4,w15,w2,w6],[1,8,4,10,2,5,7,78,6,3,22,20,82,0]),([w57,w28,w0,w4,w2],[1,6,2,5,9,30,13,3,10,79,93,4,0]),([w194,w0,w3,w68,w2],[79,1,9,10,30,6,5,2,13,12,93,80,0]),([w1,w0,w60,w4,w2,w91],[1,5,19,8,2,4,79,6,22,82,85]),([w56,w9,w0,w4,w22,w2],[7,2,1,24,3,141,9,14,15,19,6,0]),([w28,w3,w4,w2,w21],[84,93,6,5,9,22,81,8,83]),([w102,w13,w1,w0,w4,w15],[8,1,10,2,3,101,22,57,28,7,12,83,81,93,0])]
noncomputable def s12_G5x3:=[([w9,w0,w75,w7,w4,w2],[9,5,4,29,1,16,10,26,7,3,50,11,8,137,263,123,0])]
noncomputable def s12_G5x4:=[([w12,w1,w0,w3,w67,w2],[1,2,13,4,5,16,3,11,6,27,34,22,0]),([w25,w1,w0,w3,w67,w2],[6,7,11,5,3,1,27,13,12,16,17,100]),([w1,w0,w75,w3,w2,w17],[8,17,1,7,4,3,5,6,78,85,11,185]),([w1,w0,w3,w4,w2,w318],[8,17,7,10,6,1,4,78,85,81]),([w1,w196,w0,w4,w2,w6],[14,5,6,10,4,17,78,7,8,82]),([w1,w115,w0,w4,w2,w6],[14,5,3,8,4,17,82,20,6,22,79,85]),([w1,w0,w3,w147,w2],[115,92,38,12,15,7,1,8,217]),([w10,w1,w0,w3,w19],[8,1,7,17,4,10,16,24,18,3,21,108,91,101,0]),([w85,w1,w3,w5,w2,w42],[8,23,14,13,43,2,12,6,9,79,82]),([w30,w85,w1,w3,w5,w2],[8,3,4,14,12,23,82,6,45,79])]
noncomputable def s12_G5x5:=[([w164,w1,w0,w3,w210,w2],[6,1,7,2,12,15,13,16,89,106]),([w12,w1,w0,w4,w2,w17],[1,10,5,2,16,3,4,8,85,44,22,51,11,9,77,84]),([w26,w1,w0,w3,w61,w2],[1,5,6,7,11,13,12,3,15,16,17,148,92,78,0]),([w0,w7,w3,w4,w2,w72],[5,8,4,1,17,10,3,6,2,29,39,15,30,41,84,77,0]),([w82,w1,w0,w3,w4,w2],[1,6,2,7,10,3,107,9,15,110,104,0]),([w11,w9,w1,w4,w15,w2],[8,17,19,2,7,10,6,5,9,1,15,79,126,124,78,80,0]),([w1,w0,w3,w300,w2,w29],[14,11,5,6,3,19,20,9,94,7,4,0]),([w11,w8,w1,w4,w15,w2],[3,10,1,16,38,7,2,4,19,5,9,79,83,150,113,0]),([w8,w0,w4,w2,w72],[8,2,19,5,4,1,6,42,21,23,7,78,102,84,79])]
noncomputable def s12_G5x6:=[([w27,w0,w3,w4,w2,w33],[2,5,9,1,26,6,8,16,11,105,13,39,251]),([w11,w10,w1,w7,w3,w4],[5,1,17,7,4,16,10,3,36,2,8,44,12,82,0]),([w26,w1,w0,w3,w67,w2],[1,5,2,11,3,6,13,7,12,27,16,92,106,0]),([w1,w0,w289,w3,w4,w2],[8,16,1,5,17,4,13,3,22,11,77,85]),([w1,w0,w3,w4,w2,w326],[8,5,14,17,4,78,7,85,6,12]),([w161,w1,w0,w3,w209,w2],[14,7,11,5,15,6,1,81,12]),([w1,w0,w4,w2,w29,w126],[14,11,3,6,5,7,2,18,87,81,0]),([w1,w47,w4,w2,w6,w42],[8,3,1,2,7,6,82,79,81,0])]
noncomputable def s12_G5x7:=[([w12,w1,w0,w3,w61,w2],[1,5,13,4,16,3,17,11,6,15,36,34,73,148,0]),([w12,w1,w0,w75,w4,w2],[1,10,5,9,4,11,84,16,8,36,2,106,77]),([w27,w1,w0,w4,w2,w6],[2,1,5,4,10,13,93,8,3,39,26,22,81,105,0]),([w26,w1,w0,w4,w2,w6],[5,3,6,7,13,1,8,34,93,88,87,107]),([w1,w60,w4,w2,w21],[8,7,10,13,19,1,24,5,2,9,6,22,4,80,95]),([w163,w1,w0,w4,w2],[79,1,3,9,13,10,30,5,6,2,4,7,85,88]),([w9,w1,w0,w4,w2,w79],[17,7,8,3,11,10,6,1,12,79,0]),([w8,w1,w0,w4,w2,w79],[38,7,3,11,10,9,24,77,79,84,110]),([w1,w0,w3,w62,w147,w2],[37,6,20,27,7,12,4,2,68,217,79,80]),([w171,w1,w0,w3,w123,w2],[8,16,2,25,1,7,92,15,142,115,79,83]),([w273,w20,w0,w3,w4,w2],[9,2,4,5,10,16,8,123,60,11,83,77,80]),([w73,w1,w0,w3,w122,w2],[6,2,11,5,15,93,7,12,16,80]),([w135,w1,w3,w4,w2,w17],[2,6,5,1,4,7,167,12,41,3,9,149,84])]
noncomputable def s12_G5x8:=[([w12,w1,w4,w2,w21],[84,11,1,22,9,7,10,5,2,3,88,4,95]),([w26,w12,w1,w0,w4,w2],[3,1,2,5,11,4,9,6,46,26,22,85,77,95,123,0]),([w26,w25,w1,w0,w4,w2],[1,3,5,7,6,11,10,18,87,100,0]),([w9,w1,w0,w4,w19,w2],[17,7,18,8,92,1,15,84,79,126,78,0]),([w1,w0,w290,w5,w2,w29],[2,1,3,6,13,7,12,77,4,0]),([w109,w1,w0,w4,w2,w29],[6,1,3,11,9,16,12,5,2,18,83,81,0]),([w8,w1,w0,w4,w19,w2],[38,7,16,10,1,4,83,42,79,92,84,150,78,0]),([w8,w32,w0,w4,w2,w17],[5,2,8,4,10,78,6,19,7,42,221,0]),([w8,w110,w0,w4,w2,w17],[5,2,8,16,3,10,4,19,6,7,51,42,9,77])]
noncomputable def s12_G5x9:=[([w0,w7,w3,w71,w4,w2],[9,5,8,17,26,10,1,2,16,14,84,13,6,11,0]),([w27,w1,w0,w3,w2,w17],[1,2,5,16,3,4,13,12,10,39,22,11,9,85,78,0]),([w1,w0,w3,w67,w2,w6],[2,1,3,5,6,4,12,92,7,11,85,107,0]),([w1,w278,w0,w3,w4,w2],[8,5,4,24,14,17,10,53,6,85,83,12]),([w8,w0,w71,w4,w2],[78,21,26,2,6,16,1,11,5,14,7,84,221]),([w11,w10,w1,w118,w3,w4],[1,8,2,10,3,108,78,5,76,85,99]),([w104,w1,w0,w3,w4,w2],[2,6,5,4,10,13,3,77,9,49,7,15,30,83,110,107,0])]
noncomputable def s12_G5x10:=[([w11,w27,w1,w3,w4,w2],[1,2,5,16,4,7,13,9,10,39,11,204,95,85,0]),([w25,w12,w1,w0,w4,w2],[1,3,10,5,11,87,84,0]),([w25,w1,w0,w3,w77,w2],[6,7,15,1,3,5,4,107,9,10,30,78,100,0]),([w1,w0,w75,w4,w2,w6],[8,17,1,7,18,10,78,6,5,3]),([w1,w0,w76,w4,w2,w6],[8,5,3,13,1,4,17,26,22,30,77,85,81]),([w23,w9,w1,w4,w2,w21],[9,8,22,11,6,84,10,7,5,1,12,79,0]),([w23,w8,w1,w4,w2,w21],[1,10,22,9,2,11,84,7,5,24,14,79]),([w8,w32,w0,w4,w2,w72],[5,2,8,4,3,42,6,19,78,1,7,0]),([w55,w10,w1,w0,w3,w4],[8,1,7,2,21,85,98,12,81,79,82]),([w10,w1,w0,w4,w6,w63],[5,2,4,3,1,10,6,9,20,109,13,64,8])]
noncomputable def s12_G5x11:=[([w237,w1,w0,w3,w4,w2],[6,1,5,9,4,2,11,99]),([w70,w1,w0,w3,w61,w2],[1,7,4,16,5,6,11,92,15,17,115,0]),([w25,w70,w1,w0,w3,w2],[6,7,1,3,17,11,12,100,5,16,15,92,0]),([w228,w1,w0,w3,w4,w2],[2,1,5,6,4,16,9,7,11,13,3,99,77,95]),([w1,w0,w3,w4,w2,w329],[8,17,1,7,18,78,5,85,6,11]),([w167,w1,w0,w3,w4,w2],[9,4,2,5,1,10,13,39,11,99,77,83,0]),([w1,w35,w3,w4,w151,w15],[8,1,9,4,2,81,22,7,161,0]),([w10,w40,w1,w0,w4,w6],[5,2,18,3,19,9,8,10,13,1,24,49,77,85,78]),([w10,w1,w47,w0,w4,w6],[8,1,3,91,20,5,2,9,43,85,78,83]),([w54,w10,w1,w0,w4,w6],[8,1,3,91,2,5,9,7,66,85,101,103,83,0]),([w1,w47,w3,w4,w2,w42],[1,8,4,2,7,3,79,6,12,10,82,0]),([w1,w202,w3,w4,w2,w128],[8,1,4,2,7,16,12,41,3,161,98,0])]
noncomputable def s12_G5x12:=[([w26,w1,w0,w3,w5,w49],[1,2,3,5,11,13,6,9,12,24,58,16,106,0]),([w1,w0,w3,w303,w2],[79,1,9,3,10,19,30,6,5,2,7,77,106]),([w8,w1,w0,w216,w4,w2],[7,9,21,1,18,78,5,24,2,55,11,113,80]),([w1,w0,w3,w4,w80,w17],[8,7,4,1,2,9,93,6,85,83]),([w13,w1,w0,w3,w37,w19],[8,1,20,7,15,108,3,79,85]),([w235,w1,w0,w3,w4,w2],[6,1,5,10,3,7,17,4,9,15,30,77,94,78,82]),([w1,w0,w3,w4,w79,w6],[1,20,4,8,2,3,85,6,12,10,82]),([w1,w0,w3,w4,w79,w17],[8,20,4,1,7,2,9,93,6,85,83]),([w10,w1,w112,w0,w4,w6],[2,10,24,5,3,19,7,78,1,40,77]),([w10,w1,w0,w118,w4,w6],[1,8,10,9,3,12,78,2,57,79,85,108]),([w85,w1,w3,w5,w2,w6],[5,8,3,14,7,13,12,6,82,20,79,0])]
noncomputable def s12_G5x13:=[([w10,w1,w0,w4,w14],[78,2,10,8,103,18,3,9,7,11,5,6,12,79,124,0]),([w30,w1,w3,w5,w80,w6],[8,23,5,14,13,12,82,7,6,9,0]),([w56,w1,w0,w3,w4,w17],[7,4,1,6,2,24,121,5,49,85])]
noncomputable def s12_G5x14:=[([w73,w12,w0,w3,w5,w2],[2,3,1,4,5,13,11,6,14,80,30,77,82,0]),([w1,w0,w3,w59,w48,w2],[2,1,6,7,4,30,13,3,106,0]),([w9,w1,w0,w4,w2,w81],[5,18,3,11,7,21,10,8,6,1,12,78]),([w8,w1,w0,w4,w2,w81],[5,3,11,7,10,1,18,21,14,78,176,0]),([w1,w0,w3,w307,w2],[155,5,9,15,1,27,78,6,12,80,96,7,79]),([w73,w20,w0,w3,w122,w2],[2,11,5,15,4,6,115,14,12,83,82]),([w1,w3,w53,w15,w2],[1,4,9,6,2,15,7,5,78,83,80,181,0]),([w57,w1,w0,w4,w81],[176,3,1,8,7,10,18,5,78,79,11,82])]
noncomputable def s12_G5x15:=[([w12,w1,w0,w5,w49,w6],[1,5,3,13,2,11,9,12,6,26,96,77]),([w25,w1,w0,w3,w5,w49],[6,7,9,11,4,3,1,13,17,58,16,82,0]),([w13,w9,w1,w0,w4],[84,18,7,104,2,3,10,78,1,15,29,8,126,283,0]),([w13,w8,w1,w0,w4],[84,4,9,7,104,2,10,3,1,8,14,150,0]),([w54,w134,w1,w3,w5,w2],[1,23,2,6,7,13,12,27,20,5,15,9,80,81])]
noncomputable def s12_G5x16:=[([w9,w0,w7,w4,w2,w17],[5,4,8,29,6,1,3,10,14,12,26,2,22,51,11,9,100,0]),([w12,w1,w0,w59,w5,w2],[1,15,2,11,3,4,13,5,80,6,58,26,22,0]),([w23,w1,w0,w4,w2,w29],[1,6,16,9,10,2,11,5,3,35,12,4,77,110,334,81,0]),([w73,w20,w0,w3,w4,w2],[2,5,10,3,13,4,6,9,49,15,30,85,77,84,0])]
noncomputable def s12_G5x17:=[([w9,w7,w4,w2,w21],[112,22,9,8,11,10,6,3,5,88,14,15,29,4,145,212,0]),([w27,w9,w0,w4,w2],[2,4,9,5,14,8,11,105,112,6,1,26,190,188,0]),([w27,w9,w0,w7,w4,w2],[4,9,29,5,1,8,3,10,14,26,2,11,112,190,188]),([w1,w0,w60,w4,w2,w17],[8,5,10,1,2,4,16,3,22,85,41,9,82]),([w1,w0,w4,w149,w2,w6],[8,5,1,2,4,10,19,6,22,57,83,79,85,0]),([w9,w1,w0,w4,w2,w69],[5,8,19,10,7,6,21,23,4,1,78,15,11,0]),([w1,w116,w3,w5,w2,w126],[1,3,11,13,12,7,14,9,80,6,4,0]),([w8,w1,w0,w4,w2,w69],[7,19,5,10,14,16,23,4,21,1,51,11,78,95]),([w44,w1,w0,w71,w4,w2],[6,2,10,9,18,5,84,11,26,17,7,78,77]),([w10,w1,w0,w4,w22,w6],[2,10,24,5,1,7,78,40,109]),([w86,w1,w3,w4,w2],[78,14,18,4,6,5,7,10,35,28,83,0]),([w108,w28,w0,w3,w4,w2],[5,4,9,2,13,80,10,79,11,81]),([w104,w28,w0,w3,w4,w2],[5,2,10,3,13,4,6,9,49,15,30,105,85,84,0])]
noncomputable def s12_G5x18:=[([w26,w1,w0,w59,w5,w2],[1,5,3,7,6,13,11,15,12,27,58,87,0]),([w1,w116,w0,w4,w2,w29],[1,11,3,6,9,16,2,5,4,77,113,81,83,0]),([w8,w1,w0,w53,w4,w2],[5,9,4,10,14,78,7,2,95,0]),([w27,w20,w0,w3,w4,w2],[4,9,2,5,10,123,39,11,224,81]),([w20,w0,w3,w4,w2,w17],[1,5,6,2,4,8,16,93,22,3,9]),([w10,w1,w201,w0,w4,w6],[1,10,9,8,3,12,78,18,2,82,103,0])]
noncomputable def s12_G5x19:=[([w9,w0,w7,w3,w61,w2],[4,13,5,11,3,31,1,16,17,14,15,56,20,73,0]),([w25,w9,w0,w7,w4,w2],[5,3,1,11,4,112,87,8,10,15,0]),([w27,w32,w0,w3,w4,w2],[9,4,5,2,10,1,97,123,164,216]),([w27,w28,w0,w3,w4,w2],[2,4,9,5,1,123,10,39,11,224]),([w10,w1,w0,w7,w4,w6],[24,10,18,4,3,1,5,17,36,8,31,2,78,82,0]),([w10,w31,w1,w0,w4,w6],[10,24,19,14,17,8,5,3,1,2,53,78,79,82,0]),([w1,w0,w4,w2,w14,w127],[8,3,11,6,17,7,2,79,81,0]),([w28,w0,w3,w4,w2,w6],[1,5,6,2,4,3,8,22,79,12,10,82]),([w28,w0,w3,w4,w2,w17],[1,5,6,2,4,8,16,93,22,3,9]),([w160,w1,w0,w3,w4,w2],[14,5,6,7,10,3,17,24,9,15,77,94,78,223,0]),([w64,w0,w3,w4,w2,w6],[1,5,6,2,4,3,79,7,12,10,82,77]),([w269,w0,w3,w4,w2,w17],[8,5,1,2,4,16,93,7,3,9])]
noncomputable def s12_G5x20:=[([w1,w0,w4,w2,w49],[2,14,11,3,6,7,24,10,16,1,5,21,87,85,0]),([w1,w0,w7,w4,w2,w49],[11,3,9,10,1,5,36,14,24,77,2,16,17,4,160,0]),([w84,w1,w0,w4,w2,w14],[6,3,11,8,18,5,12,7,79,2,77,81,0]),([w16,w1,w3,w4,w2,w69],[8,5,23,7,6,1,4,2,78,81]),([w11,w7,w3,w5,w14],[11,13,4,22,29,8,12,3,87,305,6,228,2,89,114,0]),([w1,w0,w3,w302,w2],[79,1,4,6,81,11,15,16,12,77,80]),([w1,w0,w4,w15,w2,w14],[8,18,2,3,6,29,19,28,81,126,78,124,77,83,79,0]),([w23,w8,w36,w1,w4,w2],[9,4,1,10,78,5,7,14,80,79,0]),([w0,w3,w4,w22,w2,w72],[2,7,1,4,78,8,6,5,15,269]),([w1,w0,w3,w4,w2,w224],[8,5,2,4,24,10,6,39,15,77,9,172,80,82,0]),([w23,w1,w3,w4,w2,w69],[8,4,2,1,5,7,78,6,81])]
noncomputable def s12_G5x21:=[([w8,w1,w35,w4,w15,w2],[9,10,1,4,38,7,5,78,2,22,80,79,0]),([w16,w36,w1,w4,w2,w6],[8,5,3,7,14,4,2,10,78,20,35,6,82]),([w16,w30,w1,w4,w2,w6],[8,12,5,6,4,20,45,2,7,14,82,79,81,0]),([w102,w13,w1,w0,w3,w4],[8,2,1,7,3,20,104,10,12,83,84,81,98,93]),([w102,w13,w1,w0,w4,w2],[8,2,3,7,1,10,6,156,4,85,81,0]),([w1,w47,w144,w3,w5,w2],[8,3,16,12,13,1,4,2,7,17,10,79,82]),([w1,w0,w3,w4,w2,w333],[8,5,1,2,4,24,6,12,9,162]),([w9,w0,w4,w22,w2,w17],[2,7,4,8,6,1,5,78,14,12,26,19,180,149,0]),([w23,w36,w1,w4,w2,w6],[8,4,10,14,5,7,78,3,6,82,0]),([w54,w30,w1,w4,w2,w6],[8,3,6,2,7,5,20,82,14,79,81,0]),([w1,w203,w3,w4,w2,w17],[8,2,1,7,4,16,280,3,9,83,81])]
noncomputable def s12_G5x22:=[([w1,w0,w4,w2,w29,w152],[2,1,6,7,3,9,16,15,10,11,4,103,179,0]),([w23,w92,w1,w3,w4,w2],[8,9,4,14,2,81,7,5,83,167]),([w54,w30,w1,w3,w4,w2],[8,2,4,14,3,5,20,79,21,9,6,12,82,83,0]),([w153,w92,w1,w3,w4,w2],[8,2,7,14,4,16,5,9,12,41,3,173,167,0]),([w1,w0,w4,w2,w6,w91],[8,2,3,1,5,6,82,7,79]),([w36,w1,w0,w4,w2,w14],[8,10,18,5,3,7,6,78,2,19,35,77,79,124,0]),([w11,w10,w9,w1,w0,w4],[8,9,7,4,21,3,10,84,24,2,11,1,12,19,33,238,0]),([w190,w1,w0,w4,w2],[84,4,8,12,2,18,9,97,65,29,85,78,0]),([w8,w0,w71,w4,w2,w33],[2,6,10,7,9,16,17,84,8,1,11,24]),([w11,w10,w8,w1,w0,w4],[10,14,9,7,3,4,21,1,19,84,2,11,8,33,85,0]),([w16,w92,w1,w3,w4,w2],[8,9,4,14,2,5,81,20,167,86])]
noncomputable def s12_G5x23:=[([w20,w0,w3,w5,w2,w49],[2,1,11,3,6,13,12,5,9,16,4,0]),([w1,w0,w3,w4,w101,w17],[8,5,4,14,17,7,78,1,12,302]),([w105,w109,w1,w3,w5,w2],[11,1,3,6,38,7,12,13,2,20,25,0]),([w105,w1,w0,w4,w2,w29],[1,6,3,11,5,7,2,4,88,127,83,0]),([w1,w3,w18,w53,w2],[155,9,1,4,79,15,207,78,80,83,81]),([w13,w1,w0,w3,w19],[8,1,7,17,4,15,16,32,108,18,131,80,0])]
noncomputable def s12_G5x24:=[([w1,w35,w0,w4,w2,w29],[1,6,9,21,11,5,12,2,3,83,28,7,4,113,0]),([w8,w1,w0,w66,w19,w2],[16,7,15,1,2,4,13,3,79,94]),([w1,w0,w3,w301,w2],[79,1,81,6,15,19,30,16,20,2,77,80]),([w1,w0,w3,w4,w313,w2],[8,9,4,1,5,2,19,162]),([w13,w58,w1,w0,w4,w2],[10,8,3,2,1,108,6,81,11,156,85,0]),([w13,w58,w1,w0,w3,w4],[8,2,1,104,83,84,28,78,81]),([w57,w13,w1,w0,w4,w15],[8,1,20,3,2,15,28,7,12,79,78,83,85,0])]
noncomputable def s12_G5x25:=[([w11,w12,w1,w4,w2],[7,21,14,3,11,2,5,4,16,1,95,160,9,87,0]),([w11,w32,w7,w3,w4,w2],[1,8,10,4,5,17,16,3,29,2,9,39,15,87,95,100,0]),([w1,w115,w0,w4,w2],[91,3,6,20,4,8,17,24,14,13,5,18,77,81,83]),([w0,w4,w22,w2,w14],[5,141,7,12,6,2,26,3,14,1,77,78,0]),([w23,w9,w0,w4,w22,w2],[4,9,2,8,1,78,14,12,26,11,6,80,77,112,0]),([w169,w1,w0,w4,w2],[84,4,11,9,1,5,2,87,3,83,88]),([w13,w1,w0,w3,w37],[8,1,4,7,47,12,32,16,15,81,19,80,98,142])]
noncomputable def s12_G5x26:=[([w1,w0,w3,w77,w2],[155,185,15,9,8,4,10,1,78,80,106]),([w1,w0,w7,w3,w77,w2],[15,9,4,1,5,80,82,36,8,7,10,77,78,137,0]),([w10,w27,w1,w0,w3,w2],[1,2,5,9,10,13,3,39,4,12,24,107,81,78,0]),([w1,w0,w145,w3,w4,w2],[2,1,9,4,5,10,13,3,11,77,95,81,0]),([w11,w9,w0,w4,w22,w2],[4,7,1,3,6,14,141,15,50,11,84,78,0]),([w55,w1,w0,w4,w6,w42],[1,8,3,7,2,4,82,79,40,81,85,0])]
noncomputable def s12_G5x27:=[([w0,w7,w4,w2,w14],[11,3,145,5,17,6,26,1,77,225,196,0]),([w1,w0,w3,w210,w2],[107,6,19,7,10,30,1,25,2,5,80,110,184]),([w26,w1,w0,w4,w2],[1,5,3,7,11,10,6,18,87,110,2,9,0]),([w130,w9,w1,w0,w4,w2],[7,18,6,9,2,8,1,10,65,29,84,11,0]),([w9,w1,w0,w37,w19,w2],[25,20,4,8,7,15,11,1,83,12,29,31,19,92,0]),([w83,w9,w0,w4,w2],[112,4,14,50,118,9,6,7,149,2,15,26,175,0]),([w9,w0,w120,w4,w2],[5,4,9,11,3,8,1,7,78,6,95,15,26,79,0]),([w130,w8,w1,w0,w4,w2],[2,4,9,10,1,11,84,8,14,77,78]),([w8,w1,w0,w37,w19,w2],[16,7,15,14,20,4,11,48,83,1,52,19,79]),([w11,w165,w1,w0,w3,w62],[8,37,15,27,9,7,3,2,68,33,80,79,96]),([w135,w1,w3,w4,w2],[84,4,9,5,2,6,1,121])]
noncomputable def s12_G5x28:=[([w70,w1,w0,w3,w2],[92,18,2,3,1,6,16,5,11,19,15,7,86,106,0]),([w50,w0,w4,w22,w2],[7,2,18,84,9,77,14,50,24,168,0]),([w32,w1,w0,w3,w19,w2],[2,16,7,4,8,15,1,13,17,42,12,80,83,79,77,78]),([w1,w3,w4,w220,w15,w2],[8,4,14,2,16,83,78,3,181,0]),([w1,w3,w4,w15,w2,w69],[1,6,4,2,78,5,7,261,81])]
noncomputable def s12_G5x29:=[([w82,w1,w0,w3,w4],[104,9,4,23,6,1,7,2,10,3,21,15,107,184,0]),([w1,w0,w76,w4,w2],[8,20,10,11,3,4,18,1,17,186,5,77,81,0]),([w155,w8,w0,w4,w2],[2,5,9,21,6,23,42,16,78,7,103,1,11,4,79,102,0]),([w1,w0,w3,w62,w2,w328],[5,15,14,6,3,7,12,82,27,79]),([w36,w1,w18,w4,w2,w6],[14,5,8,4,2,3,7,78,43,6,35,15,77,82]),([w30,w1,w18,w4,w2,w6],[14,23,5,8,4,2,3,82,6,45,79,77,81,0]),([w1,w0,w3,w122,w2],[2,14,11,4,5,6,16,15,7,37,80,25,12,107,86,77,110]),([w13,w1,w0,w3,w4,w19],[8,1,2,7,99,83,98,79,142]),([w1,w3,w4,w15,w2,w81],[1,8,22,2,78,5,7,6,83])]
noncomputable def s12_G5x30:=[([w232,w1,w0,w4,w2,w14],[2,8,7,3,6,141,78,5,19,18,15,102]),([w13,w9,w1,w0,w4,w2],[7,8,2,10,3,104,84,126,1,15,29,0]),([w13,w8,w1,w0,w4,w2],[7,3,10,1,2,104,84,150,8,14,171,0]),([w23,w44,w1,w0,w4,w2],[4,9,1,84,11,2,5,14,79,81,77]),([w56,w1,w0,w4,w22,w6],[7,24,10,2,1,3,40,5,31,6,19,77,78,85]),([w30,w1,w4,w2,w6,w42],[8,3,6,2,7,82,14,43,9,45,85,0])]
noncomputable def s12_G5x31:=[([w12,w40,w0,w5,w2,w6],[8,3,5,13,1,12,2,4,6,77,14,22]),([w174,w1,w0,w4,w2],[88,3,11,2,1,6,4,21,9,7,106,87]),([w183,w1,w0,w3,w4,w2],[9,8,1,5,2,10,3,83,4,6,54,12,33,85,0]),([w1,w0,w3,w37,w212,w2],[1,6,11,20,7,15,4,16,79]),([w9,w28,w0,w4,w2],[84,4,17,11,2,18,9,79,8,3,15,10,6,123,297,0]),([w1,w0,w3,w209,w2],[20,11,6,1,4,15,16,7,81,47,12,77,80,107,110]),([w8,w28,w0,w4,w2],[84,4,11,9,2,5,21,1,3,105,79,95,0]),([w8,w110,w0,w4,w2],[84,102,5,9,2,179,6,7]),([w10,w0,w204,w3,w4,w2],[2,1,6,5,9,10,4,12,3,33,83,79,82,98,0])]
noncomputable def s12_G5x32:=[([w12,w20,w0,w5,w2,w6],[3,13,2,12,1,4,11,77,26,80,22,82]),([w1,w0,w3,w67,w2],[2,14,11,4,5,6,16,27,110,19,25,80,1,77,86,107]),([w10,w12,w1,w0,w4,w2],[10,1,5,2,9,3,85,11,4,8,44,24,33,77,84,0]),([w1,w0,w7,w3,w67,w2],[11,16,13,4,27,5,1,17,36,14,80,2,22]),([w175,w1,w0,w4,w2,w6],[4,8,1,3,7,5,78,14,2,13,6,12,15,85,186]),([w176,w1,w0,w4,w2,w6],[3,13,8,4,1,5,14,2,26,22,10,9,85,114,326,81]),([w9,w111,w0,w4,w2],[84,145,7,18,9,11,6,79,14,15,95,100,0]),([w9,w0,w3,w37,w124,w2],[4,7,11,20,16,1,3,15,48,56,19,31,83,79,77,0]),([w11,w56,w1,w0,w3,w4],[14,4,10,3,1,21,6,24,7,2,23,15,81,85,0]),([w11,w10,w1,w3,w4,w15],[8,1,2,78,99,5,91,83,79,108]),([w83,w1,w0,w4,w2,w6],[14,3,4,10,18,1,12,81,2,31,40,118]),([w1,w0,w143,w4,w2,w6],[8,12,1,18,10,3,4,81,40,78,85,0]),([w95,w1,w0,w4,w2,w6],[2,19,5,4,18,10,3,1,8,6,40,9,172,124,81]),([w1,w114,w0,w4,w2,w6],[5,3,7,14,18,10,118,12,40,91,78,94,81,0]),([w134,w1,w0,w4,w2,w6],[14,3,13,10,18,4,1,12,117,2,81]),([w1,w0,w144,w4,w2,w6],[8,12,1,4,10,3,7,13,26,5,2,81,9,85,79]),([w188,w1,w0,w4,w2,w6],[2,3,5,4,18,10,19,13,88,1]),([w1,w197,w0,w4,w2,w6],[5,13,3,14,117,10,4,8,6,22,81])]
noncomputable def s12_G5x33:=[([w1,w0,w3,w208,w19,w2],[16,7,2,1,13,4,30,79,80,12,95]),([w261,w1,w0,w3,w4,w2],[1,6,20,4,7,10,16,3,2,15,77,83,166]),([w154,w0,w7,w3,w5,w2],[31,3,5,11,13,1,4,8,37,9,7,22,6,14,86,0]),([w25,w0,w7,w3,w5,w14],[31,3,4,26,11,13,128,56,7,5,77,89,0]),([w32,w50,w0,w4,w2],[84,4,2,7,8,42,18,3,6,77,78,168,0]),([w11,w10,w1,w3,w18,w4],[8,1,2,3,33,83,78,79,5,10,19,82]),([w1,w3,w18,w4,w2,w81],[1,6,2,22,3,79,8,78,83])]
noncomputable def s12_G5x34:=[([w158,w7,w3,w5,w2,w90],[15,13,8,12,3,6,20,27,5,29,80,2]),([w44,w1,w198,w0,w4,w2],[6,1,9,11,4,84,18,2,79,127]),([w1,w0,w3,w4,w2,w321],[14,7,6,10,23,4,21,81,8,16,41,83,13]),([w57,w13,w1,w0,w4],[8,1,2,7,3,104,99,12,79,10,78,142,81,131]),([w9,w0,w4,w78,w2],[4,2,112,14,9,97,5,3,8,6,15,26,7,11,152,164,123,0]),([w1,w0,w3,w4,w48,w2],[2,1,6,7,4,16,15,110,33,107,84]),([w1,w0,w3,w298,w2,w90],[2,15,8,12,13,6,20,7,80,29,34,79]),([w13,w1,w0,w4,w15,w6],[8,1,4,2,3,101,20,28,7,12,78,142]),([w13,w1,w0,w3,w291,w4],[8,1,2,7,3,99,61,83,142,98])]
noncomputable def s12_G5x35:=[([w195,w20,w0,w3,w5,w2],[3,5,12,13,11,25,4,2,1,86,77,0]),([w1,w0,w3,w297,w2,w14],[20,12,3,8,11,17,6,7,94,79,126]),([w139,w1,w0,w4,w2],[79,9,15,105,17,4,8,23,6,83,85,78,0]),([w8,w35,w0,w4,w2,w33],[21,6,9,1,26,5,11,8,2,78,28,7,4,80,79]),([w1,w0,w100,w19,w2,w6],[8,2,14,4,27,25,20,12,1,7,83,79,82])]
noncomputable def s12_G5x36:=[([w1,w0,w3,w212,w2],[79,1,4,17,6,7,16,15,19,80,77,96]),([w9,w1,w0,w19,w2],[18,17,7,92,126,8,79,1,12,80,0]),([w8,w1,w0,w19,w2],[92,38,16,7,150,15,1,80,79,18,83,0]),([w1,w0,w3,w37,w304,w2],[14,11,16,15,4,7,20,48,1,77]),([w255,w1,w0,w3,w4,w2],[2,1,6,7,9,18,10,21,13,11,81,80]),([w1,w3,w18,w4,w2,w69],[1,6,4,2,23,5,78,7,10,81]),([w1,w0,w3,w19,w22,w2],[2,16,7,1,4,80,14,15,77,8,12,219,78,99,0]),([w13,w1,w0,w3,w68,w214],[8,1,10,12,2,79,78,20,28,7,33,85,89]),([w25,w1,w0,w3,w48,w2],[6,1,7,5,15,4,16,10,11,92,78,82,89,0]),([w1,w0,w3,w61,w48,w2],[1,6,5,4,7,16,15,10,11,92,100,115,0]),([w36,w1,w4,w15,w2,w6],[14,8,4,78,5,7,28,2,20,6,35,3,15,85])]
noncomputable def s12_G5x37:=[([w32,w0,w7,w4,w2,w6],[5,6,1,3,4,10,17,8,29,77,26,22,39,40,93,145,212]),([w40,w0,w7,w4,w2,w6],[3,13,1,5,8,4,18,17,31,77,10,34,116]),([w1,w0,w4,w80,w6],[8,2,13,3,18,24,10,1,7,6,17,77,85,116,0]),([w86,w1,w3,w4,w15,w2],[8,9,14,4,2,83,22,81,0]),([w1,w0,w4,w79,w6],[8,2,13,3,18,24,10,1,7,6,17,20,77,79,85]),([w11,w1,w3,w4,w78,w2],[1,16,2,5,4,3,9,10,44,8,15,7,121,203,107,0]),([w1,w3,w4,w149,w2,w21],[8,1,9,22,5,2,6,19,162,79]),([w0,w3,w71,w22,w2],[84,78,2,14,7,26,8,6,21,11,39,324]),([w1,w0,w3,w19,w218,w2],[2,16,7,1,4,14,15,44,8,12,9,80,77,99,0]),([w10,w1,w0,w4,w15,w6],[1,8,10,9,2,78,57,91,85,108]),([w102,w13,w1,w0,w4],[108,1,8,2,10,7,104,18,3,81,11,17,93,156,0]),([w1,w0,w3,w100,w2,w128],[8,20,14,12,7,27,6,3,1,2,11,240,81,98])]
noncomputable def s12_G5x38:=[([w166,w1,w0,w3,w4,w2],[1,6,5,2,9,10,3,4,7,12,33,83,85,0]),([w1,w0,w3,w124,w19,w2],[16,20,1,15,7,4,83,80,44,9,79,77,0]),([w1,w0,w4,w15,w2,w29],[1,6,9,10,16,2,3,28,5,11,15,4,81,113,335,171,0]),([w55,w30,w1,w3,w5,w6],[1,5,23,4,13,8,2,12,20,14,79,82,0]),([w10,w1,w0,w3,w66,w4],[8,1,2,7,99,98,79,83]),([w13,w1,w0,w3,w66,w19],[8,1,2,7,108,79,83,82]),([w1,w0,w120,w4,w2,w6],[7,13,3,5,1,4,10,18,78,130,186,94]),([w1,w0,w205,w4,w2,w6],[20,13,3,17,4,10,1,114,26,22,79,85])]
noncomputable def s12_G5x39:=[([w1,w0,w3,w4,w2,w221],[2,1,6,7,9,10,3,13,11,4,81,85,0]),([w1,w117,w0,w4,w2,w14],[8,3,11,18,5,6,79,2,7,77,124,81,0]),([w103,w84,w1,w3,w5,w2],[8,23,12,11,13,6,2,20,79,9,80,0]),([w44,w1,w35,w0,w4,w2],[6,1,21,9,4,83,18,2,28,11,5,80]),([w186,w1,w0,w3,w19,w2],[2,16,7,4,8,15,1,17,39,12,9,80,83,79,77,0]),([w1,w0,w4,w2,w6,w227],[13,3,2,1,5,6,7,10,8,20,88,87]),([w1,w35,w0,w4,w2,w14],[8,18,21,5,12,7,11,6,78,2,3,28,77,0]),([w13,w58,w1,w0,w4],[108,9,1,10,8,81,104,80,156,0])]
noncomputable def s12_G5x40:=[([w12,w1,w0,w4,w2,w49],[1,2,11,3,5,9,6,61,24,16,4,85,84,77,0]),([w11,w84,w1,w3,w5,w14],[8,12,3,5,11,6,13,2,23,22,20,79,89,0]),([w170,w44,w1,w0,w4,w2],[11,6,9,4,1,84,5,77,79]),([w1,w0,w3,w53,w22,w2],[9,5,4,14,15,1,10,7,24,23,13,78,80,127]),([w13,w1,w0,w3,w19,w15],[8,1,2,20,99,83,22,28,7,19,79,89,108]),([w1,w0,w4,w2,w91],[8,2,13,3,1,5,4,18,10,6,7,24,81,9,77,79]),([w36,w1,w0,w4,w2,w29],[14,6,9,16,10,5,3,1,2,11,81,35,4,78]),([w44,w1,w0,w3,w308,w2],[5,13,9,4,1,6,47,3,27,11,84]),([w10,w1,w0,w18,w4,w6],[1,8,9,2,4,3,78,43,12,10,33,79,82,85]),([w1,w0,w3,w53,w314,w2],[5,9,15,4,7,10,14,23,24,78,80,127,77]),([w11,w13,w1,w3,w4,w15],[8,1,20,3,2,99,83,108,81,79,0]),([w10,w30,w1,w0,w4,w6],[8,1,4,3,5,9,20,14,21,2,10,66,85,78,82])]
noncomputable def s12_G5x41:=[([w10,w9,w0,w7,w4,w2],[5,8,1,29,9,3,11,4,10,14,12,2,6,33,77,196,112,0]),([w26,w64,w0,w3,w5,w2],[3,2,1,5,11,13,6,7,12,15,9,77,93,0]),([w1,w0,w4,w78,w2,w6],[2,1,3,4,10,5,110,31,8,26,7,22,40,97,164,0]),([w26,w40,w0,w3,w5,w2],[3,5,2,6,14,13,34,12,7,8,15,88,0]),([w11,w8,w32,w0,w4,w2],[21,6,1,42,23,4,7,79,2,9,11,16,54,0]),([w1,w0,w3,w4,w312,w2],[2,14,4,9,6,81,8,20,23,83]),([w10,w20,w0,w3,w4,w2],[1,6,2,5,9,10,4,12,3,33,83,77,82,98,0]),([w1,w0,w3,w37,w315],[92,47,81,14,6,11,15,7,12]),([w10,w1,w0,w3,w4,w19],[8,1,2,7,99,91,83,79,108]),([w162,w1,w0,w3,w4,w2],[1,6,20,7,10,3,16,81,83,78,166,0]),([w28,w0,w4,w2,w6],[8,2,13,3,5,1,4,18,10,93,21,79,0]),([w1,w28,w0,w4,w2,w6],[2,13,3,5,4,18,10,105,79,124,110]),([w64,w0,w4,w2,w6],[8,2,13,3,5,1,4,18,10,93,21,87,0]),([w1,w64,w0,w4,w2,w6],[2,13,3,5,4,18,10,87,79])]
noncomputable def s12_G5x42:=[([w27,w1,w3,w4,w2,w21],[1,9,2,5,22,8,10,13,39,62,11,4,325,153,0]),([w26,w20,w0,w3,w5,w2],[3,2,1,5,4,11,13,6,8,15,9,22,12,153,0]),([w50,w0,w4,w2],[7,2,18,6,50,9,84,168,77,4,78,0]),([w9,w112,w0,w4,w2],[84,78,2,18,7,141,14,15,6,77,0]),([w23,w8,w32,w0,w4,w2],[4,9,8,38,2,10,97,78,11,188,0]),([w20,w0,w3,w122,w2],[2,14,11,4,5,6,16,15,93,37,25,82,80,77,0]),([w20,w0,w4,w2,w6],[8,13,3,5,1,4,2,18,10,93,21,77,0]),([w1,w0,w3,w4,w150,w2],[14,16,7,24,10,23,1,21,44,4,15,83,80,81,77,0]),([w32,w1,w272,w0,w4,w2],[2,4,7,6,3,8,78,11,5,39,15,141,85]),([w10,w28,w0,w3,w4,w2],[1,6,2,5,9,10,4,12,3,33,83,79,82,98,0])]
noncomputable def s12_G5x43:=[([w12,w20,w0,w4,w2],[84,4,11,9,5,2,10,1,3,123,153,95,0]),([w25,w10,w1,w0,w3,w4],[1,6,5,17,4,10,33,78,2,3,30,12,84,85,82,0]),([w1,w0,w76,w7,w4,w2],[11,3,4,18,10,1,5,36,8,20,87]),([w133,w1,w35,w3,w4,w2],[1,6,18,9,5,10,81,17,23,7]),([w1,w0,w207,w4,w2],[84,4,9,8,2,1,5,19,13,88,7,81,79]),([w108,w28,w0,w4,w2],[84,4,11,9,2,5,21,1,3,123,83,95,0]),([w40,w0,w4,w2,w6,w63],[5,3,13,7,1,6,20,77]),([w85,w1,w3,w5,w2],[8,3,20,4,19,14,25,43,13,23,82,12,259,80,79,0])]
noncomputable def s12_G5x44:=[([w11,w9,w7,w4,w2],[3,4,10,11,17,5,8,6,1,145,192,2,9,14,87,15,114,112,95,262,0]),([w12,w32,w0,w4,w2],[84,4,9,5,2,8,1,6,3,158,77,0]),([w10,w1,w0,w60,w4,w2],[1,6,2,10,5,9,3,4,85,24,33,82,98]),([w13,w1,w35,w3,w4,w15],[8,1,2,83,78,81,22,5,108,0]),([w138,w0,w4,w15,w2],[112,8,4,17,9,6,83,3,97,7,157,239,0])]
noncomputable def s12_G5x45:=[([w70,w1,w0,w7,w3,w2],[16,4,13,3,11,12,5,15,36,1,14,2,17,22]),([w1,w0,w3,w305,w2,w6],[8,3,5,13,1,17,4,12,26,22,51,15,9,85]),([w9,w1,w0,w53,w2],[78,4,9,15,5,7,6,193,95,80,79,77,0]),([w8,w1,w0,w53,w2],[127,7,3,5,4,9,1,14,10,15,78,77,0]),([w172,w1,w0,w3,w37,w2],[3,16,14,7,4,20,11,15,1,52,48,19,79,83,77,0]),([w23,w83,w1,w3,w4,w2],[1,4,9,2,84,5,7,78,60,81,0]),([w13,w1,w0,w3,w4,w6],[1,8,4,20,7,3,2,85,12,10,33,81]),([w13,w1,w0,w3,w4,w17],[8,1,4,2,7,85,12,99,98,81])]
noncomputable def s12_G5x46:=[([w87,w0,w7,w4,w2],[112,4,11,9,5,1,3,14,77,29,137,95,0]),([w26,w1,w0,w7,w4,w2],[11,3,4,18,10,1,5,114,9,36,14,2,137]),([w1,w117,w3,w5,w2,w127],[12,8,3,13,11,6,17,7,79,0]),([w9,w114,w0,w4,w2],[84,78,17,18,7,8,6,1,14,15,3,77,340,0]),([w23,w8,w0,w4,w2,w33],[6,16,9,1,84,11,5,10,8,4,79,77,0]),([w8,w95,w0,w4,w2],[84,4,9,5,2,8,1,6,3,97,218,0]),([w1,w0,w3,w62,w2,w316],[37,6,20,3,12,27,9,79,2,82,80]),([w129,w1,w0,w292,w4,w2],[1,2,4,6,9,5,10,127,15,20,16]),([w11,w1,w143,w3,w4,w2],[8,1,4,7,2,16,3,10,5,81,78,79,166]),([w11,w95,w1,w3,w4,w2],[2,5,4,16,3,10,7,8,81,39,83,198,0])]
noncomputable def s12_G5x47:=[([w1,w0,w4,w101,w6],[8,7,13,3,18,24,10,5,6,116,14,17,78,85]),([w23,w1,w0,w4,w2,w14],[8,2,12,11,6,79,3,29,35,22,124,77,78,81,0]),([w32,w0,w4,w22,w2,w6],[2,7,4,78,8,6,5,77,1,3,15,141]),([w40,w0,w4,w22,w2,w6],[5,7,3,8,1,4,180,77,2,31,264,0]),([w10,w1,w0,w4,w6,w42],[8,1,4,3,7,9,2,21,91,43,5,85]),([w13,w1,w0,w3,w68],[8,1,9,7,17,12,3,10,25,19,32,33,81,77,85])]
noncomputable def s12_G5x48:=[([w12,w0,w4,w2,w33],[84,11,16,6,1,5,10,9,2,26,160,8,77,0]),([w11,w12,w1,w7,w4,w2],[11,3,10,1,16,4,17,5,2,9,87,14]),([w1,w0,w3,w59,w61,w2],[1,6,5,3,4,30,7,15,10,11,107,106,0]),([w103,w1,w0,w4,w2,w14],[8,3,11,17,6,7,2,88,79,145,126,0]),([w10,w8,w1,w0,w4,w17],[2,5,10,1,78,24,9,51,33,77]),([w1,w0,w3,w4,w217,w2],[2,6,9,18,10,23,17,13,26,20,35,16,11,77,85,81,0]),([w56,w1,w0,w4,w6],[103,5,10,7,6,1,2,24,18,3,12,136,79,0])]
noncomputable def s12_D5:=(BN (BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BN (BL s12_G5x2) (BL s12_G5x3))) (BN (BN (BN (BL s12_G5x4) (BL s12_G5x5)) (BN (BL s12_G5x6) (BL s12_G5x7))) (BN (BN (BL s12_G5x8) (BL s12_G5x9)) (BN (BL s12_G5x10) (BL s12_G5x11))))) (BN (BN (BN (BN (BL s12_G5x12) (BL s12_G5x13)) (BN (BL s12_G5x14) (BL s12_G5x15))) (BN (BN (BL s12_G5x16) (BL s12_G5x17)) (BN (BL s12_G5x18) (BL s12_G5x19)))) (BN (BN (BL s12_G5x20) (BL s12_G5x21)) (BN (BL s12_G5x22) (BN (BL s12_G5x23) (BL s12_G5x24)))))) (BN (BN (BN (BN (BN (BL s12_G5x25) (BL s12_G5x26)) (BN (BL s12_G5x27) (BL s12_G5x28))) (BN (BN (BL s12_G5x29) (BL s12_G5x30)) (BN (BL s12_G5x31) (BL s12_G5x32)))) (BN (BN (BL s12_G5x33) (BL s12_G5x34)) (BN (BL s12_G5x35) (BL s12_G5x36)))) (BN (BN (BN (BL s12_G5x37) (BL s12_G5x38)) (BN (BL s12_G5x39) (BL s12_G5x40))) (BN (BN (BN (BL s12_G5x41) (BL s12_G5x42)) (BN (BL s12_G5x43) (BL s12_G5x44))) (BN (BN (BL s12_G5x45) (BL s12_G5x46)) (BN (BL s12_G5x47) (BL s12_G5x48)))))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x4 : K true s12_T s12_t 4 s12_D4 s12_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x5 : K true s12_T s12_t 4 s12_D4 s12_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x6 : K true s12_T s12_t 4 s12_D4 s12_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x7 : K true s12_T s12_t 4 s12_D4 s12_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x8 : K true s12_T s12_t 4 s12_D4 s12_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x9 : K true s12_T s12_t 4 s12_D4 s12_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x10 : K true s12_T s12_t 4 s12_D4 s12_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x11 : K true s12_T s12_t 4 s12_D4 s12_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x12 : K true s12_T s12_t 4 s12_D4 s12_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x13 : K true s12_T s12_t 4 s12_D4 s12_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x14 : K true s12_T s12_t 4 s12_D4 s12_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x15 : K true s12_T s12_t 4 s12_D4 s12_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x16 : K true s12_T s12_t 4 s12_D4 s12_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x17 : K true s12_T s12_t 4 s12_D4 s12_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x18 : K true s12_T s12_t 4 s12_D4 s12_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x19 : K true s12_T s12_t 4 s12_D4 s12_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x20 : K true s12_T s12_t 4 s12_D4 s12_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x21 : K true s12_T s12_t 4 s12_D4 s12_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x22 : K true s12_T s12_t 4 s12_D4 s12_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x23 : K true s12_T s12_t 4 s12_D4 s12_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x24 : K true s12_T s12_t 4 s12_D4 s12_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x25 : K true s12_T s12_t 4 s12_D4 s12_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x26 : K true s12_T s12_t 4 s12_D4 s12_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x27 : K true s12_T s12_t 4 s12_D4 s12_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x28 : K true s12_T s12_t 4 s12_D4 s12_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x29 : K true s12_T s12_t 4 s12_D4 s12_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x30 : K true s12_T s12_t 4 s12_D4 s12_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x31 : K true s12_T s12_t 4 s12_D4 s12_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x32 : K true s12_T s12_t 4 s12_D4 s12_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x33 : K true s12_T s12_t 4 s12_D4 s12_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x34 : K true s12_T s12_t 4 s12_D4 s12_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x35 : K true s12_T s12_t 4 s12_D4 s12_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x36 : K true s12_T s12_t 4 s12_D4 s12_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x37 : K true s12_T s12_t 4 s12_D4 s12_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x38 : K true s12_T s12_t 4 s12_D4 s12_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x39 : K true s12_T s12_t 4 s12_D4 s12_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x40 : K true s12_T s12_t 4 s12_D4 s12_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x41 : K true s12_T s12_t 4 s12_D4 s12_G5x41 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x42 : K true s12_T s12_t 4 s12_D4 s12_G5x42 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x43 : K true s12_T s12_t 4 s12_D4 s12_G5x43 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x44 : K true s12_T s12_t 4 s12_D4 s12_G5x44 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x45 : K true s12_T s12_t 4 s12_D4 s12_G5x45 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x46 : K true s12_T s12_t 4 s12_D4 s12_G5x46 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x47 : K true s12_T s12_t 4 s12_D4 s12_G5x47 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x48 : K true s12_T s12_t 4 s12_D4 s12_G5x48 = true := rfl
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LN (LL s12_B s12_W s12_I4 s12_C5x2) (LL s12_B s12_W s12_I4 s12_C5x3))) (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x4) (LL s12_B s12_W s12_I4 s12_C5x5)) (LN (LL s12_B s12_W s12_I4 s12_C5x6) (LL s12_B s12_W s12_I4 s12_C5x7))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x8) (LL s12_B s12_W s12_I4 s12_C5x9)) (LN (LL s12_B s12_W s12_I4 s12_C5x10) (LL s12_B s12_W s12_I4 s12_C5x11))))) (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x12) (LL s12_B s12_W s12_I4 s12_C5x13)) (LN (LL s12_B s12_W s12_I4 s12_C5x14) (LL s12_B s12_W s12_I4 s12_C5x15))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x16) (LL s12_B s12_W s12_I4 s12_C5x17)) (LN (LL s12_B s12_W s12_I4 s12_C5x18) (LL s12_B s12_W s12_I4 s12_C5x19)))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x20) (LL s12_B s12_W s12_I4 s12_C5x21)) (LN (LL s12_B s12_W s12_I4 s12_C5x22) (LN (LL s12_B s12_W s12_I4 s12_C5x23) (LL s12_B s12_W s12_I4 s12_C5x24)))))) (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x25) (LL s12_B s12_W s12_I4 s12_C5x26)) (LN (LL s12_B s12_W s12_I4 s12_C5x27) (LL s12_B s12_W s12_I4 s12_C5x28))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x29) (LL s12_B s12_W s12_I4 s12_C5x30)) (LN (LL s12_B s12_W s12_I4 s12_C5x31) (LL s12_B s12_W s12_I4 s12_C5x32)))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x33) (LL s12_B s12_W s12_I4 s12_C5x34)) (LN (LL s12_B s12_W s12_I4 s12_C5x35) (LL s12_B s12_W s12_I4 s12_C5x36)))) (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x37) (LL s12_B s12_W s12_I4 s12_C5x38)) (LN (LL s12_B s12_W s12_I4 s12_C5x39) (LL s12_B s12_W s12_I4 s12_C5x40))) (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x41) (LL s12_B s12_W s12_I4 s12_C5x42)) (LN (LL s12_B s12_W s12_I4 s12_C5x43) (LL s12_B s12_W s12_I4 s12_C5x44))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x45) (LL s12_B s12_W s12_I4 s12_C5x46)) (LN (LL s12_B s12_W s12_I4 s12_C5x47) (LL s12_B s12_W s12_I4 s12_C5x48)))))))
noncomputable def s12_G6x0:=[([w1,w0,w76,w3,w5,w2,w6],[8,3,5,13,1,17,4,12,26,22,46,11,30,82,77,89,0]),([w1,w0,w3,w5,w2,w6,w91],[1,3,2,13,8,5,6,7,12,82,79,0]),([w36,w9,w1,w0,w4,w2],[84,4,78,10,8,5,7,19,2,1,15,18,6,35,193,77,79,0]),([w1,w281,w0,w3,w62,w2],[78,25,80,14,27,5,7,12,6,23,2,77,94,100,82,0]),([w1,w47,w0,w3,w5,w2,w63],[13,3,19,27,14,5,25,4,1,20,8,2,11,30,117]),([w54,w40,w1,w0,w3,w5,w2],[3,2,8,27,16,4,17,32,7,88,5,15,1,34,13,12,80,100,79,82,0]),([w11,w1,w0,w3,w62,w2],[79,37,111,80,12,4,15,3,78,0]),([w1,w3,w296,w18,w5,w2],[79,14,4,3,81,19,6,13,80,86,21,82]),([w25,w9,w0,w7,w3,w5,w2],[3,11,5,1,4,13,31,147,128,17,15,37,7,77,230,0]),([w1,w0,w3,w60,w5,w2,w91],[1,3,2,6,5,13,19,82,32,79,22,77,80,0]),([w171,w1,w0,w3,w2],[83,1,16,270,7,6,3,17,12,11,92,15,20,4,77,90]),([w11,w1,w3,w4,w15,w2],[8,1,4,2,21,3,16,101,90,7,83,28,17,20,5,78,81,0])]
noncomputable def s12_G6x1:=[([w26,w1,w0,w3,w5,w2,w6],[3,2,1,5,13,6,87,99,7,12,4,11,82,88,0]),([w1,w280,w0,w3,w68,w2],[91,1,78,25,21,130,2,28,79,89,83]),([w240,w1,w0,w3,w68,w2],[91,19,105,9,16,1,8,2,35,78,97,0]),([w253,w1,w0,w3,w68,w2],[78,14,16,21,12,118,9,122,1,2,10,35,89,79,97]),([w1,w0,w3,w5,w2,w49],[88,110,14,12,13,3,6,2,16,19,4,80,0]),([w1,w0,w7,w3,w5,w2,w49],[11,3,13,12,5,1,9,17,132,36,14,24,2,16,4,77,80,0]),([w1,w35,w3,w18,w4,w2],[78,1,4,6,17,7,5,23,21,130,79,20,22,28,83,89,82,0]),([w57,w23,w1,w0,w4,w2],[91,105,9,16,1,8,2,163,11,4,35,78,93,0])]
noncomputable def s12_G6x2:=[([w11,w34,w7,w3,w5,w2],[87,100,3,27,37,13,247,4,80,2,15,29,11,34]),([w105,w1,w0,w3,w5,w2,w29],[1,11,3,6,13,19,5,7,2,88,4,94,86,0]),([w8,w36,w1,w0,w4,w2],[84,4,118,9,5,10,3,14,1,2,11,35,7,127,78,95,0]),([w23,w1,w3,w4,w2,w21],[91,6,1,9,22,17,20,23,81,7,13,84,5,24,90,78,0]),([w1,w0,w3,w66,w19,w2],[79,1,4,17,7,6,3,274,83,15,92,16,0]),([w13,w1,w0,w3,w4],[8,1,9,4,7,17,84,98,104,10,81,3,101,0]),([w1,w115,w0,w3,w5,w2,w6],[14,5,3,13,8,17,4,12,82,20,6,22,79,0]),([w34,w1,w0,w3,w37,w2],[115,4,92,67,15,12,38,111,1,11,34,83,79,0]),([w16,w1,w3,w4,w2,w21],[91,88,22,1,8,9,2,7,81,5,90,89,78,0])]
noncomputable def s12_G6x3:=[([w1,w0,w4,w2,w29],[109,5,2,3,6,77,16,9,10,1,11,81,0]),([w260,w1,w0,w3,w5,w2],[79,1,80,12,13,15,3,330,6,7,2,10,0]),([w1,w0,w3,w294,w5,w2],[117,81,14,4,23,6,3,312,2,10,80]),([w57,w1,w35,w0,w4,w2],[91,1,6,130,9,78,21,11,4,2,3,28,12,79,85,0]),([w238,w1,w0,w3,w62,w2],[79,80,27,37,9,4,15,6,23,12,82,77,78,100,0]),([w1,w0,w3,w53,w4,w2],[78,14,4,9,90,21,7,5,122,2,155,84,83,0]),([w1,w0,w3,w4,w2,w72],[102,2,111,5,6,23,4,84,10,7,83,78,0]),([w58,w1,w0,w3,w4,w15,w2],[9,8,4,1,83,84,97,78,129,0]),([w13,w1,w0,w3,w4,w15,w2],[8,1,2,10,3,101,81,6,28,7,23,83,0])]
noncomputable def s12_G6x4:=[([w1,w0,w75,w3,w4,w2],[78,1,17,4,7,9,10,6,13,84,16,130,11,85,95,0]),([w9,w1,w0,w4,w2,w21],[84,11,88,18,134,10,8,7,9,1,15,6,289,78,79,0]),([w8,w1,w0,w4,w2,w21],[84,11,88,9,113,10,1,14,7,18,8,4,0]),([w11,w10,w1,w0,w3,w4],[98,1,8,21,9,7,85,32,4,16,3,24,54,139,0]),([w1,w0,w3,w4,w2,w69],[8,7,122,1,10,23,21,4,6,32,16,81,5,77,84,85,78,0]),([w54,w1,w0,w3,w5,w2,w63],[3,2,1,13,6,7,12,27,77,80,5,15,9,8,11,30,121,86,0])]
noncomputable def s12_G6x5:=[([w25,w1,w0,w3,w61,w2],[6,1,7,17,11,15,4,30,115,100,92,12,148,89,0]),([w1,w0,w7,w3,w4,w2,w17],[1,5,16,17,4,3,10,102,8,84,22,12,41,9,100,0]),([w31,w1,w0,w3,w4,w2,w17],[4,5,8,14,17,10,3,32,102,1,6,22,12,41,9,83,162,85,0]),([w1,w0,w3,w148,w2,w21],[84,11,8,37,9,18,7,177,178,88,82,79]),([w1,w0,w3,w5,w2,w14,w127],[8,12,3,13,11,6,17,7,2,79,89,0]),([w55,w1,w0,w3,w123,w2],[79,1,7,17,6,12,15,139,115,92,19]),([w40,w1,w47,w0,w3,w5,w2],[32,27,19,16,13,8,5,4,25,1,86,3,20,2,77,80,0])]
noncomputable def s12_G6x6:=[([w25,w1,w0,w3,w4,w2],[87,3,17,6,1,4,7,10,138,84,15,78,82,100,0]),([w9,w1,w0,w4,w15,w2],[84,4,8,2,97,9,10,3,1,15,18,29,28,78,79,126,134,197,0]),([w8,w1,w0,w4,w15,w2],[84,4,97,9,2,10,1,3,8,14,28,5,11,150,113,174,95,0]),([w1,w47,w3,w18,w5,w2,w6],[1,3,13,6,4,19,82,8,2,7,79,77,89,0]),([w12,w1,w3,w5,w2,w21],[88,3,13,22,1,11,5,80,7,132,314,4,0]),([w1,w196,w0,w3,w4,w2],[78,14,4,17,7,9,10,90,118,6,32,85,83,91,0]),([w1,w0,w3,w71,w4,w2],[78,17,18,322,10,205,16,84,8,13,11,83,0]),([w1,w0,w3,w4,w2,w81],[91,1,6,7,3,5,21,18,13,78,83,176,85,84,0])]
noncomputable def s12_G6x7:=[([w11,w1,w3,w121,w5,w2],[87,3,80,27,13,204,15,12,220,14,38,31,8,11,214]),([w1,w116,w0,w3,w5,w2,w29],[1,11,3,13,19,6,9,16,2,5,4,77,113,89,86,0]),([w1,w0,w3,w293,w5,w2],[117,82,3,12,17,328,11,23,16,10,80]),([w11,w1,w3,w18,w4,w2],[79,1,4,3,6,17,87,119,83,5,78,81,90,0]),([w1,w0,w3,w216,w4,w2],[91,78,1,18,21,7,5,24,84,13,2,70,77,85,81,0]),([w27,w1,w0,w3,w4,w2],[105,4,9,5,1,10,81,2,13,14,39,90,85,0]),([w1,w3,w60,w5,w2,w21],[88,3,82,6,14,232,19,32,9,86,0]),([w129,w1,w0,w3,w4,w2,w33],[2,5,18,6,9,10,109,84,7,13,213,321,78]),([w1,w35,w3,w4,w15,w2],[78,1,4,6,17,7,5,10,71,28,9,83,2,22,81,0])]
noncomputable def s12_G6x8:=[([w11,w1,w0,w3,w5,w14],[79,140,12,25,3,13,7,11,6,8,2,19,77,89,0]),([w109,w1,w0,w3,w5,w2,w29],[6,12,23,1,13,11,2,9,16,20,5,25,86,89,0]),([w1,w47,w3,w5,w2,w6,w42],[1,3,13,8,2,7,6,12,82,79,89,0]),([w25,w1,w0,w7,w3,w4,w2],[10,3,13,1,5,4,87,84,6,15,85,0]),([w27,w1,w0,w7,w3,w4,w2],[4,9,17,1,5,84,13,105,14,81,78,135,0]),([w234,w1,w0,w3,w5,w2],[79,1,81,11,3,13,6,12,80,86,21,77,0]),([w129,w1,w0,w3,w4,w2],[213,2,7,1,6,9,4,13,84,109,10,83,159,0]),([w1,w0,w3,w4,w2,w42],[88,81,8,4,9,2,1,7,119,5,10,82,106,91,79]),([w55,w1,w0,w3,w5,w6],[79,1,25,3,17,13,12,30,255,8,19,2,80,82,77,96,0]),([w1,w0,w3,w4,w2,w128],[84,4,8,1,9,2,7,101,215,81,5,139]),([w1,w0,w3,w4,w19,w2],[8,2,16,1,7,101,83,21,4,17,92,84,90,139,0]),([w1,w0,w3,w4,w151,w15],[84,4,8,1,9,2,101,20,129,81,28,5,139,0])]
noncomputable def s12_G6x9:=[([w9,w1,w0,w4,w2,w17],[17,102,18,5,8,134,3,6,23,4,111,1,21,10,78,79,84,0]),([w8,w1,w0,w4,w2,w17],[102,5,16,3,2,21,1,113,23,18,8,10,85,14,9,95,84,0]),([w11,w94,w1,w3,w5,w2],[79,12,80,2,13,7,3,38,8,316,6,15,28,34,10,96,86,89]),([w1,w0,w3,w4,w2,w80],[91,88,3,17,6,1,7,9,83,81,85,0]),([w16,w1,w0,w3,w4,w2,w17],[8,4,1,2,3,23,102,93,21,6,22,41,85,83,81,78,0]),([w56,w1,w0,w3,w4,w22,w2],[7,2,1,24,3,10,136,84,194,5,44,6,0]),([w1,w0,w3,w4,w2,w79],[91,6,2,1,7,3,24,10,13,83,17,9,77,81,84,85,0]),([w10,w1,w0,w4,w6],[1,8,5,2,85,103,18,3,9,78,4,12,10,0])]
noncomputable def s12_G6x10:=[([w1,w7,w3,w4,w2,w21],[84,88,13,22,17,7,3,138,8,1,5,15,9,4,208,0]),([w25,w1,w0,w7,w3,w61,w2],[11,15,227,4,115,36,1,5,12,148,92,137]),([w1,w0,w75,w7,w3,w4,w2],[4,9,10,1,5,17,13,84,16,36,8,7,11,105,137,78,0]),([w31,w1,w3,w4,w2,w21],[84,88,22,17,9,165,7,5,81,28,2,8,14,79,0]),([w165,w1,w0,w3,w62,w2],[78,2,37,15,6,111,3,9,5,27,4,103,23,7,12,80,79,0]),([w10,w1,w0,w3,w4,w15,w2],[1,6,2,9,10,78,129,99,4,3,101,0]),([w23,w1,w0,w3,w4,w2,w6],[1,8,4,20,2,23,79,6,35,22,12,10,82,144,85,77,78,81,0]),([w23,w1,w0,w3,w4,w2,w17],[8,4,1,20,16,2,23,93,59,22,41,78,144,85,83,102,81,0]),([w1,w0,w4,w2,w6,w42],[8,13,3,1,2,4,18,21,7,88,17,6,91,43,5,119,85,146,81,101,0]),([w54,w1,w0,w3,w4,w2,w6],[1,3,8,7,2,4,79,5,88,6,12,10,82,119,131,85,0]),([w153,w1,w0,w3,w4,w2,w17],[8,1,20,4,7,16,2,5,163,12,41,3,93,98,102,0])]
noncomputable def s12_G6x11:=[([w1,w0,w3,w59,w5,w2],[99,87,25,6,3,1,27,13,11,0]),([w1,w0,w7,w3,w59,w5,w2],[3,4,15,13,25,87,1,5,27,14,11,80,96,137,0]),([w239,w1,w0,w3,w37,w2],[92,83,15,273,12,1,16,7,11,201,80,0]),([w56,w1,w0,w3,w4,w2],[103,2,7,6,1,136,23,84,194,10,83,0]),([w1,w0,w3,w68,w214,w2],[97,9,19,8,16,1,101,12,2,32,78,79,28,0]),([w11,w1,w65,w3,w5,w2],[79,1,80,12,13,15,3,81,6,5,67,10]),([w233,w1,w0,w3,w5,w2],[79,1,80,12,13,15,3,81,6,7,2,10,0])]
noncomputable def s12_G6x12:=[([w10,w1,w0,w3,w18,w4,w2],[1,6,9,2,21,3,23,78,4,10,19,33,81,79,82,85,0]),([w32,w1,w0,w3,w4,w2,w17],[2,5,4,6,10,8,78,1,102,3,7,12,100,85,205,0]),([w1,w35,w0,w3,w4,w2,w6],[1,6,18,7,23,78,5,8,2,85,3,28,12,10,77,146,116,82,0]),([w1,w35,w0,w3,w4,w2,w17],[1,8,18,5,10,21,7,78,6,2,3,28,23,12,161,122]),([w36,w1,w0,w4,w2,w6],[14,4,10,8,18,7,19,5,122,81,91,1,3,118,144,35,78,146,0]),([w30,w1,w0,w4,w2,w6],[8,12,13,4,18,14,20,5,21,146,1,117,3,116,2,45,119,277,81,0]),([w1,w47,w0,w3,w4,w2,w6],[1,8,3,18,5,79,6,2,116,12,10,82,77,85,81,0]),([w110,w1,w0,w3,w4,w2,w17],[5,2,16,8,4,3,10,102,1,7,12,41,9,100,85,84,0]),([w1,w202,w0,w3,w4,w2,w17],[8,1,18,5,16,23,10,21,3,6,2,12,41,161,98,81,0]),([w25,w12,w1,w0,w3,w5,w2],[3,5,11,87,13,80,4,82,123,0]),([w1,w0,w3,w5,w2,w29,w126],[14,11,3,13,19,6,5,7,2,25,87,89,0]),([w1,w0,w3,w211,w2,w330],[102,81,14,10,20,5,8,4,15,6,19,7,91])]
noncomputable def s12_G6x13:=[([w9,w7,w3,w5,w2,w21],[88,13,3,22,17,11,8,37,147,208,6,14,15,128,4,0]),([w1,w0,w18,w4,w2,w6],[1,3,119,8,77,18,2,116,144,4,43,81,82,79,0]),([w1,w0,w3,w37,w124,w2],[115,11,4,38,7,1,15,12,83,16,234,3,79,77,0]),([w32,w1,w0,w3,w4,w2,w72],[2,5,10,4,6,111,78,102,7,80,0]),([w1,w288,w7,w3,w5,w2],[114,3,13,11,16,27,80,4,5,38,331,2,20,86]),([w26,w12,w1,w0,w3,w5,w2],[2,3,1,5,13,4,11,9,6,12,34,26,22,30,132,77,80,123,0]),([w26,w25,w1,w0,w3,w5,w2],[1,3,7,6,5,11,13,12,15,87,25,17,110,80,0]),([w1,w0,w3,w4,w22,w2,w17],[2,1,7,16,5,4,3,109,10,44,12,72,78,84,121,77,0])]
noncomputable def s12_G6x14:=[([w1,w0,w3,w123,w2],[131,6,1,19,7,115,17,92,10,25,79,139,83,0]),([w1,w0,w4,w15,w2,w6],[8,1,101,2,19,4,10,18,20,17,3,97,116,28,5,81,83,122,129,0]),([w23,w36,w1,w3,w4,w2],[78,14,4,9,5,7,17,10,90,35,6,81,2,59,266,0]),([w163,w1,w0,w3,w5,w2],[79,1,5,12,3,13,9,30,2,82,171,4,19,77,80,0]),([w1,w0,w3,w4,w2,w101],[91,88,3,17,6,14,7,15,24,90,226,78,0]),([w84,w1,w0,w3,w5,w2,w14],[6,12,23,11,13,8,5,25,2,7,3,79,77,89,0]),([w1,w0,w3,w39,w37,w2],[115,92,38,27,12,7,4,14,31,11,79,94]),([w1,w0,w3,w71,w4,w2,w33],[2,10,5,18,6,9,84,13,26,8,17,7,11,109,24,78,0]),([w16,w36,w1,w3,w4,w2],[78,14,4,9,7,5,17,3,90,10,6,20,118,81,91,0])]
noncomputable def s12_G6x15:=[([w1,w0,w3,w66,w4,w2],[79,1,4,17,7,6,3,87,119,83,90,0]),([w1,w0,w3,w4,w2,w17,w152],[2,1,5,6,4,102,8,7,12,41,3,9,121,109,84,0]),([w54,w30,w1,w3,w5,w2,w6],[8,23,14,13,2,7,5,20,6,12,82,173,79,0]),([w1,w0,w3,w4,w149,w2],[97,9,4,5,8,1,90,21,32,83,91,6,0]),([w16,w30,w1,w3,w5,w2,w6],[14,23,4,8,5,13,12,82,20,7,19,6,79,89,0]),([w30,w1,w0,w3,w4,w2],[84,4,14,9,8,5,146,20,83,81,2,45,117]),([w92,w1,w0,w3,w4,w2],[84,4,14,9,8,5,10,23,122,81,2,83,85,0])]
noncomputable def s12_G6x16:=[([w1,w0,w3,w62,w2,w331],[102,2,8,5,15,25,37,27,23,4,3,7,100,78,6,12,18,79,80]),([w158,w1,w0,w3,w5,w2,w90],[15,8,13,12,3,2,6,80,5,27,34,79,77,100,0]),([w1,w0,w3,w18,w123,w2],[79,1,81,6,15,19,30,16,55,2,20,10,77,80]),([w23,w32,w1,w0,w3,w4,w2],[4,9,2,17,84,78,97,1,13,39,12,197,83,79,0]),([w10,w1,w0,w3,w4,w6],[78,1,2,8,18,5,103,3,9,85,23,98,79,0]),([w10,w1,w0,w3,w4,w17],[78,1,2,8,5,16,24,85,10,3,9,4,18,32,21,23,98,0]),([w40,w0,w3,w5,w2,w6,w63],[5,3,13,2,1,77,20,7,14,12,4,15,229,0]),([w64,w0,w3,w5,w2,w6],[93,14,29,13,2,19,3,6,12,25,4,87,80,1,82,77,0]),([w1,w64,w0,w3,w5,w2,w6],[5,13,3,2,19,25,4,12,87,80,82,0])]
noncomputable def s12_G6x17:=[([w12,w1,w0,w4,w2],[77,9,3,11,4,10,5,1,160,2,135,84,95,0]),([w12,w1,w0,w7,w5,w2,w6],[3,13,12,4,11,25,77,80,5,14,82]),([w20,w0,w3,w5,w2,w6],[93,14,29,13,8,2,3,12,25,4,77,82,80,0]),([w11,w32,w1,w0,w3,w4,w2],[21,7,4,8,3,16,10,84,111,1,79,13,39,23,78,77,0]),([w10,w1,w112,w0,w3,w4,w2],[2,7,1,10,9,3,103,78,121,16,5,33,109,0]),([w10,w1,w0,w118,w3,w4,w2],[1,6,2,9,101,78,18,129,12,3,81,0])]
noncomputable def s12_G6x18:=[([w175,w1,w0,w3,w4,w2],[84,4,78,1,17,6,14,2,13,10,7,3,85,77,81,185,0]),([w1,w0,w4,w2,w14],[134,7,3,6,77,2,11,18,5,83,81,191,0]),([w23,w9,w1,w0,w4,w2],[79,9,105,17,18,23,8,11,1,12,10,6,35,78,97,124,341,0]),([w23,w8,w1,w0,w4,w2],[105,9,4,95,23,38,10,1,11,5,35,97,83,135,113,79,0]),([w83,w1,w0,w3,w4,w2],[84,4,14,9,10,23,118,7,121,2,81,83,0]),([w1,w0,w143,w3,w4,w2],[97,9,16,23,8,81,10,2,1,6,4,166,78,83,0]),([w95,w1,w0,w3,w4,w2],[84,4,97,5,9,2,3,81,10,8,198,174,85,0]),([w1,w0,w3,w4,w15,w2,w6],[8,1,4,20,2,3,6,28,22,19,46,10,131,85,78,183,97,81,83,0]),([w1,w0,w3,w4,w15,w2,w17],[8,1,4,20,16,2,3,99,28,22,90,72,78,81,183,85,0]),([w1,w114,w0,w3,w4,w2],[84,4,118,17,24,7,32,223,81,14,94,0])]
noncomputable def s12_G6x19:=[([w1,w0,w3,w5,w101,w6],[88,82,3,19,5,8,14,13,301,1,0]),([w11,w1,w0,w3,w148,w2],[79,37,140,21,11,6,177,3,9,7,4,0]),([w11,w9,w1,w0,w4,w2],[79,3,87,134,21,6,7,9,1,15,4,83,78,286,0]),([w11,w8,w1,w0,w4,w2],[87,3,95,16,113,21,1,7,9,83,79,0]),([w1,w0,w3,w4,w2,w152],[84,4,2,9,14,5,6,121,3,109,8,7,24,90,159,102,103,0]),([w44,w1,w198,w0,w3,w5,w2],[3,9,14,4,13,11,1,80,25,2,79,127,0]),([w1,w0,w3,w53,w2],[90,1,9,4,15,122,14,155,8,5,80,83,78,0])]
noncomputable def s12_G6x20:=[([w10,w1,w0,w7,w3,w4,w2],[10,1,5,9,17,3,78,4,36,8,44,24,2,12,33,77,84,81,82,85,0]),([w10,w31,w1,w0,w3,w4,w2],[10,14,17,24,8,5,32,9,3,83,4,1,2,53,12,33,78,77,82,98,0]),([w9,w1,w0,w66,w5,w2],[79,25,17,3,13,4,15,8,2,235,288,1,27,21,80,77,133,0]),([w8,w1,w0,w66,w5,w2],[87,3,25,2,15,1,219,79,332,16,14,43,86,80,0]),([w155,w1,w0,w3,w4,w2],[84,78,2,111,5,18,1,13,4,39,6,7,77,0]),([w11,w1,w0,w3,w4,w22,w2],[1,4,7,21,3,14,10,16,84,2,44,8,23,15,83,140,136,0]),([w13,w1,w0,w3,w4,w15],[84,4,8,1,9,2,10,3,81,101,20,28,7,33,98,0])]
noncomputable def s12_G6x21:=[([w25,w1,w0,w3,w59,w5,w2],[6,7,3,1,5,15,13,4,27,87,25,11,99,100,0]),([w1,w0,w3,w61,w2],[234,12,6,7,15,1,115,4,17,92,11,148,0]),([w1,w0,w7,w3,w61,w2],[115,11,4,227,15,92,1,17,36,12,148,0]),([w133,w1,w0,w3,w4,w2],[117,23,81,16,10,6,1,9,2,339,5,18,78,0]),([w187,w1,w0,w3,w4,w2],[84,88,17,32,18,7,9,165,81,8,14,78,0]),([w23,w1,w0,w3,w4,w22,w2],[4,9,2,1,84,24,77,14,60,20,23,12,78,265,267,83,0]),([w1,w0,w4,w22,w2,w6],[5,7,136,3,77,18,10,12,1,2,21,14,8,4,94,116,109,0]),([w1,w0,w4,w2,w6,w63],[5,3,13,7,1,6,77,20,10,4,18,21,159,8,116,272,109,0]),([w10,w1,w201,w0,w3,w4,w2],[1,6,10,2,9,23,78,163,4,12,33,98,79,83,82,103,0])]
noncomputable def s12_G6x22:=[([w0,w7,w3,w4,w2,w33],[84,13,16,1,6,17,138,77,9,5,36,15,26,100,0]),([w103,w1,w0,w3,w5,w2,w14],[11,8,3,13,17,12,7,6,88,2,79,128,235,94,0]),([w267,w1,w0,w3,w5,w2],[79,140,1,11,3,15,13,17,6,7,19,21,89,0]),([w8,w0,w4,w2,w33],[109,5,2,84,16,11,14,77,9,1,6,8,134,80,0]),([w8,w32,w0,w4,w2],[5,9,4,2,77,23,84,14,8,1,179,7,6,78,0]),([w231,w1,w0,w3,w4,w2],[84,78,14,10,23,5,7,6,18,2,4,122,81,82]),([w1,w0,w118,w3,w4,w2],[84,8,101,1,23,2,18,9,20,81,6,54,83,78,139]),([w1,w0,w7,w4,w2,w6],[3,13,10,18,4,5,1,77,17,138,116,81,0]),([w31,w1,w0,w4,w2,w6],[19,116,14,165,8,77,5,17,1,6,22,4,83,0]),([w32,w0,w3,w4,w22,w2],[84,4,78,2,8,1,7,94,6,21,23,180,0]),([w1,w112,w0,w3,w4,w2],[84,103,5,18,7,2,136,14,15,78,94,121,0]),([w44,w1,w0,w5,w2,w6,w63],[2,3,13,6,1,77,5,7,20,80,229])]
noncomputable def s12_G6x23:=[([w26,w1,w0,w3,w5,w2],[87,110,3,6,19,13,5,11,25,1,15,9,86,0]),([w40,w0,w7,w3,w5,w2,w6],[3,1,17,8,13,12,4,5,25,77,37,15,82,80,0]),([w1,w0,w3,w5,w2,w6,w227],[3,13,2,1,5,6,7,12,88,8,20,4,15,132,80,87,0]),([w1,w0,w3,w5,w2,w322],[88,3,13,80,27,12,5,4,317,8,34,7]),([w161,w1,w0,w3,w5,w2],[87,81,14,5,11,3,15,13,1,12,21,80,0]),([w1,w0,w3,w5,w80,w6],[88,82,3,1,19,9,13,25,254,8,0]),([w1,w0,w3,w100,w2,w6],[129,6,20,14,17,3,19,8,25,4,12,92,82,131,0])]
noncomputable def s12_G6x24:=[([w11,w12,w1,w3,w5,w2],[87,3,1,13,2,16,4,11,38,7,133,132,203,80,34,0]),([w1,w0,w3,w5,w2,w91],[88,3,13,5,1,19,4,82,8,172,6,79,0]),([w1,w115,w0,w3,w5,w2],[117,82,3,19,6,17,13,298,8,14,25,4,0]),([w1,w282,w0,w3,w5,w2,w90],[8,13,19,27,3,80,5,6,20,2,79,77]),([w73,w1,w0,w3,w5,w2],[87,93,3,15,82,11,80,5,10,12,0]),([w169,w1,w0,w3,w5,w2],[87,110,3,13,80,5,11,9,4,0]),([w1,w0,w205,w3,w5,w2,w6],[3,17,13,114,1,12,4,82,31,26,80,22,113,0]),([w1,w0,w3,w4,w78,w2],[84,4,9,2,14,5,97,3,107,8,7,15,135,164,85,0]),([w248,w1,w0,w3,w5,w2],[140,15,5,13,9,3,11,14,4,1,87,333,21]),([w36,w1,w3,w4,w15,w2],[84,4,14,6,78,10,5,7,17,28,236,3,81,181,0])]
noncomputable def s12_G6x25:=[([w1,w117,w0,w3,w5,w2,w14],[12,8,3,13,25,5,11,6,2,79,7,77,128,89,0]),([w58,w1,w0,w4,w15,w2],[84,4,8,9,1,83,10,3,6,129,156,236,0]),([w1,w0,w76,w3,w5,w2],[114,3,25,13,11,17,8,37,4,19,309,310,86,0]),([w11,w1,w99,w3,w5,w2],[79,80,11,4,13,81,15,3,2,47,8,6,21,19,77]),([w9,w1,w0,w3,w37,w2],[92,47,25,287,11,8,7,4,79,1,15,31,83,80,0]),([w11,w1,w89,w3,w5,w2],[87,81,11,3,1,13,15,38,4,133,2,21,19,80,85]),([w8,w1,w0,w3,w37,w2],[92,38,3,25,109,11,1,48,19,15,16,34,4,79,81,83,0])]
noncomputable def s12_G6x26:=[([w164,w1,w0,w3,w5,w2],[87,3,2,80,12,184,15,13,6,1,10,0]),([w174,w1,w0,w3,w5,w2],[88,110,80,4,13,3,6,1,2,0]),([w1,w0,w3,w213,w2,w332],[102,47,82,6,12,5,1,8,11,27,7,83]),([w36,w1,w3,w18,w4,w2],[84,4,78,14,17,6,5,7,21,10,35,3,77,81,86,207,0]),([w36,w1,w0,w3,w4,w2,w69],[14,10,4,8,5,21,7,3,78,23,6,35,91,81,0]),([w1,w0,w3,w4,w2,w6,w42],[8,1,3,7,2,4,91,6,5,12,46,82,88,81,79,0]),([w1,w0,w3,w4,w2,w17,w128],[8,1,20,4,7,16,2,5,12,129,41,3,9,99,81,0])]
noncomputable def s12_G6x27:=[([w9,w111,w0,w3,w5,w2],[79,25,140,80,11,37,13,14,128,83,0]),([w1,w0,w3,w18,w4,w2,w17],[8,1,4,2,16,23,3,99,43,21,22,79,10,41,78,81]),([w1,w35,w0,w3,w4,w22,w2],[9,1,4,5,21,14,10,18,23,7,24,78,2,71,12,118,268]),([w36,w1,w0,w3,w4,w2,w6],[14,4,8,7,3,5,78,91,2,85,6,35,19,77,0]),([w36,w1,w0,w3,w4,w2,w17],[14,4,8,7,21,5,10,78,2,23,6,3,59,19,91,127]),([w30,w1,w0,w3,w4,w2,w6],[14,23,8,5,18,4,3,117,2,82,12,21,85,83,81,0]),([w92,w1,w0,w3,w4,w2,w17],[8,14,4,5,21,3,18,10,23,2,1,12,16,41,9,127,83,81,0]),([w30,w1,w3,w5,w2,w6,w42],[8,23,14,13,7,2,6,12,82,46,4,9,0])]
noncomputable def s12_G6x28:=[([w9,w1,w35,w0,w4,w2],[78,18,4,5,7,21,11,8,23,95,6,79,12,2,28,84,77,124,0]),([w8,w1,w35,w0,w4,w2],[130,9,95,23,5,18,21,1,11,78,7,2,28,84,113,0]),([w1,w0,w3,w66,w208,w5,w2],[3,16,7,4,2,1,13,79,30,27,21,15,133,99,0]),([w32,w1,w0,w4,w2,w6],[5,111,2,6,4,77,18,3,12,10,21,1,116,134,78,0]),([w1,w35,w0,w4,w2,w6],[91,1,8,4,5,12,18,21,130,7,2,3,28,78,122,85,146,0]),([w57,w36,w1,w0,w4,w2],[78,14,16,118,122,10,1,3,9,81,15,4,2,35,79,97]),([w40,w1,w0,w4,w2,w6],[5,3,7,77,111,2,18,10,19,12,21,1,8,4,116,275,0]),([w1,w47,w0,w4,w2,w6],[91,1,3,8,4,18,5,114,10,20,2,146,43,276,83,0]),([w1,w3,w18,w4,w2,w21],[88,81,8,22,119,1,2,7,9,90,82,78])]
noncomputable def s12_G6x29:=[([w170,w44,w1,w0,w3,w5,w2],[13,4,9,3,1,2,11,80,5,14,79,77,0]),([w16,w30,w1,w3,w5,w2],[117,23,82,81,4,14,9,8,7,80,20,45]),([w10,w1,w0,w3,w4,w22,w2],[2,7,1,9,10,24,78,121,109,4,5,3,33,77,0]),([w54,w30,w1,w3,w5,w2],[82,3,6,7,19,14,240,20,8,17,23,4,12,25,15,9,13,45,80,173,79,0])]
noncomputable def s12_G6x30:=[([w1,w0,w3,w19,w2],[131,6,1,7,90,16,17,92,15,4,83,80,0]),([w0,w3,w4,w22,w2,w33],[84,2,7,26,9,1,136,94,6,77,78,0]),([w57,w1,w0,w4,w15,w2],[8,1,9,2,97,16,101,3,78,79,15,4,28,81,83,99,129,0]),([w32,w0,w7,w3,w4,w2],[84,4,9,5,8,1,17,77,3,100,29,39,6,90,0]),([w1,w35,w0,w3,w4,w2,w33],[10,6,18,5,13,9,84,7,26,8,2,11,4,83,77,78,0]),([w30,w1,w3,w18,w5,w2,w6],[14,23,8,2,4,5,13,19,82,3,6,46,79,89,0]),([w20,w3,w5,w2,w21],[82,80,6,3,12,14,27,153,22,9,83,0]),([w110,w1,w0,w3,w4,w2],[84,4,102,5,2,9,111,1,8,0]),([w1,w0,w3,w4,w2,w226],[84,13,88,17,18,7,3,9,6,1,8,10,2,15,4,138,100,78,0]),([w9,w0,w4,w22,w2],[5,4,24,77,7,50,84,14,8,2,141,6,1,15,26,78,285,0]),([w1,w0,w120,w3,w4,w2],[84,4,130,17,13,3,7,83,1,10,78,94,85,0])]
noncomputable def s12_G6x31:=[([w0,w7,w3,w5,w2,w90],[100,80,13,4,77,3,27,5,8,6,34,86,0]),([w10,w9,w1,w0,w4,w2],[78,17,7,134,103,3,9,4,1,21,10,12,8,23,191,84,79,0]),([w10,w8,w1,w0,w4,w2],[103,5,9,3,2,10,1,113,23,78,4,21,14,7,95,84,85,0]),([w23,w1,w0,w3,w4,w2,w33],[9,6,2,18,84,13,17,5,16,26,8,20,11,4,79,77,323,0]),([w44,w1,w0,w4,w2],[109,7,6,2,84,4,1,9,11,5,10,77,0]),([w1,w0,w3,w37,w19,w2],[83,1,16,6,38,15,7,4,131,92,47,115,0]),([w10,w23,w1,w0,w3,w4,w2],[1,6,2,9,10,78,163,4,12,23,33,98,79,83,82,103,0]),([w1,w47,w3,w5,w2,w42],[82,3,1,19,8,13,25,4,20,5,2,43,12,14,75,79,80,256,0]),([w12,w1,w0,w3,w5,w2,w49],[1,2,13,3,5,11,9,6,12,132,34,24,16,4,80,77,0]),([w12,w1,w0,w5,w2,w6],[110,77,3,13,12,5,14,25,2,4,11,80,0]),([w10,w16,w1,w0,w3,w4,w2],[1,2,9,78,10,23,98,4,103,21,12,33,101,83,82,0])]
noncomputable def s12_G6x32:=[([w12,w20,w0,w3,w5,w2],[80,13,4,11,3,9,2,190,77,1,82,133,0]),([w1,w0,w76,w7,w3,w5,w2],[11,3,13,4,25,12,5,1,17,36,8,20,87,86,0]),([w176,w1,w0,w3,w5,w2,w6],[3,8,5,13,12,4,1,17,14,2,85,114,26,22,46,15,9,0]),([w16,w1,w0,w4,w2,w6],[91,3,1,77,2,4,8,119,6,22,45,144,81,0]),([w134,w1,w0,w3,w5,w2,w6],[14,23,20,13,12,25,19,4,1,117,2,3,15,80,86,0]),([w1,w0,w144,w3,w5,w2,w6],[8,3,13,1,4,12,7,2,77,26,5,82,46,15,9,89,79,0]),([w188,w1,w0,w3,w5,w2,w6],[2,32,5,4,8,13,12,25,19,88,1,3,15,80,0]),([w55,w1,w0,w3,w5,w6,w42],[1,3,8,13,4,7,2,12,82,25,79,89,0]),([w1,w197,w0,w3,w5,w2,w6],[5,3,13,14,12,4,117,19,17,8,6,22,15,80,0])]
noncomputable def s12_G6x33:=[([w11,w9,w7,w3,w5,w2],[87,13,11,3,1,8,17,31,199,6,200,147,2,29,14,15,37,128,114,133,0]),([w55,w1,w0,w3,w4,w2],[79,1,2,6,7,3,21,16,87,119,90,81,85,0]),([w73,w20,w0,w3,w5,w2],[93,80,13,11,5,15,2,4,30,6,10,77,0]),([w173,w1,w0,w3,w4,w2],[91,88,3,6,2,1,4,81,7,9,85]),([w13,w1,w0,w3,w4,w2],[101,6,1,7,23,17,84,32,10,104,83,81,98,0]),([w23,w1,w0,w4,w2,w6],[91,1,8,18,17,12,4,20,105,10,5,3,85,35,81,77,144,237,0]),([w54,w1,w0,w4,w2,w6],[91,1,3,8,17,18,4,87,10,5,7,45,101,85,119,77,83,0])]
noncomputable def s12_G6x34:=[([w11,w12,w1,w7,w3,w5,w2],[13,1,16,4,17,38,3,11,80,2,7,14,77,128,0]),([w1,w0,w60,w4,w2],[77,9,90,4,1,19,6,306,5,2,232,79,0]),([w1,w3,w4,w15,w2,w21],[84,8,1,9,22,2,101,7,211,6,81,10,70,4,78]),([w130,w1,w0,w3,w4,w2],[91,6,2,1,7,4,9,84,13,81,17,77,0]),([w9,w0,w7,w4,w2],[9,4,5,11,3,77,1,8,112,10,29,6,192,14,15,26,145,233,0]),([w11,w1,w7,w3,w4,w2],[87,3,16,21,13,17,1,5,138,90,7,2,9,15,4,114,199,0]),([w241,w1,w0,w3,w37,w2],[92,83,1,260,6,48,4,15,7,3,206,90])]
noncomputable def s12_G6x35:=[([w87,w0,w7,w3,w5,w2],[147,13,4,11,3,9,77,1,230,31,5,48,133,0]),([w12,w0,w3,w5,w2,w33],[80,13,16,26,2,3,1,6,77,249,132,8,5,0]),([w26,w1,w0,w7,w3,w5,w2],[3,11,13,4,25,12,5,1,17,15,9,36,14,2,114,86,137,0]),([w12,w1,w0,w7,w4,w2],[84,4,11,9,77,5,10,3,14,17,135,160,0]),([w20,w0,w3,w4,w2],[77,4,9,13,3,1,2,6,90,93,84,5,0]),([w1,w111,w0,w3,w4,w2],[84,4,87,13,17,3,9,83,7,1,10,78,138,0]),([w0,w7,w3,w5,w2,w14],[31,13,11,3,5,8,26,6,77,17,291,128,228,89,0]),([w44,w1,w0,w4,w2,w33],[84,11,77,5,2,3,16,9,109,0]),([w1,w0,w3,w207,w5,w2],[88,3,82,1,19,9,32,8,245,4,80,0]),([w28,w0,w3,w4,w2],[8,2,4,9,5,1,90,93,3,84,13,6,105,0]),([w1,w28,w0,w3,w4,w2],[84,4,105,5,9,10,3,83,82,135,85,90,0])]
noncomputable def s12_D6:=(BN (BN (BN (BN (BL s12_G6x0) (BN (BL s12_G6x1) (BL s12_G6x2))) (BN (BN (BL s12_G6x3) (BN (BL s12_G6x4) (BL s12_G6x5))) (BN (BL s12_G6x6) (BL s12_G6x7)))) (BN (BN (BL s12_G6x8) (BN (BN (BL s12_G6x9) (BL s12_G6x10)) (BL s12_G6x11))) (BN (BN (BL s12_G6x12) (BL s12_G6x13)) (BN (BL s12_G6x14) (BL s12_G6x15))))) (BN (BN (BN (BN (BN (BL s12_G6x16) (BL s12_G6x17)) (BN (BL s12_G6x18) (BL s12_G6x19))) (BN (BN (BL s12_G6x20) (BL s12_G6x21)) (BL s12_G6x22))) (BN (BN (BL s12_G6x23) (BL s12_G6x24)) (BN (BL s12_G6x25) (BN (BL s12_G6x26) (BL s12_G6x27))))) (BN (BN (BN (BL s12_G6x28) (BL s12_G6x29)) (BL s12_G6x30)) (BN (BN (BL s12_G6x31) (BN (BL s12_G6x32) (BL s12_G6x33))) (BN (BL s12_G6x34) (BL s12_G6x35))))))
set_option maxHeartbeats 0 in theorem s12_C6x0 : K true s12_T s12_t 5 s12_D5 s12_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x1 : K true s12_T s12_t 5 s12_D5 s12_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x2 : K true s12_T s12_t 5 s12_D5 s12_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x3 : K true s12_T s12_t 5 s12_D5 s12_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x4 : K true s12_T s12_t 5 s12_D5 s12_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x5 : K true s12_T s12_t 5 s12_D5 s12_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x6 : K true s12_T s12_t 5 s12_D5 s12_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x7 : K true s12_T s12_t 5 s12_D5 s12_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x8 : K true s12_T s12_t 5 s12_D5 s12_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x9 : K true s12_T s12_t 5 s12_D5 s12_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x10 : K true s12_T s12_t 5 s12_D5 s12_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x11 : K true s12_T s12_t 5 s12_D5 s12_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x12 : K true s12_T s12_t 5 s12_D5 s12_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x13 : K true s12_T s12_t 5 s12_D5 s12_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x14 : K true s12_T s12_t 5 s12_D5 s12_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x15 : K true s12_T s12_t 5 s12_D5 s12_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x16 : K true s12_T s12_t 5 s12_D5 s12_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x17 : K true s12_T s12_t 5 s12_D5 s12_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x18 : K true s12_T s12_t 5 s12_D5 s12_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x19 : K true s12_T s12_t 5 s12_D5 s12_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x20 : K true s12_T s12_t 5 s12_D5 s12_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x21 : K true s12_T s12_t 5 s12_D5 s12_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x22 : K true s12_T s12_t 5 s12_D5 s12_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x23 : K true s12_T s12_t 5 s12_D5 s12_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x24 : K true s12_T s12_t 5 s12_D5 s12_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x25 : K true s12_T s12_t 5 s12_D5 s12_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x26 : K true s12_T s12_t 5 s12_D5 s12_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x27 : K true s12_T s12_t 5 s12_D5 s12_G6x27 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x28 : K true s12_T s12_t 5 s12_D5 s12_G6x28 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x29 : K true s12_T s12_t 5 s12_D5 s12_G6x29 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x30 : K true s12_T s12_t 5 s12_D5 s12_G6x30 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x31 : K true s12_T s12_t 5 s12_D5 s12_G6x31 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x32 : K true s12_T s12_t 5 s12_D5 s12_G6x32 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x33 : K true s12_T s12_t 5 s12_D5 s12_G6x33 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x34 : K true s12_T s12_t 5 s12_D5 s12_G6x34 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C6x35 : K true s12_T s12_t 5 s12_D5 s12_G6x35 = true := rfl
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LN (LL s12_B s12_W s12_I5 s12_C6x1) (LL s12_B s12_W s12_I5 s12_C6x2))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x3) (LN (LL s12_B s12_W s12_I5 s12_C6x4) (LL s12_B s12_W s12_I5 s12_C6x5))) (LN (LL s12_B s12_W s12_I5 s12_C6x6) (LL s12_B s12_W s12_I5 s12_C6x7)))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x8) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x9) (LL s12_B s12_W s12_I5 s12_C6x10)) (LL s12_B s12_W s12_I5 s12_C6x11))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x12) (LL s12_B s12_W s12_I5 s12_C6x13)) (LN (LL s12_B s12_W s12_I5 s12_C6x14) (LL s12_B s12_W s12_I5 s12_C6x15))))) (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x16) (LL s12_B s12_W s12_I5 s12_C6x17)) (LN (LL s12_B s12_W s12_I5 s12_C6x18) (LL s12_B s12_W s12_I5 s12_C6x19))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x20) (LL s12_B s12_W s12_I5 s12_C6x21)) (LL s12_B s12_W s12_I5 s12_C6x22))) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x23) (LL s12_B s12_W s12_I5 s12_C6x24)) (LN (LL s12_B s12_W s12_I5 s12_C6x25) (LN (LL s12_B s12_W s12_I5 s12_C6x26) (LL s12_B s12_W s12_I5 s12_C6x27))))) (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x28) (LL s12_B s12_W s12_I5 s12_C6x29)) (LL s12_B s12_W s12_I5 s12_C6x30)) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x31) (LN (LL s12_B s12_W s12_I5 s12_C6x32) (LL s12_B s12_W s12_I5 s12_C6x33))) (LN (LL s12_B s12_W s12_I5 s12_C6x34) (LL s12_B s12_W s12_I5 s12_C6x35))))))
noncomputable def s12_G7x0:=[([w1,w0,w3,w68,w2],[77,85,1,8,2,7,9,16,12,21,86,89,0]),([w1,w3,w18,w5,w2,w21],[80,13,81,8,120,19,2,7,1,6,86,21,3,9,22,77,0]),([w1,w0,w3,w5,w2,w226],[80,11,13,125,296,6,7,25,1,17,2,10,12,4,88,82,0]),([w1,w0,w65,w3,w5,w2],[80,77,13,4,81,8,16,12,1,2,10,15,3,96,0]),([w133,w1,w0,w3,w5,w2],[81,27,16,6,80,23,243,1,25,5,2,13,20,77,0]),([w94,w1,w0,w3,w5,w2],[80,77,4,318,32,5,13,12,8,34,10,15,89,86,96,0]),([w187,w1,w0,w3,w5,w2],[80,82,19,32,244,5,7,8,14,49,10,25,9,77,89,86,0]),([w11,w34,w1,w0,w3,w5,w2],[79,111,80,27,4,7,15,13,1,11,34,3,86,77,0]),([w1,w0,w284,w3,w5,w2],[80,77,13,16,12,81,8,120,1,21])]
noncomputable def s12_G7x1:=[([w9,w1,w0,w3,w5,w2,w21],[88,80,25,13,11,178,154,8,1,6,7,82,85,79,0]),([w8,w1,w0,w3,w5,w2,w21],[88,80,13,11,3,9,178,151,1,14,8,7,19,4,82,0]),([w192,w0,w3,w5,w2],[77,94,86,1,6,2,3,7,12,11,13,14,10]),([w1,w0,w3,w5,w2,w6,w42],[8,13,3,1,2,19,4,25,12,237,82,7,88,17,6,80,5,46,169,120,0]),([w16,w1,w0,w3,w5,w2,w33],[80,82,77,16,11,9,329,17,3,2,10,12,13,0]),([w1,w0,w3,w4,w2,w6],[77,85,2,5,6,1,3,18,8,4,82,90,0]),([w1,w0,w3,w4,w2,w17],[8,2,85,1,5,102,18,3,10,16,21,23,6,9,90,0])]
noncomputable def s12_G7x2:=[([w11,w1,w7,w3,w5,w2],[15,3,125,201,11,86,16,4,37,87,13,2,17,38,10,80,0]),([w1,w0,w3,w5,w2,w63],[80,77,5,13,159,27,20,7,3,1,6,8,11]),([w20,w0,w3,w5,w2],[209,14,5,4,9,86,3,6,11,2,12,13,77,80,10,82,0]),([w1,w20,w0,w3,w5,w2],[80,77,4,11,13,5,209,3,10,12,86,96,0]),([w1,w111,w0,w3,w5,w2],[80,11,13,4,125,281,1,9,86,10,3,77,0]),([w0,w3,w39,w5,w2,w33],[80,77,2,13,1,27,12,3,7,9,16,121,20,14,94]),([w11,w1,w0,w3,w39,w5,w2],[87,80,13,27,336,214,1,12,3,2,15,31,11,79,0]),([w1,w0,w3,w62,w2],[77,5,9,4,27,3,37,6,2,12,111,7,80,86,0]),([w1,w0,w3,w4,w15,w2],[8,9,1,4,2,84,97,10,90,3,101,17,6,81,20,28,5,210,182,85,0]),([w57,w1,w0,w4,w2],[77,2,9,3,85,8,1,7,16,21,10,4,82,0])]
noncomputable def s12_G7x3:=[([w1,w0,w3,w121,w5,w2],[80,13,30,77,290,27,5,12,31,1,8,11,3,96,0]),([w55,w1,w0,w3,w5,w2],[120,3,6,7,12,139,1,80,13,87,17,19,79,21,86,0]),([w173,w1,w0,w3,w5,w2],[82,3,6,17,7,215,14,4,9,80,11,88,10,0]),([w1,w0,w3,w5,w2,w29],[77,94,5,3,151,2,19,13,6,1,16,9,11,86,89,0]),([w1,w0,w3,w4,w2,w21],[8,85,1,7,84,10,9,88,18,91,21,6,90,89,82,0]),([w0,w7,w3,w5,w2,w33],[80,11,13,125,253,16,6,5,26,1,77,17,10,86,0]),([w41,w0,w3,w5,w2,w33],[80,27,23,77,307,2,7,13,6,12,5,1,96,82])]
noncomputable def s12_G7x4:=[([w1,w0,w3,w18,w5,w2,w6],[77,3,13,25,1,2,8,120,144,82,4,89,79,86,0]),([w30,w1,w0,w3,w5,w2,w6],[8,3,222,14,12,13,20,25,4,169,19,1,117,23,5,82,80,2,120,0]),([w1,w0,w3,w213,w2],[77,86,9,21,3,1,12,6,16,20,7,82,83,0]),([w1,w0,w3,w37,w2],[85,6,1,11,15,16,4,7,47,86,77,83,80,0]),([w40,w1,w0,w3,w5,w2],[80,111,20,32,2,77,5,13,1,8,34,7,10,12]),([w34,w0,w7,w3,w5,w2],[80,4,77,13,233,37,27,3,11,5,34,8,6,12,86,0]),([w1,w0,w3,w5,w2,w319],[77,3,2,13,1,308,6,7,27,89,82,16,15,12]),([w1,w0,w3,w18,w4,w2],[77,9,3,16,1,6,2,90,143,119,4,81,86,79,0]),([w36,w1,w0,w3,w4,w2],[14,4,9,6,10,84,7,118,5,90,21,3,122,81,143,35,78,0])]
noncomputable def s12_G7x5:=[([w55,w1,w0,w3,w18,w5,w2],[79,1,80,19,13,15,3,81,6,2,55,7,21,82,86,0]),([w1,w7,w3,w5,w2,w21],[80,11,13,125,315,7,1,5,12,62,10,22,9,17,3,86,77,0]),([w31,w1,w3,w5,w2,w21],[80,82,19,6,300,3,7,14,28,2,10,22,9,89,86,96,0]),([w1,w0,w7,w3,w4,w2],[77,9,4,3,13,10,17,81,1,90,5,138,0]),([w31,w1,w0,w3,w4,w2],[77,90,32,24,8,4,14,17,6,165,1,5,83,0]),([w1,w0,w3,w5,w2,w42],[80,13,4,81,8,12,120,1,7,2,5,21,9,3,16,82,0]),([w54,w1,w0,w3,w5,w2,w6],[82,3,1,19,129,8,17,13,25,4,87,12,120,5,77,0]),([w1,w0,w3,w4,w2,w33],[77,5,13,2,18,85,6,84,10,9,16,80,90,0]),([w1,w0,w3,w5,w2,w80],[82,3,6,12,17,7,257,14,88,11,27,9,80,86,0]),([w16,w1,w0,w3,w5,w2,w6],[82,3,77,1,2,183,8,4,120,13,6,22,0]),([w1,w0,w4,w2,w6],[85,6,7,3,5,1,10,77,8,18,2,21,4,82,0]),([w10,w1,w0,w3,w4,w2],[85,6,7,1,2,103,3,10,9,78,5,21,23,4,90,0])]
noncomputable def s12_G7x6:=[([w40,w1,w0,w3,w5,w2,w6],[111,20,77,2,3,13,19,25,5,12,32,4,1,8,80,82,0]),([w1,w47,w0,w3,w5,w2,w6],[82,3,1,19,5,8,13,25,4,252,114,12,2,169,96,0]),([w1,w0,w3,w5,w2,w101],[82,3,6,12,5,226,7,14,88,11,17,80,10,0]),([w11,w9,w1,w0,w3,w5,w2],[79,140,11,154,3,19,13,1,31,6,7,86,80,77,85,0]),([w8,w0,w3,w5,w2,w33],[77,5,3,13,94,2,151,80,16,14,1,26,6,8,11,154,0]),([w11,w8,w1,w0,w3,w5,w2],[87,3,133,16,19,1,151,140,34,7,80,79,0]),([w11,w1,w3,w18,w5,w2],[1,3,6,206,120,86,4,87,63,19,13,80,5,47,7,79,0]),([w12,w1,w0,w3,w5,w2],[77,135,4,9,14,13,3,11,2,132,89,34,86,133,0]),([w25,w1,w0,w3,w5,w2],[125,3,12,6,7,242,15,87,1,13,17,80,11,4,10,82,0])]
noncomputable def s12_G7x7:=[([w30,w1,w0,w3,w5,w2],[80,4,23,12,14,81,222,8,2,5,21,9,86,0]),([w1,w0,w3,w66,w5,w2],[120,3,6,7,279,1,86,16,4,87,15,17,14,21,80,79,0]),([w1,w0,w3,w5,w2,w324],[77,86,3,15,250,8,6,20,7,13,11,12,36,10]),([w1,w0,w99,w3,w5,w2],[80,77,4,11,13,81,8,3,17,21,19,96,0]),([w1,w0,w89,w3,w5,w2],[80,77,4,11,13,5,94,3,21,19,86,96,0]),([w1,w0,w283,w3,w5,w2],[80,77,4,11,13,125,5,94,10,3,86]),([w1,w0,w3,w211,w2],[77,3,9,4,15,5,1,10,6,20,81,7,90,14,19,248,0]),([w32,w1,w0,w3,w4,w2],[77,5,4,9,2,10,23,84,111,6,7,1,90,78,170,0]),([w1,w35,w0,w3,w4,w2],[90,1,18,6,21,9,130,5,23,91,83,7,2,182,28,78,85,0]),([w16,w1,w3,w5,w2,w21],[82,3,6,12,211,7,14,88,22,11,17,80,5,9,10,86,0]),([w1,w0,w3,w4,w22,w2],[77,5,9,4,2,7,23,84,1,24,10,136,94,14,8,90,0])]
noncomputable def s12_G7x8:=[([w1,w0,w3,w5,w2,w90],[111,77,3,5,2,13,6,27,4,80,34,7,86,0]),([w1,w0,w3,w5,w2,w6,w63],[77,5,3,13,7,25,19,20,159,12,1,6,4,80,8,220,82,151,0]),([w1,w0,w7,w3,w5,w2,w6],[77,3,13,17,25,4,12,38,1,82,311,80,19,125,0]),([w31,w1,w0,w3,w5,w2,w6],[82,32,77,6,17,299,4,14,5,8,13,1,19,22,96,0]),([w44,w1,w0,w3,w5,w2],[109,77,3,2,5,13,6,4,80,1,11,9,86,0]),([w1,w0,w3,w60,w5,w2],[77,174,9,4,1,3,6,82,2,19,32,13,86,79,0]),([w1,w0,w3,w5,w2,w320],[77,3,5,13,15,246,7,1,6,12,82,89,4,21])]
noncomputable def s12_G7x9:=[([w1,w0,w3,w148,w2],[77,94,21,5,3,9,4,37,6,11,7,177,19,86,96,0]),([w1,w0,w3,w299,w2],[77,25,94,5,15,85,11,4,37,14,89,86]),([w1,w0,w3,w5,w2,w327],[82,77,3,19,5,6,7,27,319]),([w23,w1,w0,w3,w4,w2],[90,9,1,6,4,17,105,10,23,91,83,143,5,20,35,77,85,0]),([w12,w1,w0,w7,w3,w5,w2],[80,13,4,77,3,11,9,135,5,14,132,0]),([w25,w1,w0,w7,w3,w5,w2],[80,11,13,4,125,242,15,5,1,87,3,36,17,10,12,82,0]),([w9,w1,w0,w4,w2],[77,17,18,3,11,7,8,21,4,9,134,1,10,15,6,170,0]),([w8,w1,w0,w4,w2],[77,5,9,3,11,4,21,1,2,7,113,8,10,14,106,0]),([w16,w1,w0,w3,w4,w2],[77,90,9,3,1,4,6,2,91,21,143,83,85,0]),([w11,w1,w0,w3,w4,w2],[90,1,85,6,21,3,87,16,7,4,9,0])]
noncomputable def s12_G7x10:=[([w9,w0,w7,w3,w5,w2],[77,327,4,9,13,3,37,31,11,128,6,14,15,26,86,147,200,0]),([w159,w0,w7,w3,w5,w2],[77,4,313,125,11,15,3,13,8,37,80,5,62,6,10,82]),([w44,w1,w0,w3,w5,w2,w33],[80,109,13,7,77,2,3,5,11,25,0]),([w1,w0,w3,w5,w2,w14],[77,94,5,25,12,3,7,13,154,19,8,86,89,0])]
noncomputable def s12_D7:=(BN (BN (BN (BL s12_G7x0) (BL s12_G7x1)) (BN (BN (BL s12_G7x2) (BL s12_G7x3)) (BL s12_G7x4))) (BN (BN (BL s12_G7x5) (BL s12_G7x6)) (BN (BL s12_G7x7) (BN (BL s12_G7x8) (BN (BL s12_G7x9) (BL s12_G7x10))))))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x2 : K true s12_T s12_t 6 s12_D6 s12_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x3 : K true s12_T s12_t 6 s12_D6 s12_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x4 : K true s12_T s12_t 6 s12_D6 s12_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x5 : K true s12_T s12_t 6 s12_D6 s12_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x6 : K true s12_T s12_t 6 s12_D6 s12_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x7 : K true s12_T s12_t 6 s12_D6 s12_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x8 : K true s12_T s12_t 6 s12_D6 s12_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x9 : K true s12_T s12_t 6 s12_D6 s12_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x10 : K true s12_T s12_t 6 s12_D6 s12_G7x10 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LN (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1)) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x2) (LL s12_B s12_W s12_I6 s12_C7x3)) (LL s12_B s12_W s12_I6 s12_C7x4))) (LN (LN (LL s12_B s12_W s12_I6 s12_C7x5) (LL s12_B s12_W s12_I6 s12_C7x6)) (LN (LL s12_B s12_W s12_I6 s12_C7x7) (LN (LL s12_B s12_W s12_I6 s12_C7x8) (LN (LL s12_B s12_W s12_I6 s12_C7x9) (LL s12_B s12_W s12_I6 s12_C7x10))))))
noncomputable def s12_G8x0:=[([w1,w0,w3,w39,w5,w2],[77,5,9,3,15,338,13,4,1,27,7,14,31,8,337,12,86,94,80,0]),([w57,w1,w0,w3,w5,w2],[77,85,8,1,3,2,9,13,19,16,4,12,86,0]),([w16,w1,w0,w3,w5,w2],[86,3,9,1,210,27,6,77,17,12,13,11,4,15,69,82,143,96,0]),([w11,w1,w0,w3,w5,w2],[85,86,1,15,3,6,13,7,16,4,11,9,10,77,0]),([w34,w1,w0,w3,w5,w2],[77,2,4,170,8,3,9,27,13,7,1,5,15,34,6,111,12,86,94,80,0]),([w24,w1,w0,w3,w5,w2],[77,3,9,15,86,278,8,12,13,1,5,36,11,6,7,2,10,96,0]),([w1,w0,w7,w3,w5,w2],[11,3,9,4,13,189,15,77,1,17,86,80,12,125,36,10,0]),([w41,w1,w0,w3,w5,w2],[77,23,16,15,282,12,1,9,3,2,7,86,5,27,53,11,13,89,189,96,0]),([w31,w1,w0,w3,w5,w2],[86,19,32,24,304,15,14,6,77,17,9,4,13,1,53,80,10,189,96,82,0]),([w1,w46,w0,w3,w5,w2],[77,25,86,1,320,3,6,2,15,55,7,5,10,12,82,96,0]),([w1,w0,w3,w5,w2,w33],[85,7,12,3,11,13,2,6,80,77,5,16,10,25,86,0])]
noncomputable def s12_G8x1:=[([w1,w0,w3,w18,w5,w2],[8,3,9,143,1,4,77,63,13,17,19,16,86,80,6,120,55,0]),([w1,w0,w3,w5,w2,w21],[85,14,12,3,6,7,13,11,80,1,24,86,77,15,10,25,82,0]),([w1,w0,w3,w4,w2],[8,5,9,4,1,2,10,3,77,85,6,21,7,86,0]),([w1,w0,w3,w5,w2,w6],[85,14,20,8,3,2,13,77,19,12,25,1,4,5,86,0]),([w9,w1,w0,w3,w5,w2],[77,17,25,94,3,8,13,4,19,11,7,1,15,31,6,154,86,106,0]),([w8,w1,w0,w3,w5,w2],[77,5,3,9,94,4,13,1,19,11,7,8,15,14,34,151,86,0]),([w159,w1,w0,w3,w5,w2],[77,5,94,15,3,96,4,6,11,13,24,9,10,86,106,0]),([w38,w1,w0,w3,w5,w2],[77,4,8,182,14,9,3,13,15,1,20,7,86,2,6,69,21,19,89,143,96,0])]
noncomputable def s12_D8:=(BN (BL s12_G8x0) (BL s12_G8x1))
set_option maxHeartbeats 0 in theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C8x1 : K true s12_T s12_t 7 s12_D7 s12_G8x1 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LN (LL s12_B s12_W s12_I7 s12_C8x0) (LL s12_B s12_W s12_I7 s12_C8x1))
noncomputable def s12_G9x0:=[([w1,w0,w3,w5,w2],[8,2,11,3,4,106,9,1,13,5,15,96,6,7,12,10,0])]
noncomputable def s12_D9:=(BL s12_G9x0)
theorem s12_C9x0 : K true s12_T s12_t 8 s12_D8 s12_G9x0 = true := rfl
theorem s12_I9 : LevelNT true s12_T 9 s12_D9 := (LL s12_B s12_W s12_I8 s12_C9x0)
theorem s12_L : LowN true s12_R s12_T 10 := lowSearchT s12_B s12_I9 48 (rfl)
def stop_T : Nat := 0xe000c995433fc000e000c995433fc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,3,19),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,10,[1,4,3,2,5])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) stop_B s12_B s12_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def stop_t : Tabs := (1,0,stop_C.map (mkCut true stop_Z),RE,RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D9 : BTree StP := BL []
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := levelEmpty
noncomputable def stop_G10x0:=[([w1,w0,w3,w5,w2,w334],[1])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (3940703785989116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 72693154210439518758976067202200572
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨2, by omega⟩ ⟨19, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨19, by omega⟩ ⟨51, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨51, by omega⟩ ⟨55, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨2, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨19, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨51, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨55, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 14]⟩, ⟨.not, [10]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127427__k13

theorem PEqualNP.Outside.V_meta_127427__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3940703785989116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3940703785989116 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127427__k13.Main.upper, PEqualNP.Outside.V_meta_127427__k13.LB.lower⟩

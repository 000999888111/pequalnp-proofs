import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127846__k13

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
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w2:=0xffff0000ffff0000ffff0000ffff0000
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xcccccccccccccccccccccccccccccccc
def w5:=0x33003300330033003300330033003300
def w6:=0xff000000ff000000ff000000ff000000
def w7:=0xaaaa0000aaaa0000aaaa0000aaaa
def w8:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w9:=0xf000f000f000f000f000f000f000f00
def w10:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w11:=0xaaaa0000aaaa0000aaaa0000aaaa0000
def w12:=0xff000000ff000000ff000000ff00
def w13:=0xff000000ff000000ff000000ff0000
def w14:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w15:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w16:=0xf000f000f000f000f000f000f000f000
def w17:=0x55005500550055005500550055005500
def w18:=0xffccffccffccffccffccffccffccffcc
def w19:=0xcccc4444cccc4444cccc4444cccc4444
def w20:=0xfafafafafafafafafafafafafafafafa
def w21:=0x5500ff005500ff005500ff005500ff00
def w22:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w23:=0xaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
def w24:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w25:=0xffffff00ffffff00ffffff00ffffff00
def w26:=0xffffffff00000000ffffffff00000000
def w27:=0xcccc0000cccc0000cccc0000cccc0000
def w28:=0xffaaff00ffaaff00ffaaff00ffaaff00
def w29:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w30:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa
def w31:=0x33330000333300003333000033330000
def w32:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w33:=0x5050f0f05050f0f05050f0f05050f0f0
def w34:=0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa
def w35:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w36:=0xffaa0000ffaa0000ffaa0000ffaa0000
def w37:=0xf0f00000f0f00000f0f00000f0f0
def w38:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w39:=0x55550000555500005555000055550000
def w40:=0xcccceeeecccceeeecccceeeecccceeee
def w41:=0xeeaacc00eeaacc00eeaacc00eeaacc00
def w42:=0xf000f0f0f000f0f0f000f0f0f000f0f0
def w43:=0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0
def w44:=0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0
def w45:=0xee00cc00ee00cc00ee00cc00ee00cc00
def w46:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w47:=0xcccc0000cccc0000cccc0000cccc
def w48:=0xaa00aaaaaa00aaaaaa00aaaaaa00aaaa
def w49:=0xcceecceecceecceecceecceecceeccee
def w50:=0xccff0000ccff0000ccff0000ccff0000
def w51:=0xccffccccccffccccccffccccccffcccc
def w52:=0xeeee0000eeee0000eeee0000eeee0000
def w53:=0xff005500ff005500ff005500ff005500
def w54:=0xff550000ff550000ff550000ff550000
def w55:=0xffffccccffffccccffffccccffffcccc
def w56:=0xeeeecccceeeecccceeeecccceeeecccc
def w57:=0xf0f00000f0f00000f0f00000f0f0000
def w58:=0x30303030303030303030303030303030
def w59:=0xfcfcf4f4fcfcf4f4fcfcf4f4fcfcf4f4
def w60:=0x22222222222222222222222222222222
def w61:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w62:=0xaa00ff00aa00ff00aa00ff00aa00ff00
def w63:=0xbbaa3300bbaa3300bbaa3300bbaa3300
def w64:=0xcc00ff00cc00ff00cc00ff00cc00ff00
def w65:=0xf0ff0000f0ff0000f0ff0000f0ff0000
def w66:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w67:=0xffcc5544ffcc5544ffcc5544ffcc5544
def w68:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w69:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w70:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w71:=0xf0f00000f0f00000f0f00000f0f00000
def w72:=0xfc00f000fc00f000fc00f000fc00f000
def w73:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w74:=0xff55ff00ff55ff00ff55ff00ff55ff00
def w75:=0xfff00000fff00000fff00000fff00000
def w76:=0xfffff0f0fffff0f0fffff0f0fffff0f0
def w77:=0x4444cccc4444cccc4444cccc4444cccc
def w78:=0x55aa55aa55aa55aa55aa55aa55aa55aa
def w79:=0x55ff000055ff000055ff000055ff0000
def w80:=0x88888888888888888888888888888888
def w81:=0xf500f500f500f500f500f500f500f500
def w82:=0xffccff44ffccff44ffccff44ffccff44
def w83:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w84:=0xf000f000f000f000f000f000f000f0
def w85:=0xffff0000ffff0000ffff0000ffff00
def w86:=0x1100ff001100ff001100ff001100ff00
def w87:=0x3300ff003300ff003300ff003300ff00
def w88:=0x33223322332233223322332233223322
def w89:=0x33333300333333003333330033333300
def w90:=0x33aa33aa33aa33aa33aa33aa33aa33aa
def w91:=0x50505050505050505050505050505050
def w92:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w93:=0xccffcc00ccffcc00ccffcc00ccffcc00
def w94:=0xcfcc0f00cfcc0f00cfcc0f00cfcc0f00
def w95:=0xfc00f400fc00f400fc00f400fc00f400
def w96:=0xfcfc0000fcfc0000fcfc0000fcfc0000
def w97:=0xff00cc00ff00cc00ff00cc00ff00cc00
def w98:=0xff00ffaaff00ffaaff00ffaaff00ffaa
def w99:=0xff00fff0ff00fff0ff00fff0ff00fff0
def w100:=0xaa000000aa000000aa000000aa0000
def w101:=0xf00ff000f00ff000f00ff000f00ff00
def w102:=0x3300bb003300bb003300bb003300bb00
def w103:=0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa
def w104:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w105:=0xaaff0000aaff0000aaff0000aaff0000
def w106:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w107:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w108:=0xcc00cccccc00cccccc00cccccc00cccc
def w109:=0xccaaccaaccaaccaaccaaccaaccaaccaa
def w110:=0xce00ce00ce00ce00ce00ce00ce00ce00
def w111:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w112:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w113:=0xf300f300f300f300f300f300f300f300
def w114:=0xfa00fa00fa00fa00fa00fa00fa00fa00
def w115:=0xfcccf000fcccf000fcccf000fcccf000
def w116:=0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
def w117:=0xffaaff0affaaff0affaaff0affaaff0a
def w118:=0xffff3300ffff3300ffff3300ffff3300
def w119:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w120:=0xff00cc00ff00cc00ff00cc00ff00cc
def w121:=0x300ff000300ff000300ff000300ff00
def w122:=0x1010f0f01010f0f01010f0f01010f0f0
def w123:=0x11003300110033001100330011003300
def w124:=0x2222aaaa2222aaaa2222aaaa2222aaaa
def w125:=0x33ff000033ff000033ff000033ff0000
def w126:=0x550055005f005f00550055005f005f00
def w127:=0xaa000000aa000000aa000000aa000000
def w128:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w129:=0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
def w130:=0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa
def w131:=0xbb003300bb003300bb003300bb003300
def w132:=0xcccc00cccccc00cccccc00cccccc00cc
def w133:=0xccccffccccccffccccccffccccccffcc
def w134:=0xcececececececececececececececece
def w135:=0xeeeececeeeeececeeeeececeeeeecece
def w136:=0xf000ff00f000ff00f000ff00f000ff00
def w137:=0xfafa0000fafa0000fafa0000fafa0000
def w138:=0xff003300ff003300ff003300ff003300
def w139:=0xff00f000ff00f000ff00f000ff00f000
def w140:=0xff50ff50ff50ff50ff50ff50ff50ff50
def w141:=0xffccccccffccccccffccccccffcccccc
def w142:=0xffffffffa0a0a0a0ffffffffa0a0a0a0
def w143:=0xfffffffff0f0f0f0fffffffff0f0f0f0
def w144:=0xcccccc00cccccc00cccccc00cccccc
def w145:=0xff00aa00ff00aa00ff00aa00ff00aa
def w146:=0xa00aaaa0a00aaaa0a00aaaa0a00aaaa
def w147:=0xa0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa
def w148:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w149:=0x3000f0f03000f0f03000f0f03000f0f0
def w150:=0x33223300332233003322330033223300
def w151:=0x33303330333033303330333033303330
def w152:=0x44444444444444444444444444444444
def w153:=0x5500f5005500f5005500f5005500f500
def w154:=0xaaaafafaaaaafafaaaaafafaaaaafafa
def w155:=0xaf00af00af00af00af00af00af00af00
def w156:=0xcc00ee00cc00ee00cc00ee00cc00ee00
def w157:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w158:=0xce0ace0ace0ace0ace0ace0ace0ace0a
def w159:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w160:=0xdddd0000dddd0000dddd0000dddd0000
def w161:=0xf5f50000f5f50000f5f50000f5f50000
def w162:=0xfcfcccccfcfcccccfcfcccccfcfccccc
def w163:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w164:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w165:=0xff330000ff330000ff330000ff330000
def w166:=0xffeeff00ffeeff00ffeeff00ffeeff00
def w167:=0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0
def w168:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w169:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w170:=0xffaa0000ffaa0000ffaa0000ffaa
def w171:=0x22aaaa0022aaaa0022aaaa0022aaaa
def w172:=0xaaffaa00aaffaa00aaffaa00aaffaa
def w173:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc
def w174:=0x2aa0aaa02aa0aaa02aa0aaa02aa0aaa
def w175:=0x500ff000500ff000500ff000500ff00
def w176:=0xf000f0a0f000f0a0f000f0a0f000f0a
def w177:=0xf00cfcc0f00cfcc0f00cfcc0f00cfcc
def w178:=0x3300bbaa3300bbaa3300bbaa3300bbaa
def w179:=0x3f330f003f330f003f330f003f330f00
def w180:=0x4400cc004400cc004400cc004400cc00
def w181:=0x55aaffaa55aaffaa55aaffaa55aaffaa
def w182:=0x77553300775533007755330077553300
def w183:=0x8888aaaa8888aaaa8888aaaa8888aaaa
def w184:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w185:=0xaaaa8888aaaa8888aaaa8888aaaa8888
def w186:=0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa
def w187:=0xafaa0f0aafaa0f0aafaa0f0aafaa0f0a
def w188:=0xbbaa3b0abbaa3b0abbaa3b0abbaa3b0a
def w189:=0xcfcc4f44cfcc4f44cfcc4f44cfcc4f44
def w190:=0xeac0eac0eac0eac0eac0eac0eac0eac0
def w191:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w192:=0xee00ee00ee00ee00ee00ee00ee00ee00
def w193:=0xeeeecceeeeeecceeeeeecceeeeeeccee
def w194:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w195:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w196:=0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0cc
def w197:=0xf3f03300f3f03300f3f03300f3f03300
def w198:=0xf3f30000f3f30000f3f30000f3f30000
def w199:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w200:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w201:=0xfcfc00fcfcfc00fcfcfc00fcfcfc00fc
def w202:=0xff000f00ff000f00ff000f00ff000f00
def w203:=0xff00aa00ff00aa00ff00aa00ff00aa00
def w204:=0xffaa00aaffaa00aaffaa00aaffaa00aa
def w205:=0xffff00aaffff00aaffff00aaffff00aa
def w206:=0xffffffffaaaaaaaaffffffffaaaaaaaa
def w207:=0xa0a0a0a000000000a0a0a0a
def w208:=0xaaaaaaaa00000000aaaaaaaa
def w209:=0xf0f0f0f000000000f0f0f0f0
def w210:=0xeeee0000eeee0000eeee0000eeee
def w211:=0xffcc0000ffcc0000ffcc0000ffcc
def w212:=0xfff00000fff00000fff00000fff0
def w213:=0xaa22aa00aa22aa00aa22aa00aa22aa
def w214:=0xaaf0fa00aaf0fa00aaf0fa00aaf0fa
def w215:=0xaaff0000aaff0000aaff0000aaff00
def w216:=0xcc00ee00cc00ee00cc00ee00cc00ee
def w217:=0xccaaee00ccaaee00ccaaee00ccaaee
def w218:=0xee00ee00ee00ee00ee00ee00ee00ee
def w219:=0xeeeeee00eeeeee00eeeeee00eeeeee
def w220:=0xfafafa00fafafa00fafafa00fafafa
def w221:=0xff00f000ff00f000ff00f000ff00f0
def w222:=0x2220aaa02220aaa02220aaa02220aaa
def w223:=0x3000f0003000f0003000f0003000f00
def w224:=0x3003300030033000300330003003300
def w225:=0xa00ff000a00ff000a00ff000a00ff00
def w226:=0xaff0a0a0aff0a0a0aff0a0a0aff0a0a
def w227:=0xc00ff000c00ff000c00ff000c00ff00
def w228:=0xc0cff0c0c0cff0c0c0cff0c0c0cff0c
def w229:=0xccc00cc0ccc00cc0ccc00cc0ccc00cc
def w230:=0xcff0c0c0cff0c0c0cff0c0c0cff0c0c
def w231:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w232:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w233:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w234:=0xfaa0f0a0faa0f0a0faa0f0a0faa0f0a
def w235:=0xfcf00cc0fcf00cc0fcf00cc0fcf00cc
def w236:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w237:=0x105030f0105030f0105030f0105030f0
def w238:=0x10f030f010f030f010f030f010f030f0
def w239:=0x11aa33aa11aa33aa11aa33aa11aa33aa
def w240:=0x20aa20aa20aa20aa20aa20aa20aa20aa
def w241:=0x2200aaaa2200aaaa2200aaaa2200aaaa
def w242:=0x2200ff002200ff002200ff002200ff00
def w243:=0x22aa22aa22aa22aa22aa22aa22aa22aa
def w244:=0x22ff222222ff222222ff222222ff2222
def w245:=0x3000f0003000f0003000f0003000f000
def w246:=0x30a030a030a030a030a030a030a030a0
def w247:=0x30ba30ba30ba30ba30ba30ba30ba30ba
def w248:=0x30f030f030f030f030f030f030f030f0
def w249:=0x33003322330033223300332233003322
def w250:=0x33003330330033303300333033003330
def w251:=0x33103310331033103310331033103310
def w252:=0x33113300331133003311330033113300
def w253:=0x33303030333030303330303033303030
def w254:=0x33303300333033003330330033303300
def w255:=0x3330fff03330fff03330fff03330fff0
def w256:=0x33333030333330303333303033333030
def w257:=0x33aa330033aa330033aa330033aa3300
def w258:=0x33f033f033f033f033f033f033f033f0
def w259:=0x33ff30f033ff30f033ff30f033ff30f0
def w260:=0x3baa3baa3baa3baa3baa3baa3baa3baa
def w261:=0x3f0f33003f0f33003f0f33003f0f3300
def w262:=0x3f3300003f3300003f3300003f330000
def w263:=0x44aaccaa44aaccaa44aaccaa44aaccaa
def w264:=0x50f050f050f050f050f050f050f050f0
def w265:=0x55007700550077005500770055007700
def w266:=0x5500ffaa5500ffaa5500ffaa5500ffaa
def w267:=0x5544ffcc5544ffcc5544ffcc5544ffcc
def w268:=0x55505550555055505550555055505550
def w269:=0x55554444555544445555444455554444
def w270:=0x55555050555550505555505055555050
def w271:=0x55ff00aa55ff00aa55ff00aa55ff00aa
def w272:=0x55ff44cc55ff44cc55ff44cc55ff44cc
def w273:=0x55ff550055ff550055ff550055ff5500
def w274:=0x5f005f005f005f005f005f005f005f00
def w275:=0x75007500750075007500750075007500
def w276:=0x77550000775500007755000077550000
def w277:=0x88aa000088aa000088aa000088aa0000
def w278:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w279:=0x8a888a888a888a888a888a888a888a88
def w280:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w281:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w282:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w283:=0xaa00faf0aa00faf0aa00faf0aa00faf0
def w284:=0xaa88ffccaa88ffccaa88ffccaa88ffcc
def w285:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w286:=0xaaaa2200aaaa2200aaaa2200aaaa2200
def w287:=0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a
def w288:=0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
def w289:=0xaaaaff00aaaaff00aaaaff00aaaaff00
def w290:=0xaaff88ccaaff88ccaaff88ccaaff88cc
def w291:=0xaaffaa00aaffaa00aaffaa00aaffaa00
def w292:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w293:=0xb0a0b0a0b0a0b0a0b0a0b0a0b0a0b0a0
def w294:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w295:=0xba30ba30ba30ba30ba30ba30ba30ba30
def w296:=0xbbaa0000bbaa0000bbaa0000bbaa0000
def w297:=0xbbaa33aabbaa33aabbaa33aabbaa33aa
def w298:=0xc0c0ccccc0c0ccccc0c0ccccc0c0cccc
def w299:=0xc400c400c400c400c400c400c400c400
def w300:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w301:=0xcc00eeaacc00eeaacc00eeaacc00eeaa
def w302:=0xcc04cc04cc04cc04cc04cc04cc04cc04
def w303:=0xcc08cc08cc08cc08cc08cc08cc08cc08
def w304:=0xcc44cc00cc44cc00cc44cc00cc44cc00
def w305:=0xcc55cc00cc55cc00cc55cc00cc55cc00
def w306:=0xcc88cc00cc88cc00cc88cc00cc88cc00
def w307:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w308:=0xccaacc00ccaacc00ccaacc00ccaacc00
def w309:=0xccaacc88ccaacc88ccaacc88ccaacc88
def w310:=0xccc0fff0ccc0fff0ccc0fff0ccc0fff0
def w311:=0xccddcc00ccddcc00ccddcc00ccddcc00
def w312:=0xcceecc00cceecc00cceecc00cceecc00
def w313:=0xccff88aaccff88aaccff88aaccff88aa
def w314:=0xccffc0f0ccffc0f0ccffc0f0ccffc0f0
def w315:=0xccffcceeccffcceeccffcceeccffccee
def w316:=0xce00cecece00cecece00cecece00cece
def w317:=0xceeeceeeceeeceeeceeeceeeceeeceee
def w318:=0xcf0fcc00cf0fcc00cf0fcc00cf0fcc00
def w319:=0xcfcc0000cfcc0000cfcc0000cfcc0000
def w320:=0xcfcc4544cfcc4544cfcc4544cfcc4544
def w321:=0xcfcf0000cfcf0000cfcf0000cfcf0000
def w322:=0xcfcfcccccfcfcccccfcfcccccfcfcccc
def w323:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w324:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w325:=0xee00ce00ee00ce00ee00ce00ee00ce00
def w326:=0xee00eeeeee00eeeeee00eeeeee00eeee
def w327:=0xee44ee44ee44ee44ee44ee44ee44ee44
def w328:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w329:=0xeecceecceecceecceecceecceecceecc
def w330:=0xeeffcc00eeffcc00eeffcc00eeffcc00
def w331:=0xf050f050f050f050f050f050f050f050
def w332:=0xf0c0ffccf0c0ffccf0c0ffccf0c0ffcc
def w333:=0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
def w334:=0xf0fa00aaf0fa00aaf0fa00aaf0fa00aa
def w335:=0xf3f3f300f3f3f300f3f3f300f3f3f300
def w336:=0xf5005500f5005500f5005500f5005500
def w337:=0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0
def w338:=0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
def w339:=0xfa00fafafa00fafafa00fafafa00fafa
def w340:=0xfa50fa50fa50fa50fa50fa50fa50fa50
def w341:=0xfaf0aa00faf0aa00faf0aa00faf0aa00
def w342:=0xfc00fcfcfc00fcfcfc00fcfcfc00fcfc
def w343:=0xfcccf0ccfcccf0ccfcccf0ccfcccf0cc
def w344:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w345:=0xfcccffccfcccffccfcccffccfcccffcc
def w346:=0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
def w347:=0xfcfcfc00fcfcfc00fcfcfc00fcfcfc00
def w348:=0xfcfff000fcfff000fcfff000fcfff000
def w349:=0xfcfffcf0fcfffcf0fcfffcf0fcfffcf0
def w350:=0xfefacc00fefacc00fefacc00fefacc00
def w351:=0xfefafcf0fefafcf0fefafcf0fefafcf0
def w352:=0xff00aaaaff00aaaaff00aaaaff00aaaa
def w353:=0xff00ccccff00ccccff00ccccff00cccc
def w354:=0xff00f0f0ff00f0f0ff00f0f0ff00f0f0
def w355:=0xff0a0a0aff0a0a0aff0a0a0aff0a0a0a
def w356:=0xff0affaaff0affaaff0affaaff0affaa
def w357:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w358:=0xff222222ff222222ff222222ff222222
def w359:=0xff33f030ff33f030ff33f030ff33f030
def w360:=0xff55cc44ff55cc44ff55cc44ff55cc44
def w361:=0xff8aff8aff8aff8aff8aff8aff8aff8a
def w362:=0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa
def w363:=0xffaacc88ffaacc88ffaacc88ffaacc88
def w364:=0xffaaff88ffaaff88ffaaff88ffaaff88
def w365:=0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
def w366:=0xffccf0c0ffccf0c0ffccf0c0ffccf0c0
def w367:=0xffddff00ffddff00ffddff00ffddff00
def w368:=0xffeeccccffeeccccffeeccccffeecccc
def w369:=0xfff03330fff03330fff03330fff03330
def w370:=0xfff0ccc0fff0ccc0fff0ccc0fff0ccc0
def w371:=0xfff5ff00fff5ff00fff5ff00fff5ff00
def w372:=0xfffaff00fffaff00fffaff00fffaff00
def w373:=0xfffcf0f0fffcf0f0fffcf0f0fffcf0f0
def w374:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w375:=0xffffffff0a0a0a0affffffff0a0a0a0a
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
noncomputable def s1_G1x0:=[([w80,w69],[1,4,2]),([w22,w60],[1,3])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w69,w3,w4],[3,4,1,2,0]),([w22,w3,w4],[4,3,2,1,0]),([w80,w3,w1],[3,4,1,2,5,0]),([w60,w3,w1],[3,4,2,1,6,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w3,w4,w1],[1,2,3,7,4,8,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,8,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w323,w1],[1,2]),([w4,w324],[1,6])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w69,w4,w1],[1,4,3]),([w91,w4,w1],[1,4,2,7,0]),([w4,w46,w1],[3,5,1,6,2,0]),([w60,w4,w1],[7,3,1])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w4,w1],[2,5,4,8,3,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0x1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,8,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (1,0)) (RL (4,5))) (RN (RL (3,5)) (RL (1,2)))) (RN (RN (RL (4,6)) (RL (3,7))) (RN (RL (4,0)) (RL (3,2))))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D0 : BTree StP := BL []
theorem s3_I0 : LevelNT true s3_T 0 s3_D0 := levelEmpty
noncomputable def s3_G1x0:=[([w191,w1],[1,2]),([w3,w294],[1,3,2])]
noncomputable def s3_D1:=(BL s3_G1x0)
theorem s3_C1x0 : K true s3_T s3_t 0 s3_D0 s3_G1x0 = true := rfl
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := (LL s3_B s3_W s3_I0 s3_C1x0)
noncomputable def s3_G2x0:=[([w3,w70,w1],[1,2,3,4,6,0]),([w58,w3,w1],[1,5,3]),([w3,w46,w1],[3,4,1]),([w152,w3,w1],[3,4,7,2,0])]
noncomputable def s3_D2:=(BL s3_G2x0)
set_option maxHeartbeats 0 in theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
noncomputable def s3_G3x0:=[([w3,w4,w1],[1,2,4,6,8,5,0])]
noncomputable def s3_D3:=(BL s3_G3x0)
theorem s3_C3x0 : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := rfl
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_C3x0)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 63 (rfl)
def s4_T : Nat := 0x1ac01ac01ac01ac01ac01ac01ac01ac0
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x55555555555555555555555555555555,4,[2,1,3]),(0x33333333333333333333333333333333,4,[3,0,2]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[1,0,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s1_B s1_L rfl,mkSlice (w:=2) s4_B s2_B s2_L rfl,mkSlice (w:=1) s4_B s2_B s2_L rfl,mkSlice (w:=8) s4_B s3_B s3_L rfl,mkSlice (w:=4) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(0,0,2)]))) (RL (1,[]))) (RN (RN (RL (5,[(0,1,2)])) (RL (3,[(0,0,2)]))) (RL (4,[(0,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (2,[(0,0,2)]))) (RL (0,[(2,0,1)]))) (RN (RL (1,[(0,0,1)])) (RL (1,[(0,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,2),(0,0,1)]))) (RL (1,[(2,0,1)]))) (RN (RN (RL (2,[(3,0,2)])) (RL (4,[(0,1,2),(1,3,0)]))) (RL (1,[(0,0,2),(0,0,1)])))) (RN (RN (RN (RL (3,[])) (RL (5,[(0,1,2),(1,3,0)]))) (RL (0,[]))) (RN (RL (0,[(0,0,1)])) (RL (3,[(3,0,2)]))))))
def s4_t : Tabs := (22,22,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (9,8)) (RL (7,13))) (RL (11,13))) (RN (RN (RL (6,3)) (RL (11,10))) (RL (7,15)))) (RN (RN (RN (RL (9,3)) (RL (7,14))) (RL (7,5))) (RN (RL (12,13)) (RL (9,1))))) (RN (RN (RN (RN (RL (6,5)) (RL (6,2))) (RL (12,14))) (RN (RN (RL (12,10)) (RL (11,3))) (RL (11,15)))) (RN (RN (RN (RL (12,5)) (RL (7,3))) (RL (12,8))) (RN (RL (6,4)) (RL (12,4)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D1 : BTree StP := BL []
theorem s4_I1 : LevelNT true s4_T 1 s4_D1 := levelEmpty
noncomputable def s4_G2x0:=[([w190,w16],[2,7,4,9])]
noncomputable def s4_D2:=(BL s4_G2x0)
theorem s4_C2x0 : K true s4_T s4_t 1 s4_D1 s4_G2x0 = true := rfl
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := (LL s4_B s4_W s4_I1 s4_C2x0)
noncomputable def s4_G3x0:=[([w15,w70,w16],[2,1,36,40,24,23,0]),([w190,w1,w0],[6,4,9,17,44,42,0])]
noncomputable def s4_D3:=(BL s4_G3x0)
theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LL s4_B s4_W s4_I2 s4_C3x0)
noncomputable def s4_G4x0:=[([w15,w70,w1,w0],[1,2,35,30,27,29,3,5,0]),([w15,w4,w16,w1],[2,1,4,5,27,21,19,10,39,23,36,0]),([w17,w70,w1,w0],[10,9,2,1,3,13,6,32,4,5,35,24,30,28]),([w3,w70,w16,w0],[1,8,6,3,35,11,7,9,37,24,40,0]),([w58,w15,w1,w0],[7,19,1,2,5,14,4,33,6,3,27,23,29,28]),([w58,w17,w1,w0],[7,3,1,10,2,5,14,13,6,28,38,4,32,33])]
noncomputable def s4_D4:=(BL s4_G4x0)
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LL s4_B s4_W s4_I3 s4_C4x0)
noncomputable def s4_G5x0:=[([w3,w4,w16,w1,w0],[1,8,7,15,18,10,24,21,23,11,20,39,37,22,26,25,0]),([w3,w70,w1,w0],[1,16,3,31,24,8,6,43,30,23,26,25,0]),([w58,w3,w1,w0],[1,16,3,24,25,8,18,14,38,33,26,31,23,0]),([w15,w4,w1,w0],[12,2,5,34,23,7,1,41,29,25,26,27,0]),([w17,w4,w1,w0],[12,5,2,23,26,1,15,13,28,32,25,24,34,0])]
noncomputable def s4_D5:=(BL s4_G5x0)
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_C5x0)
noncomputable def s4_G6x0:=[([w3,w4,w1,w0],[1,8,20,12,15,25,11,24,34,23,31,4,17,26,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := []
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  intro s hs; cases hs
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,5,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D0 : BTree StP := BL []
theorem s5_I0 : LevelNT true s5_T 0 s5_D0 := levelEmpty
noncomputable def s5_G1x0:=[([w3,w300],[1,2]),([w282,w4],[1,2])]
noncomputable def s5_D1:=(BL s5_G1x0)
theorem s5_C1x0 : K true s5_T s5_t 0 s5_D0 s5_G1x0 = true := rfl
theorem s5_I1 : LevelNT true s5_T 1 s5_D1 := (LL s5_B s5_W s5_I0 s5_C1x0)
noncomputable def s5_G2x0:=[([w38,w3,w4],[1,2,5,3,0]),([w3,w70,w4],[1,2,4]),([w69,w3,w4],[3,4,2]),([w22,w3,w4],[3,4,1,5,0])]
noncomputable def s5_D2:=(BL s5_G2x0)
set_option maxHeartbeats 0 in theorem s5_C2x0 : K true s5_T s5_t 1 s5_D1 s5_G2x0 = true := rfl
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := (LL s5_B s5_W s5_I1 s5_C2x0)
noncomputable def s5_G3x0:=[([w3,w4,w1],[1,2,3,4,5,0])]
noncomputable def s5_D3:=(BL s5_G3x0)
theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_C3x0)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 63 (rfl)
def s6_T : Nat := 0x1bb01bb01bb01bb01bb01bb01bb01bb0
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,3,0]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s6_B s5_B s5_L rfl,mkSlice (w:=2) s6_B s1_B s1_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (1,[])) (RL (0,[(2,0,2)]))) (RN (RL (0,[(0,0,2)])) (RL (0,[(2,1,2),(3,3,0)])))) (RN (RN (RL (0,[])) (RL (0,[(0,1,2)]))) (RN (RL (0,[(2,0,2),(3,3,1)])) (RL (0,[(2,1,2)])))))
def s6_t : Tabs := (8,19,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (9,0))) (RL (7,6))) (RN (RL (8,10)) (RL (5,6)))) (RN (RN (RN (RL (12,13)) (RL (7,3))) (RL (9,13))) (RN (RL (4,0)) (RL (5,0))))) (RN (RN (RN (RN (RL (5,13)) (RL (12,10))) (RL (4,1))) (RN (RL (11,10)) (RL (12,0)))) (RN (RN (RL (8,0)) (RL (9,1))) (RN (RL (5,1)) (RL (8,1)))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D2 : BTree StP := BL []
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := levelEmpty
noncomputable def s6_G3x0:=[([w3,w155,w4,w1],[4,6,7,1,2,5,10,23]),([w3,w4,w16,w29],[1,3,6,8,10,18,2,19,14]),([w285,w4,w1,w0],[10,3,4,6,2,1,5]),([w281,w3,w4,w0],[7,2,1,4,5,10,3,13,26]),([w3,w4,w1,w140],[3,4,6,2,1,5,20]),([w3,w4,w337,w0],[1,3,8,9,5,10,2,4,20]),([w268,w4,w1,w0],[6,2,3,8,1,5,4,12])]
noncomputable def s6_D3:=(BL s6_G3x0)
set_option maxHeartbeats 0 in theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
noncomputable def s6_G4x0:=[([w3,w4,w16,w1,w0],[1,3,6,5,4,12,7,11,2,20,21,0]),([w3,w4,w1,w0,w29],[1,3,5,6,9,11,2,7,4,21,20,0]),([w91,w3,w4,w1,w0],[4,1,5,2,6,3,7,8,15,24,0]),([w15,w3,w4,w1,w0],[7,1,11,5,9,3,2,16,4,25,20]),([w8,w3,w4,w1,w0],[7,1,8,4,3,5,9,2,6,17,11,21,20]),([w69,w3,w4,w1,w0],[4,1,2,5,6,3,8,10,7,22,20]),([w22,w3,w4,w1,w0],[4,1,12,7,3,5,6,8,13,15,2,21,20]),([w3,w4,w1,w0,w14],[7,1,5,8,3,2,6,16,9,12,4]),([w17,w3,w4,w1,w0],[7,1,5,9,2,3,4,8,17,12,27,0]),([w84,w3,w4,w1,w0],[3,5,1,9,6,7,2,4,11,14]),([w3,w4,w1,w20,w0],[1,4,2,5,3,13,10,8,6,7]),([w9,w3,w4,w1,w0],[3,1,5,6,9,11,4,7,2,14])]
noncomputable def s6_D4:=(BL s6_G4x0)
set_option maxHeartbeats 0 in theorem s6_C4x0 : K true s6_T s6_t 3 s6_D3 s6_G4x0 = true := rfl
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := (LL s6_B s6_W s6_I3 s6_C4x0)
noncomputable def s6_G5x0:=[([w3,w4,w1,w0],[3,20,7,4,2,11,1,6,9,21,0])]
noncomputable def s6_D5:=(BL s6_G5x0)
theorem s6_C5x0 : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_C5x0)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 5 (rfl)
def s7_T : Nat := 0xaa20aa20aa20aa20aa20aa20aa20aa2
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s7_t : Tabs := (1,0,s7_C.map (mkCut true s7_Z),RE,RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D3 : BTree StP := BL []
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := levelEmpty
noncomputable def s7_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s7_D4:=(BL s7_G4x0)
theorem s7_C4x0 : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_C4x0)
theorem s7_L : LowN true s7_R s7_T 5 := lowSearchT s7_B s7_I4 5 (rfl)
def s8_T : Nat := 0xaf20af20af20af20af20af20af20af2
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s8_B s2_B s2_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s8_t : Tabs := (1,0,s8_C.map (mkCut true s8_Z),RE,RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D3 : BTree StP := BL []
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := levelEmpty
noncomputable def s8_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s8_D4:=(BL s8_G4x0)
theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
theorem s8_L : LowN true s8_R s8_T 5 := lowSearchT s8_B s8_I4 5 (rfl)
def s9_T : Nat := 0x1afa1afa1afa1afa1afa1afa1afa1afa
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s9_B s5_B s5_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,4,s10_C.map (mkCut true s10_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0:=[([w3,w4,w1],[1,2,4,3])]
noncomputable def s10_D2:=(BL s10_G2x0)
theorem s10_C2x0 : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := rfl
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_C2x0)
theorem s10_L : LowN true s10_R s10_T 3 := lowSearchT s10_B s10_I2 63 (rfl)
def s11_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,7,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w3,w4,w1,w0],[1,3,4,6,7,5,2])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 5 (rfl)
def s12_T : Nat := 0x3ccf54403ccf54403ccf54403ccf544
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,9,13),(3,0,8),(4,3,19)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[4,0,1,3]),(0xaa00aa00aa00aa00aa00aa00aa00aa00,4,[2,1,4]),(0x33333333333333333333333333333333,5,[3,0,2,4]),(0xaaaa0000aaaa0000aaaa0000aaaa0000,4,[1,2,3]),(0x5050505050505050505050505050505,4,[1,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[1,0,3,4]),(0x88888888888888888888888888888888,4,[2,4,3]),(0x55550000555500005555000055550000,4,[1,2,3]),(0x55555555555555555555555555555555,5,[1,2,3,4]),(0x50505050505050505050505050505050,3,[1,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[3,2,1,0]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,3,4])]
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s12_B s4_B s4_L rfl,mkSlice (w:=0) s12_B s6_B s6_L rfl,mkSlice (w:=9) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s7_B s7_L rfl,mkSlice (w:=17) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s5_B s5_L rfl,mkSlice (w:=4) s12_B s8_B s8_L rfl,mkSlice (w:=3) s12_B s2_B s2_L rfl,mkSlice (w:=16) s12_B s3_B s3_L rfl,mkSlice (w:=0) s12_B s9_B s9_L rfl,mkSlice (w:=4) s12_B s10_B s10_L rfl,mkSlice (w:=0) s12_B s11_B s11_L rfl,mkSlice (w:=5) s12_B s2_B s2_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(0,2,3),(1,2,3)]))) (RL (1,[(0,0,3)]))) (RN (RL (0,[])) (RL (0,[(0,1,2),(3,0,3)])))) (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RN (RL (5,[(2,1,2)])) (RL (1,[(1,2,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,1,3)]))) (RL (0,[(3,1,2),(0,0,3)]))) (RN (RL (7,[(3,0,2)])) (RL (0,[(0,0,3),(0,2,3)])))) (RN (RN (RL (9,[])) (RL (2,[(3,0,1)]))) (RN (RL (1,[(3,0,3)])) (RL (3,[(2,0,3)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(2,0,1)]))) (RL (6,[(1,0,2)]))) (RN (RL (3,[(0,0,2)])) (RL (1,[(3,0,2),(3,4,3)])))) (RN (RN (RL (4,[(3,1,2)])) (RL (1,[(3,0,3),(3,4,2)]))) (RN (RL (7,[(0,0,2)])) (RL (0,[(0,1,2)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (5,[(0,0,2)]))) (RL (1,[(1,0,2)]))) (RN (RL (0,[(0,2,3)])) (RL (0,[(0,0,3)])))) (RN (RN (RL (4,[(0,1,2)])) (RL (1,[(2,0,3)]))) (RN (RL (1,[(3,2,3)])) (RL (0,[(0,0,3),(0,1,2),(1,4,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,2)]))) (RL (1,[(0,2,3)]))) (RN (RL (3,[(2,0,2)])) (RL (1,[(1,0,3)])))) (RN (RN (RL (8,[])) (RL (1,[(3,0,3),(1,4,2)]))) (RN (RL (2,[(0,1,2),(1,3,0)])) (RL (2,[(1,0,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(3,1,2),(0,3,4)]))) (RL (4,[(1,0,1)]))) (RN (RL (5,[(0,1,2)])) (RL (1,[(3,0,2),(1,4,3)])))) (RN (RN (RL (3,[(2,1,3)])) (RL (1,[(2,2,3)]))) (RN (RL (0,[(3,0,3),(3,1,2)])) (RL (0,[(0,0,3),(3,1,2),(1,4,5)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(2,0,1),(3,4,2)]))) (RL (0,[(3,1,2)]))) (RN (RL (2,[(3,1,2)])) (RL (4,[(0,1,2),(1,3,0)])))) (RN (RN (RL (12,[])) (RL (0,[(3,1,2),(3,0,3),(3,5,2)]))) (RN (RL (1,[(0,0,2)])) (RL (0,[(0,2,3),(3,4,0)]))))) (RN (RN (RN (RL (10,[])) (RL (8,[(3,1,2)]))) (RN (RL (6,[(2,0,2)])) (RL (1,[(1,2,3),(0,4,0)])))) (RN (RN (RL (2,[(0,1,2)])) (RL (0,[(0,1,2),(0,0,3)]))) (RN (RL (1,[(2,0,2)])) (RL (0,[(0,0,3),(3,4,2)]))))))))
def s12_t : Tabs := (71,64,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RN (RL (8,9)) (RL (18,4))) (RN (RL (24,17)) (RL (8,3)))) (RN (RN (RL (25,28)) (RL (23,7))) (RN (RL (13,9)) (RL (6,30))))) (RN (RN (RN (RL (12,4)) (RL (10,11))) (RN (RL (19,7)) (RL (19,17)))) (RN (RN (RL (13,11)) (RL (8,16))) (RN (RL (8,0)) (RL (25,27)))))) (RN (RN (RN (RN (RL (12,28)) (RL (10,0))) (RN (RL (22,20)) (RL (23,21)))) (RN (RN (RL (8,4)) (RL (19,26))) (RN (RL (22,30)) (RL (15,31))))) (RN (RN (RN (RL (15,11)) (RL (25,9))) (RN (RL (18,26)) (RL (19,27)))) (RN (RN (RL (24,26)) (RL (6,0))) (RN (RL (2,1)) (RL (15,9))))))) (RN (RN (RN (RN (RN (RL (2,0)) (RL (23,26))) (RN (RL (24,16)) (RL (18,3)))) (RN (RN (RL (6,4)) (RL (22,21))) (RN (RL (24,28)) (RL (18,7))))) (RN (RN (RN (RL (2,3)) (RL (10,9))) (RN (RL (25,26)) (RL (2,9)))) (RN (RN (RL (13,7)) (RL (24,0))) (RN (RL (6,20)) (RL (23,28)))))) (RN (RN (RN (RN (RL (10,26)) (RL (8,28))) (RN (RL (19,3)) (RL (13,5)))) (RN (RN (RL (15,7)) (RL (24,11))) (RN (RL (14,30)) (RL (2,4))))) (RN (RN (RN (RL (6,7)) (RL (25,11))) (RN (RL (15,30)) (RL (12,7)))) (RN (RN (RL (23,30)) (RL (18,0))) (RN (RL (24,9)) (RL (13,28)))))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D1 : BTree StP := BL []
theorem s12_I1 : LevelNT true s12_T 1 s12_D1 := levelEmpty
noncomputable def s12_G2x0:=[([w95,w67,w2],[9,13,31,17]),([w72,w67,w2],[9,13,31,17])]
noncomputable def s12_D2:=(BL s12_G2x0)
theorem s12_C2x0 : K true s12_T s12_t 1 s12_D1 s12_G2x0 = true := rfl
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := (LL s12_B s12_W s12_I1 s12_C2x0)
noncomputable def s12_G3x0:=[([w7,w59,w6,w82],[13,9,14,1,24,8,11,17]),([w19,w95,w53,w2],[31,1,4,13,3,17,67,68,0]),([w59,w0,w67,w2],[14,4,9,16,1,24,66,0]),([w59,w53,w82,w2],[9,4,13,8,1,49,16,58,67]),([w174,w72,w18,w2],[3,40,53,2,5,65]),([w116,w0,w67,w2],[14,9,3,16,66,24,70,0]),([w7,w95,w18,w2],[1,4,13,9,2,24,5,17,0]),([w7,w32,w121,w1],[1,8,13,2,14,16,4,3]),([w7,w72,w18,w2],[1,3,13,9,2,24,5,17,0]),([w7,w95,w82,w2],[1,4,13,9,2,24,14,17,0])]
noncomputable def s12_D3:=(BL s12_G3x0)
set_option maxHeartbeats 0 in theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
noncomputable def s12_G4x0:=[([w7,w19,w1,w0,w66],[13,14,9,10,4,66,1,49,2,11,65,68]),([w7,w102,w4,w1,w6],[5,9,2,1,8,4,3,32,11,13,65]),([w7,w121,w4,w1,w0],[2,1,8,7,16,10,34,68,66,72,70,0]),([w3,w4,w348,w0,w2],[2,1,3,23,11,6,24,66,28,77,71,73]),([w7,w4,w59,w6,w0],[10,7,9,5,1,8,24,3,4,14,11,17]),([w19,w40,w1,w6,w0],[13,31,1,3,14,9,2,8,54,49,11,17,66])]
noncomputable def s12_G4x1:=[([w102,w19,w1,w53,w2],[4,16,1,3,14,31,8,67,65]),([w7,w4,w115,w0,w2],[2,16,11,1,3,6,66,24,68,30]),([w7,w40,w1,w0,w165],[13,14,17,9,2,24,3,71,81]),([w7,w19,w59,w6,w0],[13,14,9,10,8,44,49,1,2,3,4,11,17,0]),([w7,w9,w40,w6,w0],[13,9,2,22,31,38,1,24,11,16]),([w9,w124,w4,w6,w0],[6,2,1,4,3,7,13,11,14,5,16,65]),([w7,w4,w94,w0,w2],[2,5,22,1,6,16,4,32,66,68]),([w19,w59,w53,w0,w2],[4,8,13,14,1,102,67,72,0]),([w156,w19,w1,w0,w2],[13,4,8,38,3,9,49,14,56,17]),([w7,w102,w19,w1,w6],[13,14,9,10,4,3,1,31,44,11,2,68,65]),([w38,w1,w0,w67,w2],[14,43,6,3,4,69,66]),([w27,w1,w0,w67,w2],[13,14,16,9,66,22,34,0])]
noncomputable def s12_G4x2:=[([w19,w1,w0,w67,w2],[13,14,16,9,22,66,34,0]),([w19,w1,w53,w82,w2],[13,4,54,9,1,16,14,31,49,65,67,68,0]),([w7,w19,w189,w0,w2],[14,16,3,4,1,38,44,72,66]),([w12,w3,w4,w94,w0],[6,1,2,7,21,15,4,3,5]),([w12,w3,w4,w115,w0],[6,2,1,28,23,18,3,11,74,13,70,65]),([w7,w4,w1,w113,w6],[2,5,1,8,4,3,10,24,65]),([w7,w9,w64,w4,w2],[2,9,6,1,4,24,70,14,3,33,65,66]),([w9,w19,w40,w0,w2],[4,3,14,9,16,13,31,38,56,1,67]),([w7,w19,w1,w6,w82],[13,9,14,22,54,1,44,3,4,2,11,17,68,0]),([w32,w121,w3,w1,w2],[1,13,40,8,2,19,5,14,11,21,65,0]),([w7,w4,w95,w0,w2],[2,1,4,6,9,7,17,24,3,11,72,0]),([w7,w4,w72,w0,w2],[2,1,3,7,6,9,17,24,30,11,72,0])]
noncomputable def s12_G4x3:=[([w7,w19,w95,w0,w2],[13,17,2,4,1,31,44,3,11,72,67,68,0]),([w3,w4,w115,w6,w0],[2,1,3,11,6,90,13,28,4,5,18,74,70]),([w7,w4,w189,w0,w2],[12,22,16,1,3,4,72,38,32,14,66]),([w3,w4,w94,w6,w0],[2,1,7,6,4,3,5,32,14,11,23,74])]
noncomputable def s12_G4x4:=[([w222,w4,w115,w0,w2],[2,3,16,11,39,1,6,24,81,67,74]),([w171,w19,w1,w0,w66],[13,14,16,9,10,66,2,11]),([w7,w12,w9,w10,w4],[6,9,7,4,3,1,37,65]),([w7,w9,w19,w6,w0],[13,22,2,1,68,31,44,56,14,11,16]),([w7,w4,w1,w201,w0],[1,8,10,7,16,17,13,68,67,72]),([w7,w5,w4,w16,w6],[7,9,6,1,4,3,65]),([w7,w59,w0,w82,w2],[13,1,4,16,10,9,24,14,33,67,0]),([w7,w59,w0,w18,w2],[9,1,4,8,10,14,24,17,16,33,66,67,0]),([w146,w9,w4,w6,w0],[1,2,6,4,3,7,13,11,14,5,16,65])]
noncomputable def s12_G4x5:=[([w9,w4,w320,w0,w2],[1,4,22,3,16,5,72,34]),([w9,w3,w107,w64,w2],[6,4,1,15,28,13,24,14,2,3,66,69]),([w7,w116,w0,w18,w2],[9,1,3,8,2,14,24,17,16,33,66,72,0]),([w3,w72,w18,w2],[1,3,90,15,53,13,2,40,5,88,0]),([w3,w343,w0,w2],[90,1,11,3,40,6,116,14]),([w9,w19,w53,w0,w2],[22,31,4,1,75,14,72,67]),([w7,w173,w4,w1,w0],[1,8,9,22,10,17,5,70,72]),([w174,w4,w72,w0,w2],[2,24,21,1,11,31,15,3,72,81,69,67,0]),([w3,w72,w344,w0,w2],[6,3,21,1,2,14,13,83,33,67]),([w7,w32,w1,w96,w0],[13,1,8,4,2,17,30,3,5,66,72,0])]
noncomputable def s12_D4:=(BN (BN (BN (BL s12_G4x0) (BL s12_G4x1)) (BN (BL s12_G4x2) (BL s12_G4x3))) (BN (BL s12_G4x4) (BL s12_G4x5)))
set_option maxHeartbeats 0 in theorem s12_C4x0 : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x1 : K true s12_T s12_t 3 s12_D3 s12_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x2 : K true s12_T s12_t 3 s12_D3 s12_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x3 : K true s12_T s12_t 3 s12_D3 s12_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x4 : K true s12_T s12_t 3 s12_D3 s12_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C4x5 : K true s12_T s12_t 3 s12_D3 s12_G4x5 = true := rfl
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LN (LN (LN (LL s12_B s12_W s12_I3 s12_C4x0) (LL s12_B s12_W s12_I3 s12_C4x1)) (LN (LL s12_B s12_W s12_I3 s12_C4x2) (LL s12_B s12_W s12_I3 s12_C4x3))) (LN (LL s12_B s12_W s12_I3 s12_C4x4) (LL s12_B s12_W s12_I3 s12_C4x5)))
noncomputable def s12_G5x0:=[([w7,w4,w16,w6,w0,w2],[2,7,9,22,1,6,65,5,17,79]),([w32,w103,w4,w1,w0,w2],[8,9,3,22,17,4,5,65,2,12,13,35,76,67,70,68,71]),([w9,w3,w4,w50,w0,w2],[6,2,3,1,5,27,19,13,70,11,36,32,4,66,114,69,65,67]),([w9,w125,w3,w4,w0,w2],[1,19,26,7,5,2,6,4,11,3,24,14,57,65,67,108]),([w103,w10,w4,w1,w0,w2],[37,4,9,8,3,2,17,5,22,12,10,14,71,65,67,69]),([w30,w10,w4,w1,w0,w2],[1,4,8,3,5,2,18,10,66,12,65,67,72]),([w30,w144,w4,w1,w0,w2],[6,3,9,5,7,1,12,18,50,70,22,68])]
noncomputable def s12_G5x1:=[([w7,w9,w10,w4,w0,w2],[6,3,1,4,9,37,2,5,65,66,17,16,0]),([w7,w5,w4,w16,w0,w2],[1,4,6,7,9,3,34,65,17,2,16,0]),([w7,w9,w107,w4,w0,w2],[1,6,4,5,16,28,22,24,72,17,3,66]),([w7,w9,w4,w1,w6,w0],[2,1,8,22,86,10,65,72,16]),([w227,w3,w4,w1,w0,w2],[2,1,4,8,27,18,19,68,70,50,21,69,71]),([w3,w4,w332,w1,w0,w2],[1,3,25,15,12,18,8,66,24,13,28,36,69,77,73]),([w7,w32,w1,w35,w0,w2],[6,4,1,13,17,5,10,8,2,30,9,3,22,66,67,0]),([w7,w5,w4,w1,w6,w0],[7,9,1,6,3,2,12,65,5,66,16,0]),([w229,w3,w136,w1,w0,w2],[6,3,20,13,1,2,15,88,18,66,83])]
noncomputable def s12_G5x2:=[([w7,w10,w4,w16,w0,w2],[37,3,7,9,1,4,11,6,65,34,2,5,17]),([w3,w4,w318,w1,w0,w2],[2,1,4,5,7,3,18,8,24,10,14,69,71,81,77]),([w261,w3,w4,w1,w0,w2],[2,1,3,8,12,18,7,24,10,30,36,73,69,65,68]),([w30,w5,w4,w1,w0,w2],[1,4,8,3,23,2,12,10,65,5,67,72]),([w9,w3,w133,w1,w0,w2],[15,28,1,8,2,4,14,106,13,24,69,65]),([w9,w3,w132,w1,w0,w2],[15,3,1,8,40,2,5,107,13,69]),([w121,w3,w4,w1,w0,w2],[2,1,7,20,8,23,19,70,27,21,71,66,73,69,65,0]),([w235,w3,w4,w1,w0,w2],[1,3,8,25,5,15,18,71,24,13,35,28,36,69,73]),([w5,w3,w4,w1,w139,w2],[1,23,3,20,8,29,2,12,10,72,15,71])]
noncomputable def s12_G5x3:=[([w7,w9,w5,w4,w0,w2],[6,1,3,4,9,2,12,65,66,34,5,16]),([w7,w9,w4,w111,w0,w2],[1,4,6,3,5,16,72,24,22,9,34,0]),([w5,w103,w4,w1,w0,w2],[8,4,3,12,2,43,10,76,22,67,17,66,35,71]),([w7,w9,w4,w53,w0,w2],[2,22,7,75,12,65,31,67,0]),([w7,w10,w4,w1,w6,w0],[9,7,37,1,3,5,2,8,65,12,66,11,17]),([w7,w9,w4,w6,w0,w2],[2,22,1,6,75,65,70,11]),([w7,w144,w4,w1,w6,w0],[9,7,5,12,1,6,32,70,22,11,17,66])]
noncomputable def s12_G5x4:=[([w7,w156,w40,w1,w0,w2],[13,9,3,17,4,38,31,5,66,22,0]),([w7,w10,w40,w1,w0,w2],[9,14,17,3,4,31,66,38,8,22,67,71,72]),([w7,w32,w40,w1,w0,w2],[9,4,17,38,8,3,66,5,2,71,67,72,68,0]),([w7,w4,w1,w0,w66],[2,9,16,7,29,1,8,66,65,12,10,70,68,72,67,0]),([w3,w4,w1,w0,w66,w76],[2,1,5,8,28,10,29,68,14,4,67,70]),([w3,w4,w1,w0,w66,w373],[2,1,5,8,23,10,28,29,3,26,70,76,73]),([w9,w183,w4,w0,w2],[72,22,12,4,6,2,21,9,5,3,27,65,66,67,70])]
noncomputable def s12_G5x5:=[([w7,w19,w4,w1,w6,w0],[7,12,9,3,5,86,66,6,32,68,65,0]),([w3,w4,w1,w342,w0,w2],[1,4,8,10,7,5,18,3,24,13,14,70,69,73]),([w3,w4,w1,w0,w366,w2],[2,1,3,8,26,12,23,24,60,35,66,28,69,21,71,73]),([w7,w9,w19,w4,w0,w2],[7,12,16,3,4,1,5,67,6,32,13,72,0]),([w7,w12,w38,w4,w1,w0],[6,1,4,3,17,43,9,8,5,2,7,10,47,16]),([w7,w32,w31,w1,w0,w2],[9,17,13,2,5,1,8,42,10,4,80,66,68]),([w7,w148,w4,w0,w2],[72,22,10,1,3,5,16,6,65,66,68,70,69,67]),([w3,w4,w1,w0,w357,w2],[1,4,25,10,5,6,26,20,47,14,19,11,70,69,73,68])]
noncomputable def s12_G5x6:=[([w47,w3,w4,w16,w6,w0],[1,7,6,33,15,21,3,25,2,4,11,32,5,18,74,65]),([w7,w178,w4,w1,w0,w2],[7,16,2,12,9,66,1,35,3,34,67,72]),([w228,w3,w4,w1,w0,w2],[1,4,8,10,7,23,26,18,20,19,27,68,73,69]),([w47,w3,w4,w1,w0,w75],[25,5,1,8,3,7,12,4,68,11,70,66]),([w3,w136,w1,w345,w0,w2],[6,3,13,20,2,1,99,18,19,76,91,71]),([w3,w4,w111,w0,w2,w168],[1,5,23,6,4,15,76,74,40,63,36,66,82])]
noncomputable def s12_G5x7:=[([w3,w4,w50,w16,w0,w2],[2,1,26,23,11,19,6,3,32,4,5,67,66,65,70,0]),([w9,w3,w64,w4,w1,w2],[6,2,4,1,18,19,28,8,66,7,24,14,3,69,73,65]),([w103,w4,w1,w0,w18,w2],[8,9,3,22,12,43,4,13,14,2,17,66,76,67,71,70,68]),([w177,w3,w4,w1,w0,w2],[1,4,15,7,5,19,3,8,118,32,27,77,81,69]),([w30,w4,w1,w0,w141,w2],[1,9,5,4,8,12,7,20,22,70,11,67,72,68])]
noncomputable def s12_G5x8:=[([w125,w3,w4,w16,w0,w2],[19,1,26,11,2,18,6,4,84,70,3,13,5,67]),([w3,w116,w0,w18,w2],[90,1,99,2,23,14,51,15,3,66,71,0]),([w9,w3,w27,w4,w6,w0],[1,21,2,7,3,6,5,13,11,32,33,40,14,27,65,74,0]),([w3,w4,w94,w1,w0,w2],[2,1,4,8,5,23,3,10,32,69,71]),([w47,w9,w3,w4,w6,w0],[1,6,7,33,15,5,12,25,3,2,4,11,32,27,68]),([w7,w301,w4,w1,w0,w2],[2,9,17,12,7,4,78,38,24,77]),([w3,w4,w1,w113,w6,w2],[2,1,5,25,23,20,8,19,43,21,4,72,65,71,68,0]),([w3,w4,w1,w139,w18,w2],[1,3,20,23,8,29,15,99,2,5,68,65,71]),([w12,w3,w27,w4,w16,w0],[6,2,25,1,21,3,23,18,4,11,33,13,27,74,91,89,0]),([w146,w9,w4,w0,w2],[104,2,1,15,6,3,7,5,25,16,4,67,65,0])]
noncomputable def s12_G5x9:=[([w4,w1,w0,w67,w2],[22,9,3,43,7,12,66,65,4,14,67,69,0]),([w7,w9,w27,w4,w0,w2],[5,2,16,1,6,3,32,70,13,17,22,30,94,68,72,66,0]),([w12,w3,w4,w50,w1,w0],[6,2,7,1,23,46,3,4,36,8,10,21,27,65,89,66,70,68]),([w9,w179,w3,w4,w0,w2],[6,2,15,1,28,4,5,21,18,70,73,65]),([w9,w31,w3,w107,w0,w2],[6,4,21,1,15,5,11,13,19,3,14,2,76,66,0]),([w9,w262,w3,w4,w0,w2],[1,2,26,7,5,28,6,21,11,19,4,14,33,65,69,67,93])]
noncomputable def s12_G5x10:=[([w7,w12,w10,w4,w1,w0],[37,9,8,7,2,3,4,17,1,5,16,65,0]),([w12,w125,w3,w4,w1,w0],[6,7,2,1,18,57,4,3,28,21,8,10,65,89,71,70,68]),([w3,w27,w4,w16,w6,w0],[1,2,21,3,25,6,11,80,33,13,40,5,18,74,86,0]),([w9,w3,w4,w196,w0,w2],[6,15,4,1,21,19,5,11,30,68,73,65]),([w12,w3,w4,w1,w65,w0],[2,1,7,8,46,27,19,4,40,3,65,74,72,70]),([w19,w4,w1,w53,w0,w2],[9,3,8,52,7,1,4,12,67,66,65,68]),([w12,w3,w4,w1,w96,w0],[2,1,7,8,23,18,39,4,89,10,21,27,68,72,66,70]),([w12,w9,w3,w27,w4,w0],[6,1,2,21,7,3,27,4,5,13,18,104,80,85,0])]
noncomputable def s12_G5x11:=[([w7,w19,w1,w6,w0],[13,86,10,14,3,4,9,80,31,68,65,117,0]),([w7,w217,w4,w1,w0,w2],[22,12,17,9,4,6,3,78,8,13,65,67,72]),([w7,w12,w9,w4,w1,w0],[1,8,2,4,3,22,10,65,5,17,89]),([w7,w9,w19,w0,w2],[75,2,22,13,14,3,1,16,4,67,31,44,72,0]),([w7,w38,w4,w1,w6,w0],[6,5,4,3,1,9,10,8,24,2,7,47,14,11,17,65,0]),([w7,w4,w1,w6,w0,w141],[9,1,8,5,7,12,25,24,70,22,11,16,3]),([w19,w1,w53,w0,w2],[8,13,3,14,1,68,67,65,9,4,117,66,0]),([w7,w12,w5,w4,w1,w0],[1,8,7,9,3,4,16,12,17,2,34,65]),([w7,w27,w4,w16,w0,w2],[7,17,9,2,34,1,6,3,32,22,30,16,11,113,67,0]),([w3,w310,w4,w1,w0,w2],[2,1,4,5,7,18,8,10,24,14,53,28,68,70,77,69])]
noncomputable def s12_G5x12:=[([w7,w19,w1,w0,w82,w2],[13,3,1,16,22,9,38,44,62,2,4,34,14,67,72,68,0]),([w7,w176,w4,w0,w2],[72,4,22,2,1,8,5,16,9,7,3,65,67]),([w7,w4,w1,w6,w0,w167],[2,1,8,22,9,29,5,24,10,70,16,67]),([w7,w31,w4,w16,w0,w2],[7,9,11,2,17,1,6,24,22,34,4,33,16,112]),([w9,w3,w4,w94,w0,w2],[6,2,15,1,3,4,5,27,23,32,71]),([w9,w3,w4,w319,w0,w2],[6,2,3,1,5,27,13,69,82,11,36,64,30,4,66,70,65,67]),([w7,w4,w1,w200,w0,w2],[2,1,3,17,37,4,72,66,6,65,29,69,70,68]),([w3,w4,w115,w0,w2],[1,2,3,23,11,6,127,83,92,30,90,77,116,69,70,0]),([w9,w177,w3,w4,w0,w2],[6,19,4,15,1,3,5,32,27,118,65,71,67]),([w3,w64,w4,w1,w29,w2],[2,1,4,8,19,6,28,24,14,29,3,18,67,65,69,108,70])]
noncomputable def s12_G5x13:=[([w7,w216,w40,w1,w0,w2],[9,4,31,38,17,3,66,5,1,8,2,67,72,68,0]),([w7,w4,w1,w113,w0,w2],[2,1,4,6,3,43,72,24,65,35,69,67,0]),([w7,w9,w4,w40,w0,w2],[9,5,4,16,3,37,6,72,1,24,66,67,0]),([w3,w1,w198,w0,w18,w2],[1,13,51,23,2,14,15,4,8,50,21,27,66,71]),([w3,w4,w94,w0,w2],[1,2,61,5,4,6,23,3,126,71,69,73,70,0])]
noncomputable def s12_G5x14:=[([w7,w4,w1,w0,w75],[72,2,65,6,9,7,5,16,3,1,70,11,66]),([w7,w4,w43,w0,w2],[72,2,4,6,5,16,9,1,3,65,70,69,66,67]),([w9,w3,w27,w111,w0,w2],[6,3,5,40,27,1,15,23,76,31,19,4,71,75]),([w7,w4,w116,w0,w2],[102,2,17,16,6,3,1,70,72,24,78,69,65,0]),([w13,w3,w4,w1,w113,w2],[2,1,4,8,3,55,5,10,72,18,20,24,65,71]),([w3,w4,w1,w335,w0,w2],[2,1,4,8,23,3,25,27,20,10,35,65,73,69]),([w259,w3,w4,w1,w0,w2],[2,1,4,8,5,3,10,29,24,14,18,71,69]),([w3,w4,w314,w1,w0,w2],[2,1,3,8,12,29,10,25,24,30,36,23,73,70])]
noncomputable def s12_G5x15:=[([w7,w4,w16,w6,w0],[2,86,22,1,7,9,6,65,3,4,11,5,17,79,0]),([w7,w12,w9,w4,w0],[75,6,1,2,22,7,4,3,9,16,65,5,17,89,0]),([w7,w19,w1,w0,w18,w2],[13,14,16,9,66,22,2,34,17,67,72,68,0]),([w171,w4,w1,w0,w66],[2,9,16,7,29,1,8,3,66,65,12,10,70,67,0]),([w3,w4,w1,w0,w359,w2],[2,1,3,20,29,8,88,15,73,81,77]),([w12,w9,w3,w4,w65,w0],[2,6,1,15,21,4,104,40,3,5,7,46,33])]
noncomputable def s12_G5x16:=[([w7,w40,w1,w6,w0],[9,13,5,2,14,86,3,84,1,68,8,65,66,0]),([w7,w4,w1,w0,w67,w2],[22,9,16,7,12,66,14,3,34,77,0]),([w7,w12,w4,w16,w0],[79,1,2,6,7,4,3,9,17,34,65,89,11,16]),([w3,w4,w1,w347,w0,w2],[2,1,4,23,8,29,3,10,27,68,24,69,77,73]),([w7,w9,w4,w6,w0],[2,22,6,1,7,9,5,12,3,4,65,11,16,86,75,0]),([w32,w3,w1,w96,w0,w2],[1,13,2,5,19,8,15,40,18,66,88,0])]
noncomputable def s12_G5x17:=[([w7,w4,w1,w0,w165],[2,9,17,12,7,6,65,78,8,10,70,68,72,67,0]),([w7,w9,w31,w4,w0,w2],[9,16,2,1,6,5,4,24,70,17,22,33,101,66,65,0]),([w3,w4,w1,w201,w0,w2],[1,10,7,23,20,8,29,13,19,27,21,71,73,70,65,0]),([w124,w4,w1,w6,w0],[86,10,1,15,8,25,5,12,70,7,68,65,71,66,72,0]),([w7,w9,w40,w0,w2],[75,2,22,13,14,3,38,31,9,5,67,1,24,72,94,0]),([w7,w4,w40,w1,w6,w0],[9,7,5,12,3,68,66,1,24,11,0]),([w7,w38,w1,w0,w18,w2],[6,3,14,43,8,4,10,66,2,17,42,67,0]),([w7,w27,w1,w0,w18,w2],[13,14,16,2,9,66,22,42,34,10,17,68,0]),([w7,w4,w195,w0,w2],[72,17,4,22,6,1,10,9,5,65,3,16,67,70]),([w230,w3,w4,w1,w0,w2],[1,4,25,10,5,6,3,20,65,8,47,14,11,69,73]),([w9,w124,w4,w0,w2],[104,2,1,15,6,3,5,4,16,67,71,66,65,0]),([w255,w3,w4,w1,w0,w2],[2,1,3,20,5,7,8,10,14,11,71,77,81,69,73])]
noncomputable def s12_G5x18:=[([w7,w19,w59,w0,w2],[14,102,13,10,16,17,4,1,78,72,8,44,67,0]),([w7,w102,w19,w1,w0,w2],[13,3,1,4,16,10,31,9,44,14,2,35,34,67,66,65,72,0]),([w7,w5,w19,w1,w0,w2],[7,16,9,12,3,66,1,22,14,10,2,34]),([w3,w4,w1,w6,w353,w0],[25,15,5,12,4,7,68,74,70,28,11]),([w7,w4,w1,w96,w0],[135,16,17,1,6,72,2,66,70,69,68,65,0]),([w173,w3,w4,w1,w0,w2],[1,10,7,5,8,18,19,70,69,50,13,14,21,36,73,0]),([w179,w3,w4,w1,w0,w2],[2,1,4,8,5,18,15,28,10,24,73,69]),([w7,w12,w4,w1,w35,w0],[1,8,3,16,17,10,7,5,13,2,9,67,66,68,0]),([w3,w4,w1,w196,w0,w2],[1,4,8,25,15,5,20,12,13,30,11,28,69,70,73])]
noncomputable def s12_G5x19:=[([w9,w87,w3,w4,w0,w2],[6,3,1,2,21,7,80,23,36,5,69,73,71]),([w3,w4,w1,w0,w369,w2],[2,1,3,20,8,7,12,5,19,11,69,71]),([w30,w9,w4,w6,w0,w2],[2,22,1,6,21,65,68,70,11,27]),([w9,w3,w10,w111,w0,w2],[6,3,4,1,15,2,21,38,65,88,12,71,129]),([w12,w9,w3,w10,w4,w2],[7,18,6,5,21,2,37,27,65,14,57,33,108,0]),([w9,w5,w3,w107,w0,w2],[6,3,1,21,15,4,2,35,109,5,69,66]),([w223,w87,w3,w4,w0,w2],[6,3,1,2,21,7,82,36,23,83,90]),([w9,w3,w4,w97,w0,w2],[2,1,4,15,21,6,25,11,12,74,65,67]),([w9,w3,w4,w138,w0,w2],[2,1,3,6,15,21,7,79,5]),([w9,w3,w64,w4,w2],[85,18,28,2,5,6,1,4,21,19,70,65,73,84,0]),([w9,w3,w4,w6,w0,w168],[2,1,15,6,4,5,45,76,27,3,21,70,65]),([w9,w3,w4,w65,w6,w0],[6,2,4,1,15,21,76,11,33,5,27,68,65,0])]
noncomputable def s12_G5x20:=[([w7,w4,w1,w35,w6,w0],[1,8,3,5,29,10,7,24,13,2,14,9,17,66,67,70,0]),([w3,w4,w16,w138,w2],[79,2,1,7,11,3,21,15,6,115,71,65,74]),([w3,w133,w16,w0,w2],[91,4,2,1,79,6,26,21,106,14,13,65,75]),([w3,w132,w16,w0,w2],[80,2,1,107,11,3,6,83,79,5,74,0]),([w7,w4,w59,w0,w2],[102,5,8,1,10,17,4,16,72,66,24,78,65,0]),([w7,w102,w4,w1,w0,w2],[2,9,1,8,4,3,16,50,17,13,35,34,67,66,72,0]),([w7,w87,w4,w1,w0,w2],[2,9,1,8,16,70,50,68,13,30,34,78,66,67,72]),([w3,w4,w72,w0,w2],[1,2,3,21,11,76,83,18,6,73,19,70,77,90,0]),([w3,w64,w4,w16,w0,w2],[2,1,4,26,6,21,84,66,11,33,108,70])]
noncomputable def s12_G5x21:=[([w7,w9,w4,w65,w0,w2],[22,5,42,1,6,16,4,72,32,11,2,134,68]),([w3,w4,w16,w97,w0,w2],[2,1,4,25,15,21,6,74,5,18,65,67,66]),([w3,w4,w1,w0,w370,w2],[2,1,4,8,7,12,19,20,5,25,11,28]),([w3,w4,w16,w138,w0,w2],[2,1,3,21,6,7,15,74,12,11,71]),([w9,w3,w133,w0,w2],[84,26,2,13,6,14,28,1,15,4,18,85,75,106]),([w9,w3,w132,w0,w2],[80,2,6,13,1,3,15,40,5,75,82,11,107]),([w245,w87,w3,w4,w0,w2],[1,2,21,3,6,26,9,13,15,83,23,82]),([w30,w9,w4,w0,w2],[72,22,12,4,1,2,6,21,7,9,5,3,27,67,65])]
noncomputable def s12_G5x22:=[([w7,w4,w136,w1,w0,w2],[2,1,17,6,72,22,70,65,24,36,69,66,78]),([w5,w3,w4,w16,w6,w2],[6,25,11,2,26,23,65,7,79,30,33,83,0]),([w87,w3,w4,w16,w0,w2],[2,1,3,21,6,26,80,11,13,27,67,69]),([w9,w3,w64,w4,w0,w2],[6,2,4,1,21,84,66,13,18,5,33,69,73]),([w30,w4,w16,w6,w0,w2],[2,1,7,9,22,6,65,5,18,21]),([w19,w40,w1,w0,w2],[13,4,17,14,31,1,9,78,67,38,8,66,68,0]),([w7,w156,w4,w1,w0,w2],[2,9,37,3,8,4,17,5,66,65,67,72,0]),([w7,w64,w4,w1,w0,w2],[2,9,1,8,17,42,70,66,65,67,72,0]),([w9,w279,w4,w0,w2],[15,4,6,31,21,26,7,5,12,67,3,27,76,65,75]),([w146,w9,w4,w65,w0,w2],[2,1,5,16,6,42,76,7,13,11,4,74])]
noncomputable def s12_D5:=(BN (BN (BN (BN (BN (BL s12_G5x0) (BL s12_G5x1)) (BN (BL s12_G5x2) (BL s12_G5x3))) (BN (BL s12_G5x4) (BL s12_G5x5))) (BN (BN (BL s12_G5x6) (BN (BL s12_G5x7) (BL s12_G5x8))) (BN (BN (BL s12_G5x9) (BL s12_G5x10)) (BL s12_G5x11)))) (BN (BN (BN (BL s12_G5x12) (BL s12_G5x13)) (BN (BN (BL s12_G5x14) (BL s12_G5x15)) (BL s12_G5x16))) (BN (BN (BL s12_G5x17) (BL s12_G5x18)) (BN (BN (BL s12_G5x19) (BL s12_G5x20)) (BN (BL s12_G5x21) (BL s12_G5x22))))))
set_option maxHeartbeats 0 in theorem s12_C5x0 : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x1 : K true s12_T s12_t 4 s12_D4 s12_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x2 : K true s12_T s12_t 4 s12_D4 s12_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C5x3 : K true s12_T s12_t 4 s12_D4 s12_G5x3 = true := rfl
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
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x0) (LL s12_B s12_W s12_I4 s12_C5x1)) (LN (LL s12_B s12_W s12_I4 s12_C5x2) (LL s12_B s12_W s12_I4 s12_C5x3))) (LN (LL s12_B s12_W s12_I4 s12_C5x4) (LL s12_B s12_W s12_I4 s12_C5x5))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x6) (LN (LL s12_B s12_W s12_I4 s12_C5x7) (LL s12_B s12_W s12_I4 s12_C5x8))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x9) (LL s12_B s12_W s12_I4 s12_C5x10)) (LL s12_B s12_W s12_I4 s12_C5x11)))) (LN (LN (LN (LL s12_B s12_W s12_I4 s12_C5x12) (LL s12_B s12_W s12_I4 s12_C5x13)) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x14) (LL s12_B s12_W s12_I4 s12_C5x15)) (LL s12_B s12_W s12_I4 s12_C5x16))) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x17) (LL s12_B s12_W s12_I4 s12_C5x18)) (LN (LN (LL s12_B s12_W s12_I4 s12_C5x19) (LL s12_B s12_W s12_I4 s12_C5x20)) (LN (LL s12_B s12_W s12_I4 s12_C5x21) (LL s12_B s12_W s12_I4 s12_C5x22))))))
noncomputable def s12_G6x0:=[([w38,w3,w4,w1,w6,w0,w2],[1,5,20,25,10,6,26,2,7,71,47,14,19,11,18,4,45,70,66,65,68,67,0]),([w7,w12,w4,w1,w0],[68,7,6,2,1,17,16,4,3,9,10,65,8,5,89,87,0]),([w128,w4,w1,w0,w2],[65,67,10,66,26,5,3,17,42,7]),([w9,w5,w3,w4,w1,w0,w2],[6,3,20,1,2,95,65,4,10,69,5,8,71,66]),([w57,w5,w3,w4,w1,w0,w2],[1,12,2,23,8,3,7,66,26,4,15,5,24,10,35,30,36,69,71,67,68,70,0]),([w9,w3,w4,w65,w0,w2],[1,2,76,5,27,19,4,6,15,39,75,7,25,11,111,82,85,65,73,0]),([w103,w4,w1,w0,w2],[76,74,2,4,17,12,22,67,3,41,69,81,0]),([w30,w4,w1,w0,w2],[67,12,74,7,2,6,5,20,9,65,3,71,0])]
noncomputable def s12_G6x1:=[([w7,w4,w1,w35,w0,w2],[72,17,66,1,3,5,67,6,10,42,9,69,68,65,70,0]),([w13,w3,w4,w1,w35,w0,w2],[1,8,4,5,10,7,29,3,66,18,20,24,13,2,14,25,46,67,70,71,69,68,0]),([w12,w3,w10,w4,w1,w0,w2],[6,26,7,1,20,2,18,37,65,71,66,5,23,19,68,0]),([w3,w4,w116,w0,w2],[76,2,18,3,71,6,21,5,102,1,14,66,70,77,65,73,0]),([w3,w64,w4,w1,w0,w2],[66,26,4,18,2,7,20,6,1,19,28,84,70,8,73,69,65,0]),([w3,w27,w1,w0,w18,w2],[80,1,26,23,14,2,15,3,13,71,10,40,8,68,19,66,99,0]),([w3,w4,w136,w1,w0,w2],[76,2,3,20,18,1,25,15,6,93,23,71,66,70,69,65,0]),([w3,w133,w1,w0,w2],[74,66,4,18,14,2,13,1,84,28,20,69,81,106,0]),([w3,w132,w1,w0,w2],[74,13,2,35,1,71,3,5,20,68,80,69,65,107,0]),([w3,w4,w43,w0,w2],[65,2,69,4,1,5,3,6,19,75,12,70,21,71,66,73,0])]
noncomputable def s12_G6x2:=[([w7,w4,w1,w0,w29,w2],[72,2,4,6,22,1,5,16,67,3,65,69,68,78,66,100,70,0]),([w12,w9,w3,w4,w1,w0,w2],[2,1,8,20,15,93,10,41,65,69,5,74,0]),([w3,w4,w1,w6,w0,w141,w2],[1,25,8,20,5,26,15,12,70,7,11,23,4,45,66,71,68,0]),([w9,w3,w10,w4,w1,w0,w2],[6,3,4,1,2,65,98,10,20,69,8,12,71,66,67]),([w57,w3,w10,w4,w1,w0,w2],[1,5,2,18,3,7,8,71,26,4,24,15,12,10,14,30,36,69,66,68,67,70,0]),([w32,w57,w3,w4,w1,w0,w2],[1,5,15,18,8,3,25,71,2,12,26,4,24,13,35,28,36,69,66,67,68,70,0]),([w12,w5,w3,w4,w1,w0,w2],[6,26,7,1,20,2,23,65,68,12,18,19,27,71,66,0]),([w87,w3,w4,w1,w0,w2],[6,2,7,20,3,1,23,26,71,128,27,19,80,70,73,69,8,65,0]),([w7,w13,w4,w1,w0,w2],[42,9,65,7,68,12,2,6,29,1,70,8,87,67,66,78,72,0])]
noncomputable def s12_G6x3:=[([w124,w4,w1,w0,w2],[67,74,5,1,71,7,6,2,15,4,81,0]),([w38,w3,w1,w0,w18,w2],[109,6,4,3,23,14,51,8,10,15,25,26,71,2,66,67,0]),([w31,w3,w4,w16,w0,w2],[91,1,26,18,4,2,11,96,6,21,19,3,33,5,65,70,67,112,84,79,94,0]),([w3,w4,w16,w0,w2,w55],[79,1,19,11,25,4,6,15,7,103,23,21,30,2,5,83,74,113,75,65,0]),([w7,w4,w40,w1,w0,w2],[68,5,66,9,3,8,37,67,71,65,0]),([w3,w4,w1,w0,w66,w2],[66,29,26,70,15,65,5,23,1,8,10,120,77,69,0]),([w3,w4,w1,w0,w29,w2,w55],[1,6,4,25,5,19,20,7,12,8,66,30,2,11,28,29,3,71,75,69,0]),([w9,w3,w4,w0,w2,w55],[75,6,19,15,1,28,25,5,7,12,21,11,4,30,2,103,82,69,94,65,0])]
noncomputable def s12_G6x4:=[([w7,w4,w1,w6,w0],[7,2,9,12,1,8,22,86,3,65,10,4,5,68,70,11,87,0]),([w7,w4,w16,w0,w2],[67,3,2,22,6,17,1,7,9,11,65,34,4,79,16,100,0]),([w12,w38,w3,w4,w1,w0,w2],[1,6,41,18,25,10,23,20,71,5,4,2,7,8,47,19,27,46,68,67,66,69,0]),([w9,w3,w4,w0,w2,w168],[75,2,1,15,6,4,5,76,12,26,18,39,79,70,82,85,73,65,0]),([w9,w3,w4,w1,w6,w0,w2],[2,1,15,8,41,97,65,10,69,27,74,70,67,0]),([w3,w4,w1,w200,w0,w2],[66,3,20,29,2,1,69,37,98,18,6,122,19,70,68,0]),([w57,w3,w4,w1,w0,w18,w2],[1,12,15,23,3,25,8,66,26,4,24,13,14,2,28,36,5,69,67,68,71,70,0]),([w5,w3,w4,w1,w6,w0,w2],[6,7,26,1,20,2,12,65,70,68,5,19,23,71,66,0])]
noncomputable def s12_G6x5:=[([w7,w40,w1,w0,w2],[68,13,14,2,67,17,9,22,3,66,1,8,38,0]),([w30,w4,w1,w6,w0,w2],[74,7,2,12,9,22,6,29,70,1,10,8,65,87,72,67,0]),([w3,w4,w1,w97,w0,w2],[74,25,66,4,2,29,7,15,5,20,1,10,28,73,69,68,0]),([w3,w4,w1,w138,w0,w2],[68,10,7,15,1,3,20,25,12,71,74,115,69,0]),([w3,w4,w1,w139,w0,w2],[74,76,2,15,3,97,29,28,71,66,68,0]),([w7,w9,w4,w0,w2],[2,22,1,6,4,7,12,9,75,3,65,5,72,67,16,0]),([w7,w4,w1,w0,w98,w2],[68,7,2,65,12,67,37,1,9,6,52,3,4,78,66,87,0]),([w3,w4,w1,w113,w0,w2],[53,1,26,4,55,6,3,69,20,71,132,95,2,109,70,68,0]),([w3,w10,w4,w1,w6,w0,w2],[1,25,2,20,8,7,26,5,65,37,71,12,66,19,11,18,68,70,0]),([w144,w3,w4,w1,w6,w0,w2],[25,1,8,20,5,7,12,26,15,70,11,18,3,45,74,66,124,0])]
noncomputable def s12_G6x6:=[([w3,w4,w195,w0,w2],[65,10,76,4,18,71,6,5,1,19,73,70,68,0]),([w9,w31,w3,w4,w0,w2],[85,26,6,28,2,5,1,4,21,75,11,65,3,33,70,96,69,101,84,0]),([w7,w31,w4,w1,w0,w2],[9,17,66,68,1,8,70,16,2,10,119,72,67,65,0]),([w3,w4,w1,w35,w0,w2,w25],[1,8,4,23,10,7,39,18,13,2,3,66,25,27,45,5,20,71,73,69,65,0]),([w31,w3,w4,w1,w0,w29,w2],[1,5,7,2,4,20,8,10,65,19,3,14,48,11,28,29,67,94,69,70,74,0]),([w9,w3,w27,w4,w1,w0,w2],[1,2,3,8,5,27,92,10,69,7,32,19,4,30,71,74,66,70,67,65,0]),([w47,w9,w3,w4,w1,w0,w2],[1,8,3,15,19,39,5,12,105,69,2,4,7,48,27,71,0])]
noncomputable def s12_G6x7:=[([w9,w3,w4,w1,w0,w2,w55],[1,8,28,15,19,20,5,4,12,103,69,7,30,2,3,74,0]),([w47,w3,w4,w1,w0,w29,w2],[1,5,25,6,3,19,12,7,75,2,4,8,32,48,11,36,29,27,65,71,66,0]),([w3,w27,w4,w16,w0,w2],[1,83,3,23,2,112,92,11,6,19,4,30,5,74,80,67,113,66,79,101,70,0]),([w183,w4,w1,w0,w2],[66,67,5,3,9,17,2,22,20,31,70,68,0]),([w3,w4,w1,w0,w66],[66,29,26,65,2,1,15,5,23,70,8,10,73,69,77,120,0]),([w3,w27,w4,w1,w6,w0],[1,25,70,8,2,3,5,41,12,39,10,29,74,20,7,80,66,65,0])]
noncomputable def s12_G6x8:=[([w7,w19,w1,w0,w2],[68,13,14,10,67,16,4,31,1,44,78,65,0]),([w38,w3,w4,w1,w0,w2,w25],[1,6,3,18,4,25,23,10,2,7,71,8,24,47,27,45,5,20,65,66,73,69,0]),([w7,w38,w4,w1,w0,w2],[72,43,4,6,5,1,10,67,42,66,78,69,65,68,70,0]),([w7,w4,w1,w0,w18,w2],[9,66,16,1,3,8,22,7,12,43,65,4,67,14,2,17,68,72,70,0]),([w7,w27,w4,w1,w0,w2],[16,9,68,17,8,1,70,2,10,66,67,72,65,78,0]),([w13,w38,w3,w4,w1,w0,w2],[1,5,4,25,10,6,3,71,18,20,2,7,8,24,47,14,11,46,67,66,65,69,0]),([w3,w4,w1,w6,w0,w167,w2],[2,1,15,8,26,20,29,5,70,10,27,3,45,76,72,73,68,0]),([w148,w3,w4,w0,w2],[66,3,5,65,69,1,20,10,23,19,73,68,70,0]),([w3,w4,w1,w0,w18,w2,w76],[1,8,3,26,15,12,23,68,24,14,2,28,21,7,5,4,67,99,66,71,65,0]),([w7,w4,w1,w53,w0,w2],[68,7,2,12,9,22,3,67,6,52,65,4,87,78,66,0]),([w7,w4,w1,w6,w0,w2],[2,9,7,68,12,22,29,6,70,1,10,8,65,66,78,72,67,0]),([w32,w31,w3,w1,w0,w2],[84,1,26,13,18,5,2,15,8,4,10,28,66,19,71,68,88,0])]
noncomputable def s12_G6x9:=[([w47,w3,w4,w16,w0,w2],[79,1,19,7,3,6,11,15,105,23,83,2,4,32,33,5,65,74,75,0]),([w3,w4,w50,w1,w0,w2],[66,5,70,23,2,3,1,8,10,39,80,71,69,73,77,0]),([w3,w27,w4,w1,w0,w29,w2],[1,2,3,5,7,27,8,10,65,32,19,4,30,11,36,29,67,74,101,70,69,0]),([w47,w3,w4,w1,w6,w0],[68,7,15,19,1,12,26,29,3,6,41,39,20,4,70,74,66,65,0]),([w48,w4,w1,w0,w2],[65,67,10,74,5,7,1,25,16,3,4,81]),([w3,w4,w1,w96,w0,w2],[66,5,70,23,19,92,1,6,69,39,77,65,0]),([w3,w4,w1,w0,w165,w2],[65,2,70,71,1,8,41,10,29,5,20,15,69,73,77,68,0]),([w9,w3,w27,w4,w0,w2],[6,82,3,27,1,39,2,101,5,75,11,4,30,69,92,70,80,66,94,0]),([w47,w9,w3,w4,w0,w2],[75,1,19,15,6,3,7,12,39,5,82,2,4,11,33,105,69,65,0]),([w3,w4,w1,w198,w0,w2],[70,51,26,18,12,1,2,7,20,6,4,69,71,65,77,96,0]),([w125,w3,w4,w1,w0,w2],[70,53,26,18,12,1,8,7,59,10,4,71,68,77,69,73,66,84,0]),([w3,w4,w1,w65,w0,w2],[76,2,5,27,4,25,1,15,70,6,111,39,66,71,69,77,65,0])]
noncomputable def s12_G6x10:=[([w12,w3,w4,w1,w35,w0,w2],[1,8,20,23,10,7,18,66,5,4,13,2,19,25,27,21,46,68,67,71,69,0]),([w12,w3,w27,w4,w1,w0],[68,125,23,7,6,1,41,27,20,10,4,3,39,74,2,70,80,66,0]),([w7,w19,w4,w1,w0,w2],[68,7,12,78,67,4,16,1,66,65,0]),([w32,w3,w1,w35,w0,w2],[122,88,1,29,19,4,10,8,15,18,2,110,40,71,66,0]),([w3,w4,w1,w35,w6,w0,w2],[1,8,20,5,10,7,29,66,13,2,14,19,25,21,18,4,45,67,70,71,69,68,0]),([w9,w31,w3,w4,w1,w0,w2],[1,5,2,4,8,28,10,20,96,69,7,19,3,14,48,66,65,71,67,0])]
noncomputable def s12_G6x11:=[([w9,w5,w3,w4,w0,w2],[85,3,6,1,26,2,21,7,65,4,23,5,19,12,27,69,73,95,75,0]),([w9,w3,w4,w111,w0,w2],[85,3,1,5,15,76,21,4,6,27,23,7,82,121,73,75,0]),([w7,w9,w4,w1,w0,w2],[72,22,4,1,2,6,5,16,67,3,65,69,66,78,68,70,0]),([w7,w57,w4,w1,w0,w2],[72,22,17,2,6,70,1,68,16,67,24,133,69,66,78,65,0]),([w12,w3,w4,w16,w0,w2],[79,2,6,7,65,1,93,25,21,11,18,23,27,91,83,74,0]),([w9,w3,w4,w6,w0,w2],[6,2,15,65,25,21,1,75,7,74,11,5,12,73,82,85,69,97,0]),([w7,w5,w4,w1,w0,w2],[9,66,1,3,16,8,2,7,12,43,42,4,17,35,65,72,67,78,68,70,0]),([w3,w10,w4,w16,w0,w2],[1,4,65,26,3,7,2,83,11,18,98,37,6,23,19,5,79,0]),([w3,w10,w4,w1,w0,w2,w76],[1,2,5,8,3,26,28,10,29,68,24,15,12,14,21,7,18,4,67,69,71,0]),([w32,w3,w4,w1,w0,w2,w76],[1,8,3,41,26,15,5,29,88,2,12,35,21,7,4,71,67,66,0])]
noncomputable def s12_G6x12:=[([w211,w3,w4,w1,w0],[68,66,25,18,1,12,8,65,15,19,77,71,69,73]),([w3,w4,w16,w6,w0,w2],[1,2,65,7,15,21,97,6,25,74,11,5,18,83,91,79,67,0]),([w12,w9,w3,w4,w0,w2],[75,2,6,15,1,7,21,65,25,5,18,27,69,73,85,82,93,0]),([w232,w3,w4,w0,w2],[65,74,2,12,4,69,5,3,66,71,73]),([w9,w3,w10,w4,w0,w2],[6,3,65,4,26,7,2,37,82,5,11,12,19,21,69,73,98,75,0]),([w5,w3,w4,w16,w0,w2],[91,3,6,26,21,1,2,65,95,11,19,12,7,23,79,0]),([w9,w3,w107,w4,w0,w2],[1,4,6,21,82,12,76,15,27,11,26,25,66,110,65,73,75,0]),([w3,w4,w1,w0,w75,w2],[65,2,70,19,1,69,6,20,25,7,5,12,11,68,77,66,71,0]),([w7,w10,w4,w1,w0,w2],[9,78,7,17,52,37,4,2,8,42,3,65,14,72,66,67,68,70,0]),([w7,w32,w4,w1,w0,w2],[9,65,7,6,22,17,52,4,3,78,8,2,67,35,68,72,66,70,0]),([w5,w3,w4,w1,w0,w2,w76],[1,8,28,26,2,12,3,10,23,15,69,5,24,35,21,7,4,67,66,65,0])]
noncomputable def s12_D6:=(BN (BN (BN (BN (BN (BL s12_G6x0) (BL s12_G6x1)) (BL s12_G6x2)) (BL s12_G6x3)) (BN (BN (BL s12_G6x4) (BL s12_G6x5)) (BL s12_G6x6))) (BN (BN (BN (BL s12_G6x7) (BL s12_G6x8)) (BL s12_G6x9)) (BN (BL s12_G6x10) (BN (BL s12_G6x11) (BL s12_G6x12)))))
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
theorem s12_I6 : LevelNT true s12_T 6 s12_D6 := (LN (LN (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x0) (LL s12_B s12_W s12_I5 s12_C6x1)) (LL s12_B s12_W s12_I5 s12_C6x2)) (LL s12_B s12_W s12_I5 s12_C6x3)) (LN (LN (LL s12_B s12_W s12_I5 s12_C6x4) (LL s12_B s12_W s12_I5 s12_C6x5)) (LL s12_B s12_W s12_I5 s12_C6x6))) (LN (LN (LN (LL s12_B s12_W s12_I5 s12_C6x7) (LL s12_B s12_W s12_I5 s12_C6x8)) (LL s12_B s12_W s12_I5 s12_C6x9)) (LN (LL s12_B s12_W s12_I5 s12_C6x10) (LN (LL s12_B s12_W s12_I5 s12_C6x11) (LL s12_B s12_W s12_I5 s12_C6x12)))))
noncomputable def s12_G7x0:=[([w9,w3,w4,w1,w0,w2],[76,15,4,1,2,5,27,6,73,3,20,65,69,66,71,68,0]),([w57,w3,w4,w1,w0,w2],[76,15,18,1,3,2,12,41,73,6,68,70,69,81,66,71,65,0]),([w3,w10,w4,w1,w0,w2],[71,37,4,7,130,5,18,2,26,65,8,19,3,20,98,14,66,69,68,0]),([w32,w3,w4,w1,w0,w2],[65,20,71,6,7,29,3,26,15,5,2,8,1,35,110,18,69,73,66,68,0]),([w38,w3,w4,w1,w0,w2],[71,6,23,4,69,131,5,73,51,20,1,10,66,65,68,0]),([w47,w3,w4,w1,w0,w2],[68,7,12,6,71,29,3,19,15,105,2,74,32,48,69,65,66,0]),([w3,w4,w1,w6,w0,w2],[1,2,25,87,15,26,5,20,74,65,97,8,10,7,70,12,41,11,45,71,66,69,0]),([w5,w3,w4,w1,w0,w2],[66,3,26,6,23,12,1,20,2,65,25,19,95,8,35,71,69,68,0]),([w12,w3,w4,w1,w0,w2],[68,7,2,6,18,27,20,1,25,65,10,93,5,41,46,74,66,71,69,87,0]),([w3,w27,w4,w1,w0,w2],[71,23,119,3,7,5,2,1,8,68,92,10,30,36,70,66,69,73,65,0]),([w3,w4,w1,w0,w18,w2],[65,66,1,3,26,23,12,4,15,25,8,14,2,121,81,71,73,69,68,0])]
noncomputable def s12_G7x1:=[([w3,w4,w1,w35,w0,w2],[66,29,3,69,1,20,6,73,10,39,18,19,71,65,68,0]),([w7,w4,w1,w0,w2],[2,7,12,17,9,1,8,3,67,22,10,4,68,81,0]),([w13,w3,w4,w1,w0,w2],[65,19,1,4,2,5,3,8,25,68,7,111,70,20,12,11,46,87,66,71,69,73,0]),([w3,w4,w1,w0,w2,w55],[74,25,66,29,1,4,6,5,15,19,30,2,103,28,20,69,65,71,0]),([w9,w3,w4,w0,w2],[6,2,4,100,15,21,1,7,5,27,3,69,65,73,71,68,0]),([w3,w4,w16,w0,w2],[1,4,2,123,26,11,55,3,73,7,6,65,19,21,5,100,0]),([w3,w4,w1,w0,w2,w76],[74,76,2,29,1,3,15,73,12,41,69,7,71,66,65,0]),([w3,w4,w1,w0,w29,w2],[65,2,20,69,6,3,1,73,5,19,27,71,66,100,68,0]),([w3,w4,w1,w0,w2,w25],[74,65,2,4,25,1,6,10,18,27,7,3,114,45,5,20,71,66,73,69,0]),([w31,w3,w4,w1,w0,w2],[66,26,18,1,4,5,2,8,28,70,68,20,10,48,96,71,81,69,65,0])]
noncomputable def s12_D7:=(BN (BL s12_G7x0) (BL s12_G7x1))
set_option maxHeartbeats 0 in theorem s12_C7x0 : K true s12_T s12_t 6 s12_D6 s12_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s12_C7x1 : K true s12_T s12_t 6 s12_D6 s12_G7x1 = true := rfl
theorem s12_I7 : LevelNT true s12_T 7 s12_D7 := (LN (LL s12_B s12_W s12_I6 s12_C7x0) (LL s12_B s12_W s12_I6 s12_C7x1))
noncomputable def s12_G8x0:=[([w3,w4,w1,w0,w2],[1,2,4,25,5,81,15,18,3,8,10,73,7,12,26,20,0])]
noncomputable def s12_D8:=(BL s12_G8x0)
theorem s12_C8x0 : K true s12_T s12_t 7 s12_D7 s12_G8x0 = true := rfl
theorem s12_I8 : LevelNT true s12_T 8 s12_D8 := (LL s12_B s12_W s12_I7 s12_C8x0)
theorem s12_L : LowN true s12_R s12_T 9 := lowSearchT s12_B s12_I8 48 (rfl)
def s13_T : Nat := 0x78a078a078a078a078a078a078a078a
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,3,1]),(0xcccccccccccccccccccccccccccccccc,4,[0,2,3])]
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s13_B s5_B s5_L rfl,mkSlice (w:=2) s13_B s3_B s3_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (0,[(0,0,2)]))) (RL (0,[])))
def s13_t : Tabs := (3,18,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (9,11)) (RL (3,5))) (RL (3,2))) (RN (RL (1,0)) (RL (7,6)))) (RN (RN (RL (3,11)) (RL (7,11))) (RN (RL (8,0)) (RL (9,0))))) (RN (RN (RN (RN (RL (1,5)) (RL (9,13))) (RL (8,2))) (RN (RL (10,11)) (RL (7,14)))) (RN (RN (RL (7,5)) (RL (10,12))) (RN (RL (8,12)) (RL (3,4)))))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D1 : BTree StP := BL []
theorem s13_I1 : LevelNT true s13_T 1 s13_D1 := levelEmpty
noncomputable def s13_G2x0:=[([w24,w80,w0],[5,1,4,3,11])]
noncomputable def s13_D2:=(BL s13_G2x0)
theorem s13_C2x0 : K true s13_T s13_t 1 s13_D1 s13_G2x0 = true := rfl
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := (LL s13_B s13_W s13_I1 s13_C2x0)
noncomputable def s13_G3x0:=[([w80,w3,w338,w0],[11,10,2,16,1,19]),([w24,w3,w4,w0],[2,3,1,13,6,4,11,0]),([w3,w307,w1,w0],[1,5,2,8,3,10,17,19]),([w278,w3,w1,w0],[9,2,4,12,3,7,5,20]),([w80,w1,w0,w14],[2,1,4,9,11,3,5,10,0]),([w8,w80,w1,w0],[2,1,4,12,3])]
noncomputable def s13_D3:=(BL s13_G3x0)
set_option maxHeartbeats 0 in theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
noncomputable def s13_G4x0:=[([w80,w3,w1,w0],[2,10,3,12,1,4,5,21,9,19,0]),([w15,w3,w4,w1,w0],[4,18,1,2,5,13,6,3,14,7]),([w8,w3,w4,w1,w0],[1,2,8,4,6,5,3,7,15,0]),([w3,w4,w1,w0,w14],[1,2,8,4,6,14,3,5,7,19,20,0]),([w17,w3,w4,w1,w0],[1,8,2,4,5,6,7,9,3,15,19,0])]
noncomputable def s13_D4:=(BL s13_G4x0)
set_option maxHeartbeats 0 in theorem s13_C4x0 : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_C4x0)
noncomputable def s13_G5x0:=[([w3,w4,w1,w0],[5,19,2,7,8,20,3,1,6,4,0])]
noncomputable def s13_D5:=(BL s13_G5x0)
theorem s13_C5x0 : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_C5x0)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 5 (rfl)
def s14_T : Nat := 0x1aa01aa01aa01aa01aa01aa01aa01aa
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s14_t : Tabs := (1,0,s14_C.map (mkCut true s14_Z),RE,RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s14_D4:=(BL s14_G4x0)
theorem s14_C4x0 : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_C4x0)
theorem s14_L : LowN true s14_R s14_T 5 := lowSearchT s14_B s14_I4 5 (rfl)
def s15_T : Nat := 0x28a028a028a028a028a028a028a028a
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := []
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  intro s hs; cases hs
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s15_t : Tabs := (0,8,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (9,8)) (RL (9,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RN (RL (1,5)) (RL (3,11))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0:=[([w3,w4,w1,w0],[1,4,5,6,2,3,7,8])]
noncomputable def s15_D3:=(BL s15_G3x0)
theorem s15_C3x0 : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LL s15_B s15_W s15_I2 s15_C3x0)
theorem s15_L : LowN true s15_R s15_T 4 := lowSearchT s15_B s15_I3 5 (rfl)
def s16_T : Nat := 0x1aacf0a01aacf0a01aacf0a01aacf0a
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,5,21)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,6,[0,4,2,3]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,4,[1,4,3]),(0xf0f00000f0f00000f0f00000f0f0000,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x3030303030303030303030303030303,4,[0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0x33330000333300003333000033330000,4,[0,2,3]),(0xffff0000ffff0000ffff0000ffff,4,[3,1,0,2]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0x55555555555555555555555555555555,4,[3,1,2,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,3,[0,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s13_B s13_L rfl,mkSlice (w:=5) s16_B s2_B s2_L rfl,mkSlice (w:=16) s16_B s3_B s3_L rfl,mkSlice (w:=2) s16_B s8_B s8_L rfl,mkSlice (w:=0) s16_B s5_B s5_L rfl,mkSlice (w:=6) s16_B s2_B s2_L rfl,mkSlice (w:=16) s16_B s3_B s3_L rfl,mkSlice (w:=0) s16_B s11_B s11_L rfl,mkSlice (w:=16) s16_B s14_B s14_L rfl,mkSlice (w:=0) s16_B s15_B s15_L rfl,mkSlice (w:=2) s16_B s10_B s10_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(0,0,2)]))) (RL (0,[(2,0,3)]))) (RN (RL (0,[])) (RL (0,[(0,0,1)])))) (RN (RN (RN (RL (9,[])) (RL (0,[(1,0,3),(0,0,1)]))) (RL (4,[(0,1,2)]))) (RN (RL (1,[(0,0,2)])) (RL (6,[(3,1,2)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (0,[(3,0,3),(3,4,1)]))) (RL (0,[(0,0,3)]))) (RN (RL (8,[])) (RL (1,[(1,0,1)])))) (RN (RN (RL (4,[])) (RL (0,[(1,0,3),(0,4,1)]))) (RN (RL (3,[(2,0,2)])) (RL (0,[(1,0,3),(2,4,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (2,[(0,1,2)]))) (RL (2,[(3,1,2)]))) (RN (RL (1,[(3,0,2)])) (RL (0,[(0,0,1),(1,4,2)])))) (RN (RN (RL (7,[])) (RL (5,[(2,0,1)]))) (RN (RL (3,[(1,0,2)])) (RL (2,[(1,0,1)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(1,0,1),(0,3,2)]))) (RL (0,[(1,0,3)]))) (RN (RL (10,[])) (RL (0,[(2,0,3),(0,0,1)])))) (RN (RN (RL (3,[])) (RL (0,[(3,0,3)]))) (RN (RL (5,[(0,0,2)])) (RL (1,[(2,0,1)])))))))
def s16_t : Tabs := (37,66,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RN (RL (24,25)) (RL (15,31))) (RL (1,16))) (RN (RL (24,16)) (RL (21,20)))) (RN (RN (RL (23,22)) (RL (1,25))) (RN (RL (23,7)) (RL (8,28))))) (RN (RN (RN (RL (21,5)) (RL (17,16))) (RN (RL (11,26)) (RL (17,0)))) (RN (RN (RL (24,26)) (RL (14,20))) (RN (RL (23,28)) (RL (1,4)))))) (RN (RN (RN (RN (RL (1,5)) (RL (24,0))) (RN (RL (11,25)) (RL (21,29)))) (RN (RN (RL (24,28)) (RL (14,6))) (RN (RL (21,7)) (RL (9,16))))) (RN (RN (RN (RL (9,25)) (RL (23,27))) (RN (RL (3,2)) (RL (1,13)))) (RN (RN (RL (15,13)) (RL (8,16))) (RN (RL (21,25)) (RL (19,20))))))) (RN (RN (RN (RN (RN (RN (RL (1,0)) (RL (11,27))) (RL (23,31))) (RN (RL (19,27)) (RL (17,2)))) (RN (RN (RL (10,2)) (RL (14,26))) (RN (RL (9,13)) (RL (8,2))))) (RN (RN (RN (RL (8,12)) (RL (11,2))) (RN (RL (15,7)) (RL (8,26)))) (RN (RN (RL (3,7)) (RL (19,26))) (RN (RL (21,13)) (RL (15,18)))))) (RN (RN (RN (RN (RL (14,12)) (RL (3,27))) (RN (RL (14,7)) (RL (15,12)))) (RN (RN (RL (17,25)) (RL (15,27))) (RN (RL (9,0)) (RL (8,13))))) (RN (RN (RN (RL (8,0)) (RL (23,29))) (RN (RL (1,2)) (RL (15,30)))) (RN (RN (RL (10,26)) (RL (23,5))) (RN (RL (14,30)) (RL (21,28)))))))),RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D1 : BTree StP := BL []
theorem s16_I1 : LevelNT true s16_T 1 s16_D1 := levelEmpty
noncomputable def s16_G2x0:=[([w24,w41,w6],[2,1,4,11])]
noncomputable def s16_D2:=(BL s16_G2x0)
theorem s16_C2x0 : K true s16_T s16_t 1 s16_D1 s16_G2x0 = true := rfl
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := (LL s16_B s16_W s16_I1 s16_C2x0)
noncomputable def s16_G3x0:=[([w24,w41,w0,w2],[1,2,19,12,6,70,68,67,0]),([w135,w1,w6,w117],[6,4,1,11,24,9,17,68]),([w41,w1,w6,w14],[6,4,1,11,9,2,17,0]),([w239,w21,w1,w2],[2,3,5,4,11,9,19,10]),([w33,w45,w14,w2],[6,19,4,1,2,5,10,37,82]),([w24,w11,w10,w6],[2,1,13,9,4,11,0]),([w8,w122,w86,w4],[3,4,6,2,20,24,14,8,19]),([w263,w21,w1,w2],[2,3,11,8,9,1,4])]
noncomputable def s16_D3:=(BL s16_G3x0)
set_option maxHeartbeats 0 in theorem s16_C3x0 : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_C3x0)
noncomputable def s16_G4x0:=[([w12,w3,w63,w1,w0],[2,6,3,15,1,7,21,10,68]),([w5,w78,w1,w0,w2],[3,7,5,2,6,1,28,70]),([w45,w328,w1,w0,w2],[6,5,19,2,3,20,15,29,8,9,71,73]),([w149,w5,w3,w6,w0],[2,3,1,6,4,8,39,69,68]),([w68,w110,w1,w0,w2],[2,6,5,7,3,4,29,8,9,73,78]),([w34,w45,w1,w0,w2],[2,6,5,8,4,9,29,10,3,11,59,68,69])]
noncomputable def s16_G4x1:=[([w37,w4,w20,w0,w54],[4,20,8,2,1,3,14,6,44,23,70,73,67,69]),([w215,w3,w4,w1,w0],[2,4,3,6,17,36,24,14,71,77,75,74]),([w8,w10,w44,w0,w2],[6,5,3,13,4,2,31,9,1,8,59,76])]
noncomputable def s16_G4x2:=[([w8,w110,w1,w0,w2],[6,5,7,3,29,1,10,4,73]),([w240,w110,w1,w0,w2],[6,5,7,3,2,29,8,4,1,10,75]),([w15,w109,w1,w0,w2],[6,5,7,2,3,26,67,18]),([w8,w45,w1,w0,w2],[6,5,19,3,29,1,10,4,68]),([w213,w45,w1,w0,w2],[6,5,19,3,29,8,2,4,1,10,75]),([w33,w3,w41,w0,w2],[3,2,31,8,16,6,69,33,68,70,73,72]),([w237,w3,w41,w0,w2],[2,31,42,8,3,6,33,99,68,70,69]),([w3,w41,w1,w6,w0],[2,3,4,11,5,19,16,8,7,68,69,0]),([w5,w3,w42,w6,w0],[2,3,1,6,15,8,39,69,68]),([w23,w325,w1,w0,w2],[2,6,7,8,4,82,29,17,68,78])]
noncomputable def s16_G4x3:=[([w78,w49,w1,w0,w2],[24,6,28,4,5,7,20,9,3,67]),([w33,w3,w63,w0,w2],[2,3,11,1,10,31,7,67,69]),([w34,w52,w193,w1,w0],[8,6,3,5,21,10,24,20,68]),([w88,w34,w1,w0,w2],[1,4,3,23,11,5,21,68,69]),([w123,w34,w1,w0,w2],[6,5,3,21,2,1,4,8,20,10,69]),([w3,w188,w1,w0,w2],[26,10,1,12,16,7,11,78,22,70])]
noncomputable def s16_G4x4:=[([w122,w86,w3,w4,w0],[2,3,4,6,31,14,21,24,39,73,70,67,72,0]),([w90,w15,w1,w0,w2],[2,6,5,7,9,26,3,67,12]),([w78,w10,w1,w0,w2],[2,6,5,7,13,1,4,3,20,67,70]),([w3,w131,w44,w0,w2],[2,3,16,6,5,20,10,8,70,71,72]),([w68,w260,w1,w0,w2],[3,10,12,16,5,6,78,67]),([w34,w297,w1,w0,w2],[6,10,12,21,5,3,4,74,69])]
noncomputable def s16_G4x5:=[([w248,w3,w110,w0,w2],[2,5,7,3,6,1,29,8,9,70,75]),([w181,w4,w1,w0,w2],[6,4,20,5,21,14,29,69,70,72,75,71]),([w78,w92,w1,w0,w2],[6,2,13,28,5,7,4,26,20,3,67,71]),([w12,w8,w5,w11,w1],[6,3,1,5,10,20,4,8,7,12]),([w238,w3,w45,w0,w2],[5,2,19,3,6,1,29,8,9,70,73]),([w3,w63,w1,w6,w0],[15,2,3,11,1,7,19,12,68]),([w23,w188,w1,w0,w2],[6,10,12,16,7,78,26,20,11,67]),([w9,w23,w4,w6,w0],[2,13,1,4,69,24,20,87])]
noncomputable def s16_G4x6:=[([w5,w3,w305,w1,w2],[2,3,7,1,6,5,10,9,72,75,70])]
noncomputable def s16_G4x7:=[([w21,w181,w4,w1,w2],[4,3,21,5,2,9,20,29,6,14,71]),([w8,w123,w21,w1,w2],[3,11,5,20,2,9,8,4,13,19,10,0]),([w8,w86,w4,w52,w1],[4,6,14,5,2,9,20,8,10,1,27,0]),([w11,w4,w1,w0,w204],[4,6,8,14,1,5,27,9,10,24,68,71]),([w5,w3,w1,w54,w25],[2,3,11,1,15,7,8,36,77]),([w8,w5,w21,w1,w2],[3,11,5,10,1,12,20,2,9,4,13]),([w3,w311,w1,w0,w2],[2,3,5,6,1,7,75,72,67,69]),([w3,w1,w197,w6,w0],[2,3,15,1,6,18,70,68,73,69]),([w11,w10,w1,w6,w14],[6,4,1,5,13,11,9,10,2,17,0]),([w34,w4,w1,w0,w36],[2,4,6,8,5,14,1,24,10,27,69,71]),([w21,w3,w131,w1,w2],[2,6,5,3,10,15,12,1,9,11,68,71])]
noncomputable def s16_G4x8:=[([w8,w175,w4,w1,w2],[4,3,5,21,6,20,2,24,8,10,14]),([w33,w56,w0,w14,w2],[6,1,19,2,20,31,27,50,67,82,71,0]),([w12,w24,w11,w4,w0],[6,13,1,9,4,12,7,20,69,18]),([w3,w93,w1,w6,w0],[2,15,3,11,1,68,4,69]),([w8,w86,w4,w1,w2],[4,3,5,11,2,9,8,20,10,1,14,27]),([w11,w187,w4,w0,w2],[4,20,31,13,67,1,82]),([w8,w21,w10,w1,w2],[3,5,11,4,8,13,29,18,2,9,10,1]),([w8,w5,w62,w1,w2],[3,7,5,6,10,29,8,4,68]),([w30,w17,w10,w1,w2],[15,13,3,11,5,29,2,9,8,1]),([w135,w1,w0,w117,w2],[6,4,7,12,24,1,29,34,11,68,70,71,0])]
noncomputable def s16_G4x9:=[([w45,w1,w0,w14,w2],[6,5,19,3,2,9,1,20,4,81]),([w24,w3,w10,w6,w2],[6,13,15,9,11,1,5,7,0]),([w8,w180,w21,w1,w2],[3,5,11,4,13,29,2,9,10,8,1,0]),([w21,w3,w45,w1,w2],[2,8,5,15,3,12,11,29,19,9,71]),([w5,w3,w1,w6,w28],[2,3,11,1,15,7,19,8,36]),([w5,w61,w62,w1,w2],[3,7,5,6,1,4,2,67,74,68]),([w23,w4,w20,w6,w0],[4,9,6,26,13,8,11,20,69,67,71]),([w246,w90,w3,w0,w2],[5,42,1,12,10,6,3,2,70,73]),([w24,w34,w4,w0,w2],[3,4,1,12,5,21,9,14,18,71])]
noncomputable def s16_G4x10:=[([w5,w33,w3,w6,w0],[3,11,2,1,4,8,39,69]),([w24,w11,w4,w6,w0],[1,9,4,11,13,20,69,12,0]),([w85,w5,w3,w1,w0],[2,3,6,1,68,9]),([w11,w158,w1,w0,w2],[12,6,8,9,11,68,72,5,40,73,67]),([w22,w41,w1,w0,w2],[12,8,6,2,11,68,73,3,67,34]),([w172,w11,w4,w1,w0],[4,23,1,5,6,14,17,20,27,68,67]),([w5,w34,w50,w1,w0],[1,9,3,6,5,21,68]),([w85,w3,w4,w43,w0],[2,5,4,14,30,9,36,1,70,69,68])]
noncomputable def s16_G4x11:=[([w24,w11,w10,w0,w2],[2,1,21,13,9,6,4,5,20,12,68,0]),([w8,w4,w52,w1,w166],[2,9,4,6,14,1,19,8,10,62,5]),([w24,w104,w4,w0,w2],[1,4,2,12,20,7,24,19,70,68,67])]
noncomputable def s16_G4x12:=[([w8,w122,w4,w52,w0],[4,2,8,3,9,6,1,14,19,10,67,0]),([w11,w109,w1,w0,w2],[6,8,18,1,11,76,72,68,69]),([w11,w45,w1,w14,w2],[6,12,4,2,11,17,29,9,5,10,82,0])]
noncomputable def s16_G4x13:=[([w41,w1,w20,w0,w2],[19,12,8,3,2,69,67,6,26,44,68]),([w3,w1,w350,w0,w2],[2,3,12,8,9,19,6,42,73,70]),([w3,w312,w1,w0,w2],[2,3,8,7,11,1,75,17,70,71,69,72]),([w3,w93,w43,w0,w2],[2,4,3,8,7,6,1,35,69,67,70,68]),([w3,w330,w1,w0,w2],[2,3,12,8,9,11,67,69]),([w11,w106,w1,w0,w118],[10,6,12,3,9,1,5,69,82,72]),([w3,w93,w349,w0,w2],[2,42,8,39,4,3,6,1,5,67,69,68]),([w3,w316,w1,w0,w2],[24,8,9,6,5,7,14,20,70,77]),([w257,w3,w1,w0,w2],[2,3,11,1,10,12,7,74,72]),([w33,w3,w45,w0,w2],[6,2,19,4,3,8,73,37,17,78,70,0]),([w153,w23,w4,w1,w6],[4,6,7,10,2,13,1,20,24,3,11,68,71])]
noncomputable def s16_G4x14:=[([w89,w3,w1,w0,w36],[2,4,3,10,1,6,7,8,70,68]),([w150,w3,w1,w0,w36],[2,4,3,10,7,6,1,12,70]),([w24,w77,w11,w0,w2],[2,12,20,4,13,1,37,21,5,68,70]),([w3,w309,w1,w0,w2],[2,3,27,7,6,1,70,71,75,69])]
noncomputable def s16_G4x15:=[([w11,w4,w1,w6,w73],[4,9,1,6,13,23,11,20,17,68]),([w8,w158,w1,w0,w2],[7,5,6,1,9,8,12,10,73,88]),([w8,w41,w1,w0,w2],[3,1,11,19,2,8,12,10,17,68,67]),([w3,w41,w44,w0,w2],[3,2,31,8,16,67,33,69,68]),([w23,w4,w114,w0,w2],[2,4,7,26,13,8,10,6,17,70,69,67]),([w23,w135,w1,w6,w0],[11,24,4,7,8,13,20,9,6,68,71,0]),([w13,w24,w3,w10,w2],[6,1,13,15,9,7,17,18,5,21,70,68]),([w3,w308,w1,w0,w2],[2,3,8,7,11,1,75,17,71,70,69,72]),([w3,w41,w351,w0,w2],[2,31,8,42,4,3,33,5,68,67,69]),([w23,w4,w1,w6,w117],[4,6,1,7,13,10,26,2,11,20,17,71,68,0]),([w3,w131,w1,w28,w2],[2,3,11,1,7,15,8,19,10,68]),([w85,w3,w51,w1,w0],[2,4,3,6,9,68,1,69])]
noncomputable def s16_G4x16:=[([w234,w3,w4,w0,w2],[4,1,31,7,22,70,15,20,21,19,71,75,72]),([w3,w63,w44,w0,w2],[2,3,11,10,31,16,33,70,71,72]),([w41,w1,w0,w14,w2],[6,19,1,12,2,29,9,3,11,8,67,68,0]),([w90,w11,w1,w0,w2],[10,6,12,1,11,72,9,69,5,3,67,88]),([w3,w45,w1,w28,w2],[2,3,19,29,15,11,12,10,8,5,71]),([w5,w23,w1,w6,w0],[2,6,1,4,11,68,3,10,20,69]),([w23,w187,w4,w0,w2],[4,20,31,7,82,1,68]),([w3,w63,w1,w0,w2],[2,3,11,1,10,12,7,77,72])]
noncomputable def s16_D4:=(BN (BN (BN (BN (BN (BL s16_G4x0) (BN (BL s16_G4x1) (BL s16_G4x2))) (BN (BL s16_G4x3) (BN (BL s16_G4x4) (BL s16_G4x5)))) (BL s16_G4x6)) (BN (BN (BL s16_G4x7) (BN (BL s16_G4x8) (BL s16_G4x9))) (BL s16_G4x10))) (BN (BN (BL s16_G4x11) (BN (BL s16_G4x12) (BL s16_G4x13))) (BN (BL s16_G4x14) (BN (BL s16_G4x15) (BL s16_G4x16)))))
set_option maxHeartbeats 0 in theorem s16_C4x0 : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x1 : K true s16_T s16_t 3 s16_D3 s16_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x2 : K true s16_T s16_t 3 s16_D3 s16_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x3 : K true s16_T s16_t 3 s16_D3 s16_G4x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x4 : K true s16_T s16_t 3 s16_D3 s16_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x5 : K true s16_T s16_t 3 s16_D3 s16_G4x5 = true := rfl
theorem s16_C4x6 : K true s16_T s16_t 3 s16_D3 s16_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x7 : K true s16_T s16_t 3 s16_D3 s16_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x8 : K true s16_T s16_t 3 s16_D3 s16_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x9 : K true s16_T s16_t 3 s16_D3 s16_G4x9 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x10 : K true s16_T s16_t 3 s16_D3 s16_G4x10 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x11 : K true s16_T s16_t 3 s16_D3 s16_G4x11 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x12 : K true s16_T s16_t 3 s16_D3 s16_G4x12 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x13 : K true s16_T s16_t 3 s16_D3 s16_G4x13 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x14 : K true s16_T s16_t 3 s16_D3 s16_G4x14 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x15 : K true s16_T s16_t 3 s16_D3 s16_G4x15 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C4x16 : K true s16_T s16_t 3 s16_D3 s16_G4x16 = true := rfl
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I3 s16_C4x0) (LN (LL s16_B s16_W s16_I3 s16_C4x1) (LL s16_B s16_W s16_I3 s16_C4x2))) (LN (LL s16_B s16_W s16_I3 s16_C4x3) (LN (LL s16_B s16_W s16_I3 s16_C4x4) (LL s16_B s16_W s16_I3 s16_C4x5)))) (LL s16_B s16_W s16_I3 s16_C4x6)) (LN (LN (LL s16_B s16_W s16_I3 s16_C4x7) (LN (LL s16_B s16_W s16_I3 s16_C4x8) (LL s16_B s16_W s16_I3 s16_C4x9))) (LL s16_B s16_W s16_I3 s16_C4x10))) (LN (LN (LL s16_B s16_W s16_I3 s16_C4x11) (LN (LL s16_B s16_W s16_I3 s16_C4x12) (LL s16_B s16_W s16_I3 s16_C4x13))) (LN (LL s16_B s16_W s16_I3 s16_C4x14) (LN (LL s16_B s16_W s16_I3 s16_C4x15) (LL s16_B s16_W s16_I3 s16_C4x16)))))
noncomputable def s16_G5x0:=[([w30,w4,w46,w1,w0,w2],[6,8,5,14,23,10,15,2,4,27,1,11,17,68,67,72]),([w242,w3,w4,w1,w0,w2],[2,4,3,5,6,7,18,17,9,14,19,77,71,74,72]),([w3,w4,w16,w0,w73,w2],[4,9,5,1,7,6,70,21,12,11,67,73]),([w225,w3,w4,w1,w0,w2],[2,4,3,5,6,7,34,17,9,14,19,71,77,75,74,72]),([w172,w3,w4,w1,w0,w2],[4,6,1,22,17,5,11,14,15,27,72,77,75,74,0]),([w12,w3,w49,w1,w0,w2],[4,24,3,6,1,5,17,68,8,7,11,35,71,76]),([w3,w10,w1,w0,w54,w2],[2,3,11,15,1,13,17,8,10,7]),([w8,w5,w17,w1,w0,w2],[3,7,6,5,1,79,18,4,10,21,0]),([w3,w10,w44,w0,w2],[79,16,5,2,3,8,13,9,17,92,6,70,73,72,0]),([w123,w21,w3,w1,w0,w2],[3,2,5,6,16,15,13,10,12,75,80,0]),([w3,w10,w1,w0,w74,w2],[2,3,5,6,1,7,4,13,76,8]),([w101,w5,w3,w1,w0,w2],[2,3,1,6,5,7,73]),([w224,w101,w3,w1,w0,w2],[2,7,5,1,3,6,73])]
noncomputable def s16_G5x1:=[([w219,w3,w4,w1,w0,w2],[23,15,3,1,11,8,5,10,14,27,17,72,74]),([w3,w110,w1,w0,w2],[79,7,2,5,6,8,9,17,70,3,11,72,77,71,75,0]),([w5,w3,w1,w0,w140,w2],[2,3,1,6,5,7,73]),([w127,w3,w10,w1,w0,w2],[3,15,2,5,11,13,8,1,12,7,29,9,10,17,73,70]),([w3,w109,w1,w0,w2],[76,8,7,1,5,6,3,17,21,11,74,72,77,80,0]),([w3,w92,w1,w0,w54,w2],[2,3,4,8,11,1,13,17,24,10,71]),([w3,w4,w1,w0,w54,w25],[2,4,3,11,1,17,24,14,19,5,25,72,68,0]),([w3,w4,w1,w334,w0,w2],[4,6,9,5,1,14,7,8,21,10,19,72,74,75,67]),([w5,w17,w61,w1,w0,w2],[3,7,6,5,1,2,4,28,10,16,18,38,80,67]),([w3,w45,w1,w0,w2],[2,6,16,5,8,70,3,9,17,75,71,29,11,102,72,69,0]),([w62,w3,w10,w1,w0,w2],[2,5,3,7,4,6,13,1,8,29,17,9,76,68]),([w62,w3,w4,w1,w18,w2],[2,5,3,9,7,6,4,1,8,14,19,68,74,76]),([w30,w3,w10,w1,w0,w2],[5,16,6,3,15,13,8,2,12,1,10,68,0]),([w37,w9,w3,w4,w6,w0],[4,2,1,13,3,69,22,6,32,24,87,0])]
noncomputable def s16_G5x2:=[([w8,w4,w192,w1,w0,w2],[15,6,5,7,14,1,81,2,67,8]),([w5,w3,w155,w1,w0,w2],[2,3,1,5,7,26,4,73,9]),([w12,w100,w3,w4,w1,w0],[4,6,14,2,7,5,1,19,9,27,12,24,17,36,71,72,69,0]),([w8,w62,w4,w1,w0,w2],[4,6,7,5,13,2,67,17,24,1,0]),([w8,w3,w109,w1,w0,w2],[6,7,3,5,1,8,18,28,21,10,71,75,67,0]),([w5,w21,w3,w1,w0,w2],[3,2,5,6,16,15,13,12,1,10,18,68,74,0]),([w11,w3,w63,w1,w0,w2],[6,10,12,3,16,2,1,7,33,11,77,67,74,0]),([w3,w10,w1,w0,w75],[87,79,2,1,4,40,70,69,68]),([w3,w10,w43,w0,w2],[95,2,79,7,8,4,70,1,5,69,73]),([w5,w154,w1,w0,w2],[78,1,20,5,3,11,2,16,13,4,10,68]),([w23,w135,w1,w0,w2],[82,8,12,6,24,4,7,68,73,71,0]),([w12,w48,w3,w4,w1,w0],[4,6,14,7,41,15,17,71,19,36,72])]
noncomputable def s16_G5x3:=[([w8,w4,w327,w1,w0,w2],[6,15,5,7,1,8,81,2,67]),([w8,w15,w10,w1,w0,w2],[3,5,7,26,13,4,29,28,1,10,75,67,0]),([w5,w15,w106,w1,w0,w2],[3,7,5,6,2,1,9,29,15,18,20,10,81,71,70]),([w3,w49,w1,w0,w54,w2],[24,3,11,1,8,4,13,17,10,71]),([w8,w4,w44,w0,w2],[88,5,21,6,14,4,2,8,17,71,13,1,67,69,0]),([w5,w90,w3,w1,w0,w2],[1,6,7,16,3,10,5,81,12,18,38,71,73,70]),([w12,w11,w3,w4,w44,w0],[4,6,14,31,2,17,69,44,27,5,24,39,71,67,72]),([w7,w5,w3,w1,w6,w0],[3,11,15,9,1,68,22,2,7]),([w68,w317,w1,w0,w2],[78,9,8,5,6,3,24,4,7,71,17,20,11,69,75,80,0]),([w236,w3,w4,w0,w2],[2,32,5,70,1,73,67,69]),([w34,w193,w1,w0,w2],[6,8,34,5,3,21,4,24,68,71,69,70,80,0]),([w3,w130,w108,w1,w0,w2],[4,6,12,10,14,5,9,72,67,19,7,68]),([w48,w3,w4,w42,w0,w2],[3,8,4,7,22,11,15,72,9,14,19,17,69])]
noncomputable def s16_G5x4:=[([w8,w4,w112,w1,w0,w2],[6,4,5,21,14,81,2,1,28,80]),([w8,w5,w3,w1,w0,w2],[7,3,6,5,1,2,8,10,38,21,86,71,67]),([w24,w3,w4,w6,w0,w2],[3,4,11,9,1,13,5,22,12,7,30,0]),([w214,w3,w4,w1,w0,w2],[4,1,3,11,8,5,7,15,28,21,14,10,19,77,71,75,74,67]),([w17,w61,w4,w1,w0,w2],[5,16,6,14,4,2,28,18,1,24,80,71]),([w21,w3,w4,w44,w0,w2],[2,3,4,5,11,31,9,71,14,39,27,67,92,70,69,72]),([w3,w4,w1,w6,w0,w98],[15,3,1,9,11,68,19,22,27,5,69]),([w149,w5,w3,w50,w0,w2],[2,3,1,6,7,39,10,9,70,8,69]),([w30,w5,w3,w1,w0,w2],[5,3,6,16,15,13,10,22,2,8]),([w147,w3,w4,w1,w6,w0],[15,3,6,7,8,22,4,71,69,78,67]),([w153,w23,w4,w1,w0,w2],[6,4,7,2,12,9,13,34,1,11,68,78,67,71,0]),([w48,w3,w4,w1,w6,w0],[15,3,11,8,7,22,4,71,14,19,17,72]),([w3,w4,w42,w6,w0],[87,23,3,1,4,6,16,22,7,8,69,15,72,77,0])]
noncomputable def s16_G5x5:=[([w4,w160,w1,w0,w14,w2],[4,6,1,5,12,2,20,14,19,18,7,67,68,71,70]),([w8,w4,w1,w340,w0,w2],[3,4,7,5,1,13,8,2,67,24,10]),([w5,w61,w15,w1,w0,w2],[3,7,5,6,1,2,70,8,20,10,18,67]),([w11,w56,w1,w0,w14,w2],[6,12,4,20,23,13,11,1,93,9,68,71,82,0]),([w90,w3,w1,w0,w2],[79,16,10,5,6,1,3,12,86,69,11,72,0]),([w12,w88,w3,w1,w0,w2],[4,23,3,6,1,5,12,69,10,7,11,41,67,68,0]),([w8,w17,w49,w1,w0,w2],[3,5,6,7,4,1,2,18,21,28,38,71,67,0]),([w5,w3,w1,w0,w54,w2],[3,11,2,1,15,13,10,8,5,7,68,76,0]),([w8,w78,w4,w1,w0,w2],[3,5,15,7,1,28,67,4,14,38,19,71,0]),([w247,w3,w4,w1,w0,w2],[1,3,5,8,81,7,49,71,21,43,75,67]),([w12,w3,w105,w4,w1,w0],[2,13,3,6,5,4,12,9,35,21,7,27,18,67,72,69]),([w180,w21,w3,w1,w0,w2],[6,2,5,16,3,15,13,1,8,12,74,68,0]),([w5,w3,w1,w0,w74,w2],[2,3,7,6,5,1,17,10,79]),([w252,w3,w1,w0,w74,w2],[2,3,7,6,5,1,4,17,76,75]),([w9,w3,w10,w1,w6,w2],[2,4,1,3,8,5,69,68,6,15,9,7,87,70]),([w13,w3,w93,w1,w0,w2],[2,6,9,4,8,68,1,3,84,0]),([w68,w5,w1,w0,w2],[78,1,5,3,2,11,16,10,18,4,73,69,0]),([w5,w23,w1,w0,w2],[82,10,7,1,18,4,2,78,68,69,0]),([w5,w34,w3,w1,w0,w2],[16,6,3,5,15,10,18,68,71,74,86])]
noncomputable def s16_G5x6:=[([w86,w3,w4,w1,w0,w2],[2,4,3,5,11,12,9,77,72,14,18,27,67,74,0]),([w8,w92,w1,w20,w0,w2],[5,3,13,8,4,7,26,1,2,12,10,28,21,70,71]),([w4,w1,w20,w0,w54,w2],[4,8,3,2,1,17,5,20,14,23,27,70,73,71,0]),([w30,w4,w1,w20,w0,w2],[5,16,4,8,22,13,3,71,2,70,73]),([w251,w3,w1,w0,w140,w2],[2,3,1,6,5,7,4,73]),([w5,w127,w3,w1,w0,w2],[3,11,15,2,5,16,13,8,1,18,7,20,10,70,73]),([w5,w15,w3,w1,w0,w2],[3,7,5,6,4,2,67,8,1,18,20,10,9,70,73]),([w170,w5,w3,w1,w0],[76,16,9,68,1,3,6,7,5]),([w8,w17,w92,w1,w0,w2],[3,5,4,6,7,1,13,24,12,21,28,38,71,67,0]),([w8,w21,w4,w1,w0,w2],[3,4,5,21,6,24,2,12,1,14,71,81,0]),([w17,w3,w10,w1,w6,w2],[4,3,11,8,2,13,15,12,9,1,68,7,0]),([w30,w17,w4,w1,w0,w2],[15,3,5,16,6,4,22,71,14,0]),([w3,w4,w1,w6,w0,w28],[2,4,3,11,1,24,14,19,7,30,25,12,68,72,0]),([w21,w3,w10,w1,w0,w2],[2,5,16,3,6,15,13,1,8,12,18,68,74,0]),([w11,w3,w41,w1,w0,w2],[6,8,12,68,3,19,2,67,69,0]),([w3,w4,w1,w74,w18,w2],[2,3,5,6,1,4,7,23,68,14,74,19,76]),([w5,w62,w3,w1,w0,w2],[2,3,7,6,5,4,17,1,10,46,9,68,74,67,0]),([w68,w5,w3,w1,w0,w2],[16,3,6,5,4,10,18,73,67,74,86,69]),([w5,w23,w3,w1,w0,w2],[16,4,10,18,7,82,78,69,67,68,0]),([w5,w186,w1,w0,w2],[76,7,1,5,3,11,2,68]),([w5,w34,w1,w0,w2],[1,3,5,6,2,21,4,10,34,68,69,70,0]),([w104,w3,w4,w1,w6,w0],[15,3,5,2,11,7,8,4,69,20,19,10,71,72])]
noncomputable def s16_G5x7:=[([w3,w4,w112,w1,w6,w2],[2,4,3,11,12,5,9,68,1,15,14,27,7,71,74,72]),([w8,w10,w1,w20,w0,w2],[7,3,5,1,26,13,4,2,12,6,8,28,21,76]),([w119,w3,w302,w1,w0,w2],[1,7,6,5,4,9,3,13,70,21,67]),([w175,w3,w4,w1,w0,w2],[2,4,3,5,16,6,12,24,14,18,77,67,75,74,72,0]),([w8,w5,w15,w1,w0,w2],[3,7,5,26,4,20,8,38,67,75,0]),([w21,w3,w4,w1,w0,w2],[2,3,4,5,11,12,9,72,14,18,27,77,67,75,74,71]),([w78,w4,w1,w0,w2],[15,26,7,25,28,14,20,13,67,46,11,75,74,69,72,0]),([w78,w15,w4,w1,w0,w2],[4,26,7,14,5,15,20,67,29,19]),([w283,w3,w4,w1,w0,w2],[2,4,8,11,7,22,13,26,9,17,71,77]),([w5,w3,w109,w1,w0,w2],[1,6,7,3,5,80,8,20,18,21,10,71]),([w8,w17,w10,w1,w0,w2],[3,5,6,7,13,1,4,76,12,8,21,0]),([w8,w90,w3,w1,w0,w2],[6,7,3,5,13,1,10,4,12,8,38,21,75,67,0]),([w17,w3,w4,w1,w97,w2],[3,12,5,11,8,2,9,14,18,25,1,74,7,68,71]),([w17,w34,w4,w1,w0,w2],[4,6,5,14,2,12,15,28,1,21,24,18,27,11,71,68]),([w21,w34,w4,w1,w0,w2],[4,6,5,21,14,2,12,24,18,71,67,68,0]),([w11,w3,w10,w1,w6,w0],[6,5,2,15,16,8,3,68,79,30,4,10,87,69,0]),([w275,w3,w4,w1,w0,w2],[2,3,4,5,6,12,9,7,71,14,18,19,67,74,69,72]),([w265,w3,w4,w1,w0,w2],[2,3,4,5,16,6,12,71,24,14,18,67,74]),([w153,w3,w4,w1,w0,w2],[2,3,4,5,6,12,9,7,71,14,18,19,67,77,75,74])]
noncomputable def s16_G5x8:=[([w33,w11,w4,w0,w14,w2],[4,6,31,20,2,21,13,67,1,37,23,69,71,0]),([w33,w3,w56,w0,w2],[96,8,6,2,4,3,19,78,71,20,70,72,0]),([w3,w56,w1,w0,w28,w2],[2,3,4,19,11,12,71,24,14,7,80,68,72,0]),([w77,w21,w3,w1,w0,w2],[4,2,6,5,14,12,71,24,27,1,11,68,72,74,0]),([w267,w3,w4,w1,w0,w2],[2,3,10,4,12,16,5,6,23,14,74,75]),([w48,w3,w51,w1,w0,w2],[8,15,6,7,22,14,9,72,71,19,11,35,68]),([w3,w51,w42,w0,w2],[84,2,3,8,4,6,7,15,1,39,16,78,72,73,68]),([w77,w3,w44,w0,w2],[98,8,16,23,14,4,6,10,17,63,5,72,71,92,0]),([w13,w151,w3,w1,w0,w2],[2,15,14,11,1,68,9,18,5,10,7,36,67,73]),([w254,w3,w1,w0,w83,w2],[3,11,2,1,7,15,34,73,30,25,78,70])]
noncomputable def s16_G5x9:=[([w11,w4,w1,w20,w6,w0],[4,9,8,16,13,20,67,69,5,30,6]),([w33,w11,w3,w10,w0,w2],[3,4,8,31,6,16,2,37,7,33,10,69,70,68,73,67,0]),([w13,w3,w10,w1,w29,w2],[2,9,6,15,8,11,68,34,5,4,69,10,3,73,70]),([w3,w4,w1,w0,w367,w2],[2,4,3,5,6,1,7,24,14,17,18,19,75,74,72])]
noncomputable def s16_G5x10:=[([w37,w3,w4,w20,w6,w0],[4,9,8,13,22,16,3,6,44,15,67,69,0]),([w5,w15,w1,w0,w14,w2],[3,7,5,26,4,2,9,29,18,10,67,0]),([w5,w3,w50,w1,w6,w0],[2,3,7,6,1,5,68,15,9,10,70,0]),([w85,w3,w4,w1,w6,w0],[2,4,11,13,3,1,9,68,25,45,69]),([w3,w108,w43,w0,w2],[2,4,6,8,5,16,22,14,9,23,1,72,67,69,70])]
noncomputable def s16_G5x11:=[([w3,w10,w1,w114,w0,w2],[2,3,7,4,5,13,79,8,9,1,70,73]),([w8,w22,w4,w16,w0,w2],[7,4,5,14,1,13,67,26,6,8,10,11,70,73]),([w21,w4,w1,w0,w14,w2],[4,6,5,21,14,2,9,1,71,12,18,80]),([w266,w11,w4,w1,w0,w2],[4,12,20,6,23,21,67,37,13,9,68]),([w5,w3,w194,w0,w2],[2,6,5,1,7,3,4,10,18,73,16,67,69,68]),([w5,w3,w1,w203,w0,w2],[2,3,1,5,7,6,4,68,70,73]),([w5,w3,w1,w53,w0,w2],[2,3,1,6,5,16,15,68]),([w5,w3,w4,w1,w74,w2],[2,3,7,25,1,6,23,14,4,8,75,74]),([w5,w3,w1,w6,w0,w2],[2,3,1,15,6,68,7,10,70,73]),([w13,w3,w10,w1,w6,w0],[2,6,15,1,9,11,3,68,5,4,10,69,87,0]),([w5,w3,w293,w0,w2],[1,42,6,2,3,5,13,15,10,18,73,70,68]),([w5,w3,w1,w6,w0,w118],[2,6,1,3,68,10,16,72,70,78]),([w5,w3,w71,w1,w6,w0],[2,15,5,6,1,3,68,9,73,45,10,70,0]),([w5,w3,w1,w202,w0,w2],[3,11,9,5,1,7,15,68,2]),([w5,w3,w1,w6,w0,w25],[2,3,11,1,15,68,10,0]),([w13,w5,w3,w42,w0,w2],[2,3,1,6,7,9,100,39,15,10,36,70,68,0])]
noncomputable def s16_G5x12:=[([w12,w11,w4,w1,w0,w14],[13,3,6,1,4,5,23,7,20,27,9,12,18,17,68,0]),([w3,w10,w1,w0,w36],[79,7,2,3,8,13,4,1,11,12,89,10,68,76]),([w33,w3,w4,w0,w28,w2],[3,4,11,2,1,7,31,14,24,39,19,72,73,78,69]),([w5,w3,w1,w74,w2],[76,7,2,5,1,3,11,4,17,10,8,68,79,0]),([w5,w182,w3,w1,w0,w2],[2,3,1,6,5,7,76,17,75]),([w5,w276,w3,w1,w0,w2],[2,3,11,1,13,15,18,10,8,7,68,76]),([w250,w3,w1,w0,w99,w2],[9,6,7,1,15,22,68,2,27,78,69,70])]
noncomputable def s16_G5x13:=[([w4,w112,w1,w0,w14,w2],[6,4,5,21,14,2,9,1,12,80,71]),([w244,w3,w4,w1,w0,w2],[4,23,3,8,16,5,6,37,20,14,10,74,75,77]),([w8,w4,w1,w114,w0,w2],[3,4,7,5,13,2,67,8,9,1,10]),([w88,w3,w1,w6,w0,w2],[15,23,3,1,11,13,10,12,7,30,5,68]),([w12,w3,w4,w1,w0,w36],[2,13,3,4,6,1,12,5,24,18,72,67,71,69,0]),([w8,w11,w4,w1,w6,w0],[4,3,1,5,6,13,24,20,27,21,8,10,17,68,67,0]),([w12,w3,w4,w1,w0,w28],[4,6,14,2,1,7,19,72,24,12,18,25,71,68]),([w5,w39,w61,w1,w0,w2],[3,7,5,6,1,10,4,8,9,16,20,70,67,68,0])]
noncomputable def s16_G5x14:=[([w3,w4,w1,w6,w163,w2],[4,23,3,1,11,10,14,25,5,12,17,7,74,68]),([w3,w4,w1,w0,w358,w2],[4,23,3,1,8,25,7,6,14,10,74,75,77]),([w13,w3,w134,w1,w0,w2],[24,4,6,9,8,7,14,17,5,20,10,11,35,68,67,74,73,0]),([w3,w299,w1,w81,w0,w2],[2,6,7,16,12,70,13,1,28,5,73,67]),([w3,w10,w1,w81,w0,w2],[2,6,7,13,16,70,12,1,28,5,73,67]),([w15,w3,w4,w159,w1,w2],[5,3,8,2,7,9,67,14,25,1,73,70]),([w12,w5,w15,w3,w1,w2],[4,3,10,5,15,6,17,26,2,76,7,1,36,9,11,68]),([w3,w4,w1,w97,w14,w2],[3,5,1,12,8,80,11,2,21,10,7,71,68,70]),([w34,w4,w1,w0,w14,w2],[6,4,5,21,14,1,12,18,71,68,80,72,69,0]),([w3,w4,w1,w0,w204,w2],[4,6,8,1,5,14,12,15,10,27,11,77,72,74,75,0]),([w12,w8,w17,w4,w1,w2],[4,3,6,5,13,1,2,9,22,28,7,46,15,35,11,71]),([w8,w21,w4,w1,w2],[3,4,5,21,11,23,8,13,9,2,10,1,14,20,71,67,0]),([w8,w39,w10,w1,w0,w2],[3,11,13,4,8,17,2,9,12,21,76,68]),([w8,w3,w4,w159,w1,w2],[7,3,1,5,8,88,2,73,12,21,81,67]),([w8,w101,w3,w4,w1,w2],[3,4,7,6,5,1,8,12,2,10,15,21,14,19,73,78,67]),([w33,w3,w4,w6,w0],[87,23,3,1,4,11,22,8,69,15,72,67,71,78,0]),([w5,w62,w3,w1,w2],[76,17,7,2,5,3,6,10,9,68,11,72,0]),([w5,w3,w1,w0,w99,w2],[9,6,7,1,68,15,22,2,5,78,69,70]),([w13,w5,w3,w1,w6,w0],[2,6,1,3,68,9,11,5,15,69,0]),([w23,w4,w1,w0,w117,w2],[7,6,4,1,12,13,34,71,26,2,11,68,78,67,0])]
noncomputable def s16_G5x15:=[([w11,w4,w1,w0,w73,w2],[6,13,1,9,21,12,23,67,18,4,68,0]),([w68,w4,w1,w81,w0,w2],[6,4,5,16,14,2,12,88,67,73]),([w3,w4,w1,w81,w6,w2],[2,4,3,10,11,9,12,5,1,14,68,27,7,71,70]),([w22,w4,w1,w0,w28,w2],[4,7,2,6,1,12,13,34,24,3,11,30,73,70,71,67,69]),([w3,w10,w1,w6,w14,w2],[6,4,1,5,13,11,8,15,3,29,12,2,10,17,7,68,0]),([w5,w3,w4,w1,w0,w36],[2,3,7,1,6,23,14,10,70,4,8,89,68]),([w3,w49,w1,w6,w0,w2],[4,24,3,11,1,13,8,5,17,7,47,68]),([w3,w49,w1,w0,w2,w205],[3,1,4,17,6,5,8,9,68,71,24,11]),([w8,w39,w92,w1,w0,w2],[3,11,13,8,4,17,2,37,24,12,10,71,68]),([w3,w4,w1,w336,w0,w2],[2,3,4,5,6,12,9,7,71,14,18,19,67,75,74,72])]
noncomputable def s16_G5x16:=[([w8,w4,w160,w1,w0,w2],[4,6,9,2,8,17,1,14,5,20,10,19,7,67,71]),([w127,w4,w1,w0,w14,w2],[6,4,5,21,14,2,9,1,12,7,29,20,71,80,67,0]),([w24,w3,w10,w0,w2],[79,7,9,3,13,5,6,4,1,12,97,21,70,68,0]),([w128,w4,w1,w0,w14,w2],[15,7,6,1,14,5,2,18,71,23,40,19,37,70]),([w5,w3,w1,w0,w36],[76,7,2,5,1,3,11,4,13,10,18,8,89]),([w5,w62,w3,w4,w1,w2],[2,5,3,17,7,6,9,14,25,68,74,4,1,67]),([w3,w4,w1,w6,w0,w83],[2,4,3,11,1,69,24,30,45,25,78,73,68]),([w3,w4,w1,w0,w117,w2],[15,26,1,7,12,13,34,11,71,67,30,69,75,74])]
noncomputable def s16_G5x17:=[([w8,w4,w1,w81,w0,w2],[6,4,5,14,7,1,2,67,9,28,38,19,21,81]),([w22,w11,w10,w1,w0,w2],[2,6,12,4,8,11,68,3,5,69,10,40,73,70,0]),([w15,w10,w1,w0,w14,w2],[6,5,7,13,26,4,3,2,9,12,1,20,8,67,0]),([w101,w15,w3,w4,w1,w2],[8,4,7,26,5,15,6,2,14,67,10,1,9,19]),([w12,w24,w3,w4,w0,w2],[6,9,13,15,3,5,12,22,7,1,18,41,77,67,0]),([w8,w39,w49,w1,w0,w2],[3,11,5,13,8,17,4,9,71,20,10,68]),([w8,w271,w4,w1,w0,w2],[5,4,6,7,3,13,8,67,9,37,10]),([w12,w8,w5,w3,w1,w2],[6,3,5,4,1,17,22,10,7,12,2,36,15,11,76,68,0]),([w3,w4,w1,w0,w360,w2],[2,3,8,5,11,81,1,75,17,72]),([w5,w11,w3,w1,w6,w0],[6,5,2,15,3,16,10,4,68,76,20,69,0]),([w13,w3,w10,w42,w0,w2],[2,3,7,9,15,6,1,84,17,4,8,35,70,87,68]),([w5,w1,w199,w0,w2],[76,7,1,5,3,2,13,10,73,4,18,70])]
noncomputable def s16_G5x18:=[([w284,w3,w4,w1,w0,w2],[2,3,10,4,5,6,17,23,7,20,37,14,19,74,75]),([w8,w5,w39,w1,w0,w2],[3,11,7,5,1,79,9,20,13,10,21,0]),([w5,w33,w11,w3,w0,w2],[4,10,3,39,6,16,2,8,37,7,33,69,78,67,70,68,0]),([w12,w5,w11,w3,w1,w0],[6,3,2,5,15,18,68,7,21,10,4,36,76,84,0]),([w3,w304,w1,w0,w74,w2],[2,3,5,4,6,1,7,13,17,76,8]),([w8,w4,w52,w1,w0],[4,1,6,5,2,9,8,3,81,67,94,0]),([w226,w3,w4,w1,w0,w2],[4,6,9,8,7,12,37,13,22,72,70,33,11,71,75]),([w12,w79,w3,w4,w1,w0],[4,6,9,14,5,41,7,2,17,16,19,27,36,71,72,69]),([w12,w13,w5,w3,w1,w0],[6,2,3,1,7,9,68,21,10,5,15,84,0]),([w145,w3,w315,w1,w0,w2],[1,7,9,5,3,6,68,33])]
noncomputable def s16_G5x19:=[([w119,w3,w10,w1,w0,w2],[1,7,6,5,9,3,4,13,70,21,67]),([w13,w3,w4,w1,w73,w2],[4,6,9,10,1,7,12,13,70,5,21,22,11,68]),([w3,w4,w1,w0,w36,w18],[2,3,7,6,1,4,10,23,14,40,68,8,70,76]),([w5,w3,w313,w1,w0,w2],[1,3,5,9,7,6,68,33]),([w249,w3,w1,w0,w98,w2],[6,9,7,1,15,22,68,3,21,27,69,78,70])]
noncomputable def s16_G5x20:=[([w86,w3,w4,w52,w1,w0],[2,3,4,6,5,12,9,7,27,14,18,68,72,67,74,0]),([w220,w3,w4,w1,w0,w2],[4,1,3,16,5,9,8,11,14,10,70,69,75]),([w11,w4,w1,w6,w0,w14],[4,6,1,5,14,21,23,27,9,13,20,12,8,68,67,0]),([w12,w8,w11,w4,w1,w0],[13,3,6,1,5,4,7,8,24,12,27,17,68,0]),([w150,w3,w1,w0,w28,w2],[3,11,7,2,1,15,18,12,19,10,30,25,75,0]),([w145,w5,w3,w1,w0,w2],[1,7,9,5,3,6,68,33]),([w182,w3,w4,w1,w0,w2],[2,3,17,5,10,6,1,7,23,14,25,74,75]),([w39,w61,w4,w1,w0,w2],[4,8,6,5,14,7,1,9,17,24,10,27,70,68,71,67])]
noncomputable def s16_G5x21:=[([w3,w4,w1,w6,w352,w0],[15,3,1,9,6,68,11,4,19,10,69]),([w150,w11,w3,w1,w0,w2],[10,3,12,11,2,16,68,9,7,33,78,67,72,70,0]),([w12,w5,w3,w50,w1,w0],[2,3,6,1,5,7,68,16,10,15,9,84,0]),([w85,w3,w4,w1,w0],[2,4,6,35,9,30,3,13,68,1,67,15,36,71,69,0]),([w12,w13,w3,w4,w43,w0],[4,9,1,6,14,7,69,21,27,5,35,36,72,0])]
noncomputable def s16_G5x22:=[([w3,w290,w4,w1,w0,w2],[2,3,12,9,4,8,14,11,13,67,18,69,74]),([w4,w1,w20,w0,w28,w2],[4,7,3,2,1,26,12,14,23,18,19,44,30,71,73,70,67,69]),([w5,w15,w3,w1,w2,w25],[3,11,4,7,16,15,26,2,9,8,1,22,5]),([w24,w11,w4,w0,w2],[82,12,20,23,4,1,13,21,9,67,68,71,0]),([w8,w17,w4,w1,w2,w25],[4,3,2,9,6,7,15,46,1,21,8,14,19,28,38,62,5]),([w5,w3,w1,w0,w98,w2],[6,9,7,1,3,68,15,21,22,5,73,70])]
noncomputable def s16_G5x23:=[([w24,w3,w4,w0,w2,w25],[3,4,9,6,7,1,12,14,21,18,19,30,22,5,69,67,97,70,0]),([w8,w5,w3,w1,w2,w25],[6,3,7,1,10,4,12,2,76,15,19,8,21,11,5,68,0]),([w5,w33,w3,w0,w2],[84,2,6,1,3,16,4,10,39,7,73,67,70,0]),([w77,w11,w1,w20,w0,w2],[8,4,12,3,56,16,20,69,63,37,5,70,71,73]),([w5,w3,w1,w0,w36,w2],[2,3,11,1,4,13,18,10,8,5]),([w33,w21,w3,w4,w0,w2],[3,4,11,2,16,31,13,71,24,33,39,67,69,73,78,72]),([w5,w3,w1,w0,w28,w2],[3,11,7,2,1,15,12,19,10,18,76,68,0])]
noncomputable def s16_G5x24:=[([w3,w10,w1,w0,w73,w2],[6,1,5,9,7,13,70,21,4,12,67,73]),([w15,w3,w4,w1,w83,w2],[15,26,7,2,9,14,4,8,1,12,10,19,11,5,72,69]),([w3,w10,w1,w0,w36,w2],[2,3,11,4,1,13,12,8,10,5,67]),([w104,w4,w1,w0,w14,w2],[15,6,7,1,12,20,23,71,9,14,19,11,68,67,0]),([w8,w3,w4,w1,w83,w2],[3,4,7,8,11,1,2,67,15,21,14,10,19,5,73,78,72,69]),([w8,w89,w3,w1,w0,w2],[7,3,6,25,4,1,10,2,12,8,38,21,74,68,67]),([w12,w11,w3,w56,w1,w0],[6,4,12,3,17,2,96,19,27,71,93,68,72]),([w3,w10,w1,w0,w28,w2],[2,3,7,11,1,15,13,18,8,30,12,79,68,0])]
noncomputable def s16_G5x25:=[([w3,w4,w1,w6,w73,w2],[4,6,9,1,5,13,10,11,22,17,7,68,0]),([w3,w4,w1,w0,w355,w2],[4,6,9,5,1,8,13,7,22,21,70,72,77]),([w3,w295,w4,w1,w0,w2],[2,8,26,15,5,14,9,7,74,20,10,19,71,67,72,77]),([w11,w10,w1,w0,w14,w2],[6,21,1,12,13,4,2,79,29,9,20,8,68,0]),([w3,w4,w1,w0,w36,w25],[2,4,3,11,1,12,24,14,18,19,72,5,68,89,0]),([w3,w4,w1,w0,w28,w2],[2,3,4,7,11,1,12,24,14,18,19,72,75,74,77])]
noncomputable def s16_G5x26:=[([w3,w4,w44,w0,w28,w2],[2,3,4,16,11,31,13,71,24,33,39,67,92,70,72,69]),([w3,w4,w1,w0,w356,w2],[15,3,1,7,9,12,22,14,19,11,71,69,70,75,72]),([w48,w4,w1,w0,w14,w2],[15,3,7,1,22,37,11,9,71,2,14,29,19,41,72]),([w48,w3,w108,w1,w0,w2],[15,3,8,7,22,11,9,72,71,14,19,17,68])]
noncomputable def s16_G5x27:=[([w3,w303,w1,w0,w73,w2],[6,1,5,9,13,7,70,21,4,12,67,73]),([w3,w306,w1,w0,w28,w2],[2,3,7,11,15,1,13,12,18,8,30,74,89,68]),([w5,w3,w93,w1,w0,w2],[2,3,16,1,6,7,68,9,45,70,73]),([w122,w3,w4,w52,w0],[99,9,8,31,6,70,3,7,67,72,0]),([w8,w4,w1,w161,w0,w2],[6,4,2,9,8,13,17,67,10,1,7]),([w5,w11,w106,w1,w0,w2],[3,16,10,18,15,1,6,2,82,12,9,5,71,68,0]),([w13,w3,w10,w43,w0,w2],[2,3,9,15,8,7,40,5,4,1,10,35,69,68,73,0]),([w3,w1,w197,w0,w2],[84,2,1,16,70,10,18,73,7,71,67,0]),([w3,w4,w1,w6,w0,w99],[4,9,1,11,69,22,68,27,6,3,78])]
noncomputable def s16_G5x28:=[([w37,w8,w4,w20,w0,w2],[4,7,8,13,3,26,1,6,67,2,10,21,17,70,73,69,0]),([w8,w22,w10,w1,w0,w2],[7,5,1,6,13,9,8,4,12,3,28,73,76,88,0]),([w13,w3,w10,w1,w14,w2],[3,1,7,12,8,15,13,11,29,18,40,5,2,21,10,68,0]),([w89,w3,w1,w0,w14,w2],[3,4,7,11,18,1,25,12,20,2,21,10,68,70,67,69,0]),([w8,w11,w10,w1,w0,w2],[3,1,11,13,2,8,4,17,68,12,5,10,0]),([w5,w3,w105,w1,w0,w2],[2,3,11,4,10,18,9,13,8,5,70,67,68,73]),([w5,w178,w3,w1,w0,w2],[9,3,16,1,7,6,10,68,73,70]),([w3,w4,w1,w6,w354,w0],[4,9,1,11,10,13,22,68,72,27]),([w13,w3,w4,w1,w163,w2],[9,4,6,10,23,12,7,1,14,70,5,19,11,68]),([w13,w3,w4,w1,w81,w2],[4,2,3,9,10,7,12,11,17,5,1,14,19,70,68]),([w3,w10,w1,w161,w0,w2],[2,6,12,13,9,8,70,7,17,72,67,68]),([w13,w3,w49,w1,w0,w2],[9,4,3,1,11,7,8,68,24,17,5,35,78,70])]
noncomputable def s16_G5x29:=[([w8,w4,w52,w1,w0,w2],[4,6,2,9,8,1,11,17,81,67,94,0]),([w3,w10,w1,w137,w0,w2],[2,6,4,12,8,9,16,70,73,69,67,0]),([w273,w3,w4,w1,w0,w2],[2,4,3,22,17,9,7,11,14,19,72,77,75,74]),([w37,w3,w4,w1,w0,w54],[4,22,2,8,13,11,1,5,72,32,24,71,77,67,0]),([w123,w11,w3,w1,w0,w2],[3,11,10,12,2,16,8,9,5,33,77,67,78,70,0]),([w5,w277,w3,w1,w0,w2],[3,11,7,18,10,15,2,1,8,19,9,5,70,73,0]),([w13,w5,w3,w1,w0,w2],[2,3,1,6,68,9,15,5,10,73,70]),([w3,w93,w1,w0,w2],[84,2,6,8,9,16,3,1,7,18,67,71,68,0]),([w5,w48,w3,w1,w0,w2],[3,11,7,16,10,15,22,71,8,2,36]),([w13,w5,w3,w43,w0,w2],[2,3,1,7,9,15,10,95,5,36,69,73,68])]
noncomputable def s16_G5x30:=[([w3,w4,w326,w1,w0,w2],[23,15,3,8,7,11,9,10,24,20,14,19,17,72,74]),([w79,w3,w10,w1,w0,w2],[2,6,13,8,15,9,17,11,5,29,10,3]),([w3,w4,w1,w341,w0,w2],[2,4,3,8,9,7,6,20,14,10,19,42,67,17,77,72,74,75]),([w77,w3,w1,w0,w28,w2],[2,6,4,7,14,1,12,24,19,11,72,68,0]),([w5,w11,w3,w44,w0,w2],[3,10,39,6,16,2,72,8,9,5,33,70,71,67,69,73,68,0]),([w3,w130,w51,w1,w0,w2],[4,6,18,8,14,27,9,7,72,67,68]),([w3,w130,w4,w42,w0,w2],[4,6,31,10,14,7,15,72,9,19,67,69])]
noncomputable def s16_G5x31:=[([w3,w4,w52,w1,w0,w166],[2,4,6,9,14,12,7,19,18,42,5,72,94,74,0]),([w8,w4,w1,w137,w0,w2],[6,4,2,8,1,21,14,67,10,13,17,69,70,81,0]),([w22,w11,w4,w1,w6,w0],[4,9,2,6,8,16,13,20,24,3,21,5,69,30,67,0]),([w185,w4,w1,w0,w14,w2],[6,4,25,1,12,16,2,13,80,23,3,71,67,68,70]),([w3,w4,w1,w0,w363,w2],[2,13,3,8,18,11,1,25,24,14,19,75,72]),([w3,w4,w1,w0,w361,w2],[15,14,1,5,7,6,12,71,67,18,19,74,69]),([w3,w10,w1,w65,w0,w2],[2,3,4,8,9,7,70,1,84,68,35,67,73]),([w3,w4,w1,w0,w364,w2],[2,3,4,7,11,1,25,24,14,12,18,71,75,74,72,77]),([w151,w3,w1,w6,w0,w2],[2,15,14,11,1,5,10,69,18,7,30,68]),([w253,w3,w1,w6,w0,w2],[2,15,11,14,1,8,5,69,18,16,30,68])]
noncomputable def s16_G5x32:=[([w23,w4,w20,w0,w2],[82,10,13,26,7,6,3,69,71,73,67,0]),([w13,w88,w3,w1,w0,w2],[23,6,15,9,10,7,1,68,12,5,3,11,41,67,78,69]),([w120,w17,w3,w4,w1,w2],[4,7,3,18,11,23,8,2,14,10,12,5,1,9,19,68,74]),([w5,w11,w3,w1,w0,w2],[3,10,18,6,2,68,72,5,70,71,67,73,0]),([w5,w11,w3,w1,w0,w118],[6,3,2,7,10,18,13,68,5,70,72,0]),([w3,w63,w4,w1,w0,w2],[2,3,12,10,7,16,11,23,1,14,74,75]),([w11,w3,w289,w4,w1,w0],[12,4,3,17,6,68,19,44,7,24,16,18,69]),([w7,w5,w3,w50,w1,w0],[3,6,22,1,9,7,68,15,2,5,42,16]),([w5,w286,w3,w1,w0,w2],[16,3,2,4,10,18,6,68,52,5,70,73,0]),([w5,w184,w3,w1,w0,w2],[5,6,7,9,4,10,18,73,67,16,43,70]),([w5,w104,w3,w1,w0,w2],[16,3,15,10,18,6,68,2,71,5,73,70])]
noncomputable def s16_G5x33:=[([w15,w3,w157,w1,w0,w2],[5,6,7,14,2,9,8,10,1,73,70,12,20]),([w8,w3,w157,w1,w0,w2],[7,6,14,5,1,8,10,2,71,12,28,21,74,73,67]),([w120,w3,w4,w1,w14,w2],[4,18,7,6,1,8,14,12,5,15,2,21,19,70,11,71,68]),([w89,w17,w3,w1,w0,w2],[3,11,4,7,16,18,2,67,12,1,10,38,25]),([w17,w3,w51,w1,w0,w2],[3,4,27,6,7,2,18,9,1,8,28,14,12,68,74,72]),([w77,w11,w1,w0,w14,w2],[6,12,20,4,23,21,13,98,1,37,68,80,71,0]),([w21,w3,w56,w1,w0,w2],[2,3,4,27,11,12,9,71,14,5,80,68,72,0]),([w5,w11,w3,w50,w1,w0],[3,7,2,6,16,10,18,15,4,68,70,33,42]),([w13,w85,w3,w4,w1,w0],[9,1,4,6,3,68,19,36,69,0])]
noncomputable def s16_G5x34:=[([w119,w11,w4,w1,w0,w2],[4,6,1,9,21,14,8,24,67,10,13,17,68,72]),([w56,w1,w0,w14,w2],[93,12,6,1,2,19,20,80,27,14,29,11,68,71,70,0]),([w11,w10,w1,w20,w0,w2],[12,13,8,4,26,56,16,9,37,5,10,6,3,73,0]),([w272,w3,w4,w1,w0,w2],[2,3,8,9,15,7,11,10,20,14,19,17,71,74,69]),([w15,w3,w1,w162,w0,w2],[3,27,4,7,2,6,8,9,1,12,20,14,10,70,73]),([w89,w15,w3,w1,w0,w2],[3,4,7,25,6,2,10,8,1,12,20,9,70,68,67,69]),([w15,w3,w51,w1,w0,w2],[6,4,27,7,14,2,26,8,9,1,18,20,10,74,68]),([w3,w4,w1,w0,w36,w28],[2,4,3,11,1,12,7,24,14,18,19,72,89,77,0]),([w8,w3,w1,w162,w0,w2],[6,7,14,27,4,1,8,2,12,28,21,10,70,73,67]),([w8,w3,w51,w1,w0,w2],[6,7,14,4,27,1,8,2,18,28,21,10,79,74])]
noncomputable def s16_G5x35:=[([w15,w3,w4,w1,w164,w2],[5,4,6,2,14,7,8,9,1,12,19,17,73,70,67]),([w3,w51,w1,w0,w14,w2],[6,7,4,14,27,1,18,20,2,21,12,8,78,67,70,72,68,0]),([w8,w3,w4,w1,w164,w2],[7,4,6,14,8,5,1,67,2,15,21,19,17,73,74]),([w100,w4,w1,w20,w0,w2],[4,3,8,7,20,2,37,12,5,14,23,19,44,1,17,70,73,71]),([w8,w134,w1,w0,w2],[6,1,7,5,14,49,24,8,4,10,67,17,11,71,81,0]),([w3,w134,w1,w6,w0,w2],[24,4,6,13,8,11,9,20,10,14,5,17,7,30,68,67,71]),([w8,w56,w1,w0,w2],[6,1,19,14,27,2,8,43,81,11,17,71,20,67,70,80,68,0])]
noncomputable def s16_G5x36:=[([w3,w291,w4,w1,w0,w2],[2,4,3,8,9,7,12,11,14,10,19,70,69,72,75]),([w5,w11,w1,w0,w14,w2],[3,11,1,4,20,18,2,13,12,76,9,10,80,82,68,0]),([w88,w3,w1,w0,w2,w25],[15,23,3,1,11,12,7,30,10,5,68,69,74,0]),([w100,w5,w3,w1,w0,w2],[3,11,7,2,1,9,18,5,15,8,19,10,36,73,70,0]),([w5,w3,w63,w1,w0,w2],[2,3,11,1,16,7,18,10,12,72]),([w176,w3,w4,w0,w98,w2],[4,9,7,1,3,22,69,14,21,5,95,70]),([w3,w10,w1,w6,w29,w2],[2,15,9,6,5,11,1,69,4,10,3,17,7,8,68]),([w5,w3,w296,w1,w0,w2],[2,3,11,1,4,18,10,8,54,16,5,74,0]),([w241,w5,w3,w1,w0,w2],[3,11,7,16,10,22,15,71,2,8,18]),([w147,w5,w3,w1,w0,w2],[3,11,16,7,10,18,15,71,73]),([w37,w5,w3,w1,w6,w0],[2,4,22,10,1,68,9,5,6,32,69,73,70,0]),([w23,w3,w4,w1,w6,w0],[4,6,8,5,22,15,69,67,27,71,30,68,78,0])]
noncomputable def s16_G5x37:=[([w3,w4,w1,w339,w0,w2],[4,37,3,8,16,7,9,69,20,14,10,26,44,70,17,72,75]),([w3,w105,w10,w1,w0,w2],[9,6,4,12,2,8,13,11,5,10,3,73,67,70,0]),([w11,w3,w131,w1,w0,w2],[6,10,3,2,68,72,5,20,74,73,71,67,0]),([w149,w5,w3,w0,w2],[84,2,3,1,6,16,15,10,4,39,7,73,68,0]),([w23,w4,w1,w6,w0],[4,6,1,8,2,13,20,69,68,11,24,3,71,67,0])]
noncomputable def s16_G5x38:=[([w79,w4,w1,w0,w14,w2],[4,6,1,7,9,20,2,13,11,29,3,41,71,67]),([w17,w3,w4,w42,w0,w2],[6,4,7,14,2,31,9,22,1,8,28,19,73,78,72,69,67]),([w3,w158,w1,w0,w2],[79,7,9,5,12,73,8,21,72,77,70,0]),([w5,w79,w3,w1,w0,w2],[3,11,2,15,10,9,7,8,19,5,20,36,68,76,71]),([w3,w4,w42,w0,w14,w2],[4,7,6,14,1,31,22,15,20,2,21,19,8,73,67,78,72,69,0]),([w8,w105,w4,w1,w0,w2],[4,6,9,2,8,1,21,14,67,10,13,35,81,71]),([w3,w41,w1,w0,w2],[2,6,8,34,16,68,3,70,19,69,72,32,91,0]),([w258,w3,w1,w0,w2],[78,5,1,2,16,70,10,18,75,71,67,77,72]),([w3,w106,w1,w0,w2,w118],[6,10,12,3,7,1,70,69,52,54,67,0]),([w5,w3,w1,w0,w83,w2],[3,11,2,1,7,78,45,34,73,70,68]),([w5,w3,w42,w0,w2],[84,2,3,1,6,16,15,10,4,39,7,73,68,0]),([w12,w13,w3,w51,w1,w0],[6,9,1,4,3,68,7,21,27,84,72,0])]
noncomputable def s16_G5x39:=[([w37,w3,w4,w114,w0,w2],[2,4,3,7,26,8,70,1,9,17,67,68,72,0]),([w3,w4,w1,w0,w36,w55],[2,3,8,1,14,10,23,6,12,72,5,70,75,69]),([w3,w4,w1,w0,w36,w368],[2,3,8,1,14,10,23,6,12,72,13,70,78,75]),([w8,w5,w11,w1,w0,w2],[3,11,1,21,2,4,10,20,8,13,5,68,88,0]),([w11,w3,w10,w44,w0,w2],[8,31,13,3,16,2,9,5,33,10,92,67,68,73,0]),([w3,w10,w1,w0,w75,w2],[2,3,11,4,1,8,40,69,70,67]),([w48,w3,w4,w43,w0,w2],[4,3,22,7,8,11,15,72,9,14,19,35,69]),([w3,w108,w1,w43,w0,w2],[2,4,8,5,22,9,7,69,67,72])]
noncomputable def s16_G5x40:=[([w3,w4,w1,w0,w166,w2],[2,4,3,7,11,1,12,24,14,18,19,72,77,74]),([w3,w4,w1,w0,w372,w2],[2,4,3,7,11,1,12,24,14,18,19,72,75,74,77]),([w3,w4,w1,w0,w371,w2],[2,4,3,7,11,1,17,24,14,34,19,72,75,74,77]),([w100,w3,w10,w1,w0,w2],[3,2,7,11,15,1,13,9,12,5,10,8,17,73,70,0]),([w13,w17,w3,w10,w1,w2],[6,2,4,9,8,13,15,11,17,18,40,31,5,1,3,68]),([w11,w3,w45,w1,w0,w2],[6,8,2,16,3,68,9,72,5,33,10,11,17,70,71,67,69,0]),([w48,w3,w10,w1,w0,w2],[7,6,15,8,13,3,16,2,12,29,9,10,11,17,68]),([w3,w4,w1,w0,w75,w83],[2,4,3,11,1,69,24,40,34,87,78,70]),([w9,w3,w4,w0,w99,w2],[2,13,1,4,69,22,3,6,24,73,70])]
noncomputable def s16_G5x41:=[([w15,w3,w4,w42,w0,w2],[15,26,7,14,4,8,2,1,31,20,9,10,19,17,71,72,69,67]),([w8,w3,w4,w42,w0,w2],[4,7,6,14,8,1,2,31,15,28,21,10,19,17,73,78,67,72,69]),([w13,w9,w3,w10,w1,w2],[2,4,9,3,8,32,7,17,34,5,1,6,15,69,73,70]),([w13,w3,w4,w112,w1,w2],[9,4,6,2,16,14,7,12,17,5,1,15,11,70,68]),([w22,w4,w1,w0,w54,w2],[4,8,2,6,1,13,11,17,20,24,3,71]),([w8,w79,w4,w1,w0,w2],[3,4,11,2,9,13,8,17,20,10,71]),([w13,w24,w3,w4,w0,w2],[1,4,14,9,7,6,22,69,12,5,21,19,41,70,97,0]),([w3,w49,w1,w0,w2,w25],[4,24,3,11,1,17,7,47,8,5,68,74,0]),([w3,w63,w1,w0,w2],[2,6,10,16,1,3,12,7,82,11,69,72,75,74,0]),([w5,w61,w11,w1,w0,w2],[3,11,1,10,18,4,2,13,8,68,5,70,67]),([w9,w23,w4,w0,w2],[82,7,1,13,20,34,6,2,73,69,67,0])]
noncomputable def s16_D5:=(BN (BN (BN (BN (BN (BN (BL s16_G5x0) (BL s16_G5x1)) (BN (BL s16_G5x2) (BL s16_G5x3))) (BN (BN (BL s16_G5x4) (BL s16_G5x5)) (BN (BL s16_G5x6) (BL s16_G5x7)))) (BN (BL s16_G5x8) (BL s16_G5x9))) (BN (BN (BN (BN (BL s16_G5x10) (BL s16_G5x11)) (BN (BL s16_G5x12) (BL s16_G5x13))) (BN (BN (BL s16_G5x14) (BL s16_G5x15)) (BN (BL s16_G5x16) (BL s16_G5x17)))) (BN (BL s16_G5x18) (BN (BN (BL s16_G5x19) (BL s16_G5x20)) (BL s16_G5x21))))) (BN (BN (BN (BN (BL s16_G5x22) (BL s16_G5x23)) (BN (BN (BL s16_G5x24) (BL s16_G5x25)) (BL s16_G5x26))) (BN (BN (BL s16_G5x27) (BL s16_G5x28)) (BN (BN (BL s16_G5x29) (BL s16_G5x30)) (BN (BL s16_G5x31) (BL s16_G5x32))))) (BN (BN (BL s16_G5x33) (BN (BL s16_G5x34) (BL s16_G5x35))) (BN (BN (BN (BL s16_G5x36) (BL s16_G5x37)) (BL s16_G5x38)) (BN (BN (BL s16_G5x39) (BL s16_G5x40)) (BL s16_G5x41))))))
set_option maxHeartbeats 0 in theorem s16_C5x0 : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x1 : K true s16_T s16_t 4 s16_D4 s16_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x2 : K true s16_T s16_t 4 s16_D4 s16_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x3 : K true s16_T s16_t 4 s16_D4 s16_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x4 : K true s16_T s16_t 4 s16_D4 s16_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x5 : K true s16_T s16_t 4 s16_D4 s16_G5x5 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x6 : K true s16_T s16_t 4 s16_D4 s16_G5x6 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x7 : K true s16_T s16_t 4 s16_D4 s16_G5x7 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x8 : K true s16_T s16_t 4 s16_D4 s16_G5x8 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x9 : K true s16_T s16_t 4 s16_D4 s16_G5x9 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x10 : K true s16_T s16_t 4 s16_D4 s16_G5x10 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x11 : K true s16_T s16_t 4 s16_D4 s16_G5x11 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x12 : K true s16_T s16_t 4 s16_D4 s16_G5x12 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x13 : K true s16_T s16_t 4 s16_D4 s16_G5x13 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x14 : K true s16_T s16_t 4 s16_D4 s16_G5x14 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x15 : K true s16_T s16_t 4 s16_D4 s16_G5x15 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x16 : K true s16_T s16_t 4 s16_D4 s16_G5x16 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x17 : K true s16_T s16_t 4 s16_D4 s16_G5x17 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x18 : K true s16_T s16_t 4 s16_D4 s16_G5x18 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x19 : K true s16_T s16_t 4 s16_D4 s16_G5x19 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x20 : K true s16_T s16_t 4 s16_D4 s16_G5x20 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x21 : K true s16_T s16_t 4 s16_D4 s16_G5x21 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x22 : K true s16_T s16_t 4 s16_D4 s16_G5x22 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x23 : K true s16_T s16_t 4 s16_D4 s16_G5x23 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x24 : K true s16_T s16_t 4 s16_D4 s16_G5x24 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x25 : K true s16_T s16_t 4 s16_D4 s16_G5x25 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x26 : K true s16_T s16_t 4 s16_D4 s16_G5x26 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x27 : K true s16_T s16_t 4 s16_D4 s16_G5x27 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x28 : K true s16_T s16_t 4 s16_D4 s16_G5x28 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x29 : K true s16_T s16_t 4 s16_D4 s16_G5x29 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x30 : K true s16_T s16_t 4 s16_D4 s16_G5x30 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x31 : K true s16_T s16_t 4 s16_D4 s16_G5x31 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x32 : K true s16_T s16_t 4 s16_D4 s16_G5x32 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x33 : K true s16_T s16_t 4 s16_D4 s16_G5x33 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x34 : K true s16_T s16_t 4 s16_D4 s16_G5x34 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x35 : K true s16_T s16_t 4 s16_D4 s16_G5x35 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x36 : K true s16_T s16_t 4 s16_D4 s16_G5x36 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x37 : K true s16_T s16_t 4 s16_D4 s16_G5x37 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x38 : K true s16_T s16_t 4 s16_D4 s16_G5x38 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x39 : K true s16_T s16_t 4 s16_D4 s16_G5x39 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x40 : K true s16_T s16_t 4 s16_D4 s16_G5x40 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C5x41 : K true s16_T s16_t 4 s16_D4 s16_G5x41 = true := rfl
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x0) (LL s16_B s16_W s16_I4 s16_C5x1)) (LN (LL s16_B s16_W s16_I4 s16_C5x2) (LL s16_B s16_W s16_I4 s16_C5x3))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x4) (LL s16_B s16_W s16_I4 s16_C5x5)) (LN (LL s16_B s16_W s16_I4 s16_C5x6) (LL s16_B s16_W s16_I4 s16_C5x7)))) (LN (LL s16_B s16_W s16_I4 s16_C5x8) (LL s16_B s16_W s16_I4 s16_C5x9))) (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x10) (LL s16_B s16_W s16_I4 s16_C5x11)) (LN (LL s16_B s16_W s16_I4 s16_C5x12) (LL s16_B s16_W s16_I4 s16_C5x13))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x14) (LL s16_B s16_W s16_I4 s16_C5x15)) (LN (LL s16_B s16_W s16_I4 s16_C5x16) (LL s16_B s16_W s16_I4 s16_C5x17)))) (LN (LL s16_B s16_W s16_I4 s16_C5x18) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x19) (LL s16_B s16_W s16_I4 s16_C5x20)) (LL s16_B s16_W s16_I4 s16_C5x21))))) (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x22) (LL s16_B s16_W s16_I4 s16_C5x23)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x24) (LL s16_B s16_W s16_I4 s16_C5x25)) (LL s16_B s16_W s16_I4 s16_C5x26))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x27) (LL s16_B s16_W s16_I4 s16_C5x28)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x29) (LL s16_B s16_W s16_I4 s16_C5x30)) (LN (LL s16_B s16_W s16_I4 s16_C5x31) (LL s16_B s16_W s16_I4 s16_C5x32))))) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x33) (LN (LL s16_B s16_W s16_I4 s16_C5x34) (LL s16_B s16_W s16_I4 s16_C5x35))) (LN (LN (LN (LL s16_B s16_W s16_I4 s16_C5x36) (LL s16_B s16_W s16_I4 s16_C5x37)) (LL s16_B s16_W s16_I4 s16_C5x38)) (LN (LN (LL s16_B s16_W s16_I4 s16_C5x39) (LL s16_B s16_W s16_I4 s16_C5x40)) (LL s16_B s16_W s16_I4 s16_C5x41))))))
noncomputable def s16_G6x0:=[([w8,w4,w46,w1,w0,w2],[67,7,15,8,6,23,5,81,1,3,9,17,83,2,4,11,0]),([w8,w60,w4,w1,w0,w2],[81,3,5,7,11,1,13,8,23,67,83,17,28,68,0]),([w8,w3,w4,w1,w0,w2],[67,13,7,8,71,3,5,83,4,11,17,2,10,74,69,72,0]),([w127,w3,w4,w1,w0,w2],[3,13,23,8,25,22,16,72,6,2,4,9,14,71,70,1,12,7,5,75,69,0]),([w12,w15,w3,w4,w1,w0,w2],[13,3,15,6,5,2,17,26,77,8,7,1,12,46,9,11,35,67,71,0]),([w15,w3,w4,w1,w0,w2],[67,13,7,8,71,3,85,5,4,11,17,1,10,69,74,72,0]),([w3,w49,w1,w0,w2],[70,1,7,8,24,4,18,3,11,71,5,76,75,69,0]),([w8,w3,w92,w1,w0,w2],[3,5,11,13,1,10,7,71,4,17,83,79,2,28,74,73,68,67,0]),([w12,w8,w3,w4,w1,w0,w2],[13,3,6,5,15,1,17,8,7,2,12,11,35,68,71,67,0]),([w62,w3,w4,w1,w0,w2],[67,13,7,25,2,17,4,3,6,9,72,1,14,11,77,75,74,0]),([w128,w3,w4,w1,w0,w2],[70,7,8,18,71,3,2,85,11,5,37,74,69,67,72,0]),([w5,w3,w106,w1,w0,w2],[76,16,6,10,1,7,3,5,70,18,12,15,11,71,86,75,68,0]),([w37,w5,w3,w1,w0,w2],[70,1,10,68,4,22,2,16,73,76,6,0]),([w61,w3,w4,w1,w0,w2],[70,8,7,18,1,71,3,5,83,11,74,69,67,72,0]),([w23,w3,w4,w1,w0,w2],[67,10,68,4,71,7,69,12,74,0]),([w30,w3,w4,w1,w0,w2],[71,5,15,3,22,16,17,13,1,11,14,72,69,70,75,67,0]),([w13,w48,w3,w4,w1,w0,w2],[15,3,11,9,8,7,22,4,72,17,14,19,35,67,68,0])]
noncomputable def s16_G6x1:=[([w3,w4,w192,w1,w0,w2],[67,7,8,2,70,5,6,85,9,26,17,1,3,11,72,77,74,0]),([w218,w3,w4,w1,w0,w2],[67,4,7,8,1,6,5,23,74,3,17,83,11,72,77]),([w15,w3,w10,w1,w0,w2],[6,5,16,13,2,26,8,79,7,9,85,3,4,11,17,1,67,29,10,73,68,83,0]),([w15,w3,w4,w16,w1,w0,w2],[5,4,2,7,3,13,67,8,32,1,9,10,6,73,70,71]),([w170,w3,w4,w1,w0],[67,68,7,9,1,18,5,4,69,2,0]),([w3,w4,w1,w0,w54,w2],[72,1,13,11,17,22,14,23,15,5,71,25,69,70,75,67,0]),([w8,w3,w10,w1,w0,w2],[6,7,3,5,1,13,8,16,4,79,83,11,17,2,28,10,73,68,85,67,0]),([w8,w3,w4,w16,w1,w0,w2],[7,4,1,5,3,13,8,32,67,2,10,6,73,70,71,0]),([w3,w4,w44,w0,w2],[70,2,8,67,16,5,3,69,4,6,72,74,0]),([w12,w11,w3,w4,w1,w0],[68,6,18,4,17,69,3,5,15,2,7,27,67,71,72,0]),([w3,w4,w1,w0,w74,w2],[67,13,7,25,2,17,3,1,11,4,72,23,14,75,74,77,0]),([w23,w4,w1,w0,w2],[68,10,69,4,6,2,1,12,7,71,20,70,0])]
noncomputable def s16_G6x2:=[([w8,w15,w4,w1,w0,w2],[3,15,7,25,26,13,23,8,1,67,2,10,9,14,11,17,71,81,0]),([w15,w3,w4,w329,w1,w0,w2],[26,7,15,5,2,14,8,10,6,71,18,20,19,81,75,67]),([w8,w3,w4,w49,w1,w0,w2],[5,3,6,7,1,81,83,23,71,18,28]),([w5,w17,w3,w1,w0,w2],[76,16,3,11,4,2,5,7,13,22,18,12,1,10,38,9,90,74,75,68,0]),([w5,w17,w3,w4,w1,w0,w2],[3,5,16,6,2,90,7,23,18,14,74,4,1,10,38,67,0]),([w13,w3,w4,w1,w35,w0,w2],[2,9,10,7,4,14,8,69,22,67,73,5,68,74,72])]
noncomputable def s16_G6x3:=[([w13,w22,w3,w4,w1,w0,w2],[4,8,16,9,6,7,22,69,67,5,3,15,11,72,71,73,70,68,0]),([w8,w3,w49,w1,w0,w2],[3,11,5,7,13,1,8,71,4,10,17,76,24,83,28,88,78,67,0]),([w8,w3,w4,w1,w0,w54,w2],[3,15,11,13,8,1,17,5,71,2,22,28,10,77,67,0]),([w68,w4,w1,w0,w2],[73,69,10,3,2,4,6,1,5,12,71,7,74,67,0]),([w68,w3,w4,w1,w0,w2],[67,69,4,10,7,73,71,5,3,74,0]),([w3,w4,w1,w0,w75],[67,8,13,70,2,5,1,6,34,11,14,4,69,72,73,0]),([w186,w4,w1,w0,w2],[68,67,2,7,4,6,1,20,69,5,70,0]),([w34,w4,w1,w0,w2],[68,10,69,3,4,2,6,12,1,5,21,71,74,0]),([w34,w3,w4,w1,w0,w2],[69,15,10,12,3,71,5,68,6,16,74,67,0]),([w3,w4,w43,w0,w2],[67,8,70,7,2,1,5,6,69,4,72,74,0])]
noncomputable def s16_G6x4:=[([w37,w15,w3,w4,w1,w0,w2],[13,8,2,4,43,16,9,67,7,69,6,1,17,71,70,68,0]),([w8,w5,w3,w1,w0,w2],[6,7,3,5,1,13,10,76,16,4,11,88,2,8,38,73,68,83,67,0]),([w37,w8,w3,w4,w1,w0,w2],[13,8,1,4,43,7,11,67,68,6,2,21,17,71,70,69,0]),([w3,w4,w159,w1,w0,w2],[73,16,5,2,1,70,51,69,3,71,67,74,0]),([w3,w4,w1,w6,w0,w18,w2],[23,3,1,4,6,25,5,68,2,10,14,7,70,73,0]),([w13,w3,w4,w1,w0,w29,w2],[2,4,9,69,22,6,11,5,1,3,70,72,73,68,0]),([w101,w3,w4,w1,w0,w2],[73,5,16,2,1,4,6,3,34,69,15,71,67,74,0]),([w154,w4,w1,w0,w2],[68,67,10,2,7,4,69,70,1,5,0]),([w3,w4,w1,w6,w0,w141,w2],[23,3,1,10,25,14,5,68,6,2,16,72,70,78])]
noncomputable def s16_G6x5:=[([w3,w10,w1,w20,w0,w2],[79,16,8,13,73,9,12,5,4,6,70,68,0]),([w22,w3,w4,w16,w0,w2],[67,69,4,8,14,16,73,11,26,12,9,6,5,70,0]),([w3,w4,w1,w0,w140,w2],[73,67,69,4,2,1,5,7,3,6,43,74,0]),([w5,w15,w3,w4,w1,w0,w2],[3,5,7,2,6,9,85,10,14,25,70,4,1,18,20,71,67,73]),([w88,w3,w1,w0,w2],[67,10,4,7,70,23,12,1,3,11,5,69,75,0]),([w11,w3,w4,w1,w0,w28,w2],[3,4,11,12,2,16,13,72,1,7,24,33,18,68,71,67,0]),([w9,w3,w10,w1,w0,w2],[79,7,1,73,2,5,4,40,69,70,6,68,0]),([w57,w3,w10,w1,w0,w2],[100,79,2,5,32,1,70,73,4,68]),([w5,w3,w16,w1,w0,w2],[84,4,2,16,70,1,10,32,5,76,6,73,0])]
noncomputable def s16_G6x6:=[([w8,w4,w1,w20,w0,w2],[88,7,13,5,8,3,1,4,26,17,2,67,21,69,73,71,0]),([w5,w15,w3,w1,w0,w2],[3,5,7,11,13,2,10,76,9,26,4,16,85,67,1,20,73,68,74,75,0]),([w3,w4,w1,w6,w0,w14,w2],[4,6,1,5,22,13,11,3,15,20,2,12,7,8,30,68,67,69,72,0]),([w8,w17,w4,w1,w0,w2],[67,13,7,25,3,11,2,9,28,1,38,4,21,14,71,81,0]),([w17,w3,w10,w1,w0,w2],[79,16,6,13,5,3,2,4,12,90,1,8,28,9,18,11,85,68,76,0]),([w11,w3,w4,w1,w6,w0],[4,6,72,14,2,25,8,22,16,23,13,5,15,69,67,30,68,0]),([w7,w3,w4,w1,w6,w0],[68,3,9,1,11,15,22,13,8,16,5,67,7,72,69,0]),([w5,w3,w1,w0,w2],[70,1,10,16,2,4,18,6,5,3,68,76,69,0]),([w5,w61,w3,w1,w0,w2],[6,7,3,5,10,1,18,70,16,76,4,8,13,68,11,83,75,0]),([w12,w5,w3,w1,w0,w2],[84,6,2,4,1,3,5,15,18,68,10,7,36,74,75,76,0]),([w3,w4,w1,w6,w0,w362,w2],[4,6,1,13,8,11,22,5,72,15,3,12,7,30,71,77])]
noncomputable def s16_G6x7:=[([w3,w4,w112,w1,w0,w2],[70,2,5,16,12,3,90,11,9,28,71,74,67,72,77,0]),([w3,w155,w4,w1,w0,w2],[67,73,9,5,7,4,69,1,15,2,43,0]),([w3,w4,w1,w0,w14,w18,w2],[6,5,4,3,1,7,18,76,15,20,2,21,14,40,19,73,70,10,12,68,0]),([w8,w5,w3,w4,w1,w0,w2],[7,3,6,5,1,81,83,2,4,10,38,21,86]),([w12,w17,w3,w4,w1,w0,w2],[13,3,15,6,5,2,12,77,22,7,1,17,9,18,11,41,67,0]),([w21,w3,w4,w1,w0,w2],[2,4,3,5,16,11,12,9,13,34,67,69,15,14,72,75,74,71,0])]
noncomputable def s16_G6x8:=[([w39,w3,w4,w1,w0,w18,w2],[3,10,4,23,5,6,68,2,70,16,20,14,19,72,73,76,0]),([w11,w3,w56,w1,w0,w2],[12,3,8,4,11,23,16,72,14,68,82,71,19,33,69,70,78,91,0]),([w3,w4,w1,w0,w66,w2],[68,70,2,1,6,8,5,3,18,72,74,67,71,69]),([w13,w3,w4,w51,w1,w0,w2],[9,14,2,10,16,6,7,68,25,1,72,70,78]),([w33,w11,w3,w4,w0,w2],[69,4,10,31,3,23,71,6,2,72,14,67,73,77,78,0])]
noncomputable def s16_G6x9:=[([w3,w4,w1,w114,w0,w2],[67,13,7,8,2,4,5,3,70,26,9,17,1,69,72,0]),([w5,w3,w4,w1,w0,w14,w2],[6,7,1,80,3,5,86,4,20,18,2,21,83,73,70,68,0]),([w17,w3,w4,w1,w6,w0,w2],[4,6,2,14,5,15,22,13,11,1,68,72,8,28,9,12,7,30,67,0]),([w84,w9,w3,w4,w0,w2],[70,1,7,69,9,13,67,5,3,2,73,0]),([w13,w3,w4,w1,w6,w0],[9,1,4,6,14,72,8,22,5,7,32,69,25,15,0]),([w5,w91,w3,w1,w0,w2],[84,4,43,32,2,1,70,5,18,73,6,67,0]),([w17,w3,w4,w1,w0,w18,w2],[5,16,3,6,4,2,23,18,1,10,38,14,40,12,85,74,76]),([w11,w3,w4,w56,w1,w0,w2],[12,3,10,23,16,14,68,8,6,72,25,70,78,91]),([w5,w3,w1,w0,w2,w169],[76,3,7,6,5,4,10,9,68,1,33,2,16,74,0]),([w5,w39,w3,w1,w0,w2],[76,13,3,11,5,7,2,10,68,16,50,72,74,0]),([w5,w3,w1,w6,w0,w2],[2,3,11,1,4,5,10,68,22,15,9,69,76,7,45,73,74,75,0])]
noncomputable def s16_G6x10:=[([w3,w4,w1,w20,w6,w0,w2],[4,9,13,8,5,22,26,69,67,15,6,7,72,0]),([w5,w3,w1,w0,w14,w2],[76,3,7,5,1,11,4,13,22,18,12,20,2,21,10,86,80,70,68,0]),([w4,w1,w199,w0,w2],[69,67,10,73,4,2,70,1,5,7,0]),([w9,w3,w4,w1,w6,w0,w2],[2,13,1,4,3,69,22,9,5,6,7,72,70,0]),([w3,w4,w1,w0,w99,w2],[68,9,26,1,15,43,16,69,22,7,4,6,67,5,71,74,0]),([w3,w4,w1,w0,w36],[67,8,13,7,2,3,4,1,10,11,5,12,89,23,14,72,74,0]),([w5,w3,w4,w1,w6,w0,w2],[2,6,1,14,5,68,23,10,25,4,70,7,72,73]),([w3,w4,w16,w0,w29,w2],[73,67,69,2,1,6,70,14,5,7,11,0])]
noncomputable def s16_G6x11:=[([w3,w4,w1,w0,w163,w2],[70,1,7,23,12,4,25,6,14,86,71,11,72,77,67,0]),([w3,w4,w160,w1,w0,w2],[68,70,8,2,3,5,17,12,6,72,74,73,0]),([w60,w4,w1,w0,w14,w2],[67,80,12,7,3,20,23,1,5,11,86,2,71,68,70,0]),([w15,w3,w4,w1,w0,w18,w2],[5,3,7,2,9,4,6,10,1,18,20,14,58,19,8,73,70,90,0]),([w12,w3,w4,w1,w0,w14,w2],[13,3,1,15,6,5,12,22,7,46,2,18,11,17,41,68,67,69,0]),([w8,w3,w4,w1,w0,w18,w2],[7,6,3,5,4,1,10,2,75,74,18,15,38,21,14,58,19,8,71,67,0])]
noncomputable def s16_G6x12:=[([w3,w4,w1,w81,w0,w2],[70,2,7,12,6,16,14,4,67,5,69,28,9,13,11,72,75,0]),([w15,w3,w4,w1,w6,w0,w2],[15,26,13,11,2,8,5,1,68,72,22,20,9,14,10,17,7,47,71,67]),([w3,w10,w1,w0,w14,w2],[79,6,7,1,13,5,4,3,86,12,29,2,21,18,11,8,68,76,73,83,0]),([w3,w4,w194,w0,w2],[73,67,10,69,4,2,3,1,5,7,70,0]),([w8,w3,w4,w1,w0,w2,w205],[3,15,6,5,13,8,1,17,71,9,12,28,10,11,68,72,67,0]),([w8,w39,w4,w1,w0,w2],[67,13,7,25,17,23,3,11,10,1,4,68,9,14,71,81,0]),([w8,w3,w4,w1,w6,w0,w2],[4,3,11,1,5,13,8,2,22,15,28,10,17,7,47,68,72,71,67,0]),([w3,w4,w71,w1,w6,w0],[87,9,4,1,5,3,22,16,6,8,72,15,69,67,27,30,77,0]),([w30,w3,w4,w1,w6,w0,w2],[15,3,11,13,22,8,5,1,72,17,16,30,68,67])]
noncomputable def s16_G6x13:=[([w3,w4,w46,w1,w6,w0,w2],[3,23,15,8,5,6,10,68,67,20,4,14,27,7,72,74,73,0]),([w60,w3,w4,w1,w6,w0,w2],[6,8,25,23,4,3,5,68,15,74,20,14,10,7,67,72,71,73,0]),([w22,w11,w4,w1,w0,w2],[82,12,4,69,10,23,16,9,71,3,68,73,67,0]),([w15,w4,w1,w0,w14,w2],[67,7,13,25,26,1,15,64,20,2,9,14,11,80,71,0]),([w3,w4,w1,w203,w0,w2],[68,67,10,4,3,2,5,1,7,6,15,69,0]),([w3,w4,w1,w53,w0,w2],[68,3,2,6,15,1,22,5,16,4,69,71,67,0]),([w3,w4,w1,w97,w0,w2],[68,70,2,1,5,16,8,69,71,67,74,0]),([w3,w4,w1,w139,w0,w2],[68,67,2,4,3,5,32,1,70,69]),([w3,w4,w1,w202,w0,w2],[68,3,9,11,1,15,16,5,43,13,69,22,71,67,0]),([w3,w4,w1,w6,w0,w25],[68,3,2,11,15,1,13,69,16,7,47,30,5,45,25,72,0]),([w3,w4,w1,w6,w0,w2],[68,3,2,15,1,69,22,6,72,4,8,7,67,71,74,0]),([w13,w3,w51,w1,w0,w2],[9,6,2,4,8,7,22,32,14,72,15,1,68,27,35,70,69,78,0]),([w13,w3,w4,w42,w0,w2],[9,4,69,1,22,3,72,8,6,15,14,73,77,78,70,0])]
noncomputable def s16_G6x14:=[([w24,w3,w4,w0,w2],[70,1,12,7,67,13,5,3,9,22,6,4,21,69,0]),([w3,w10,w1,w6,w0,w2],[68,2,6,15,1,3,8,11,5,4,9,69,79,10,87,7,0])]
noncomputable def s16_G6x15:=[([w13,w3,w4,w1,w43,w0,w2],[9,4,2,8,13,22,32,7,69,5,72,70,0]),([w145,w3,w4,w1,w0,w2],[67,68,10,9,7,1,4,5,69,33,74,0]),([w210,w3,w4,w1,w0],[67,68,23,7,8,70,5,1,3,6,74]),([w119,w3,w4,w1,w0,w2],[67,13,7,8,1,5,70,6,9,3,17,4,21,11,69,72,75,0]),([w3,w4,w52,w1,w0],[67,8,74,7,2,9,5,3,12,91,6,72,0]),([w5,w39,w3,w4,w1,w0,w2],[3,2,5,10,6,68,23,14,25,70,4,16,20,72,67,73,0]),([w8,w3,w4,w331,w1,w0,w2],[5,13,32,3,67,8,71,4,2,10,7,78,73]),([w39,w3,w10,w1,w0,w2],[79,68,6,13,8,3,11,17,2,5,16,10,7,72,76,0]),([w12,w13,w3,w4,w1,w0],[69,4,9,1,6,5,68,3,36,7,16,35,27,15,72,0])]
noncomputable def s16_G6x16:=[([w58,w15,w3,w4,w1,w0,w2],[7,8,2,5,13,9,67,69,6,1,10,25,71,74,75,0]),([w31,w15,w3,w4,w1,w0,w2],[6,8,2,4,25,11,17,9,14,68,70,13,5,1,12,20,10,48,71,67,69,72]),([w3,w4,w1,w0,w14,w2,w25],[4,6,1,7,14,12,68,15,46,2,21,18,19,11,17,30,22,5,67,86,69,0]),([w17,w3,w4,w1,w0,w2,w55],[3,25,13,16,6,2,12,23,14,1,74,8,28,18,19,4,5,75,67,0]),([w151,w3,w1,w0,w2],[67,10,4,7,70,2,1,14,11,5,18,84,75,0]),([w256,w3,w1,w0,w2],[68,67,8,2,14,5,16,70,1,69])]
noncomputable def s16_G6x17:=[([w11,w4,w1,w0,w14,w2],[67,12,13,20,6,1,21,23,4,14,68,9,11,80,71,103,0]),([w13,w3,w4,w1,w0,w14,w2],[4,6,1,7,22,14,67,12,5,15,20,2,21,68,19,11,8,41,72,86,69,0]),([w31,w17,w3,w4,w1,w0,w2],[6,2,18,4,25,14,16,12,37,11,74,68,13,5,1,8,24,28,48]),([w3,w4,w1,w0,w73,w2],[70,1,7,12,4,9,5,6,67,13,21,69,11,72,75,0]),([w3,w4,w1,w0,w36,w2],[67,8,13,72,1,11,12,14,10,23,89,74,69,0]),([w3,w4,w1,w0,w28,w2],[2,15,3,7,11,1,12,13,32,34,71,67,23,14,69,75,74,30,72,0])]
noncomputable def s16_G6x18:=[([w15,w3,w4,w1,w0,w2,w55],[3,25,13,2,8,9,66,14,10,70,1,12,6,20,19,4,5,75,69,71,0]),([w8,w3,w4,w1,w0,w2,w55],[3,16,13,25,6,1,8,81,2,12,28,19,4,5,71,75,67,0]),([w77,w11,w3,w1,w0,w2],[68,10,3,12,4,6,2,72,98,69,73,71,74,67,0]),([w3,w4,w1,w0,w98,w2],[68,3,9,1,15,22,7,69,71,6,67,21,5,74,0]),([w13,w3,w4,w1,w0,w18,w2],[2,14,9,68,10,4,7,3,5,1,19,6,70,73,72,0]),([w3,w4,w1,w6,w0,w29,w2],[2,4,1,6,5,69,22,9,11,3,7,70,73,68,72,0]),([w3,w4,w1,w6,w0,w167,w2],[2,4,1,11,69,22,9,13,72,8,32,68,0]),([w89,w3,w1,w0,w2],[68,70,2,10,7,1,12,69,16,25,74,0])]
noncomputable def s16_G6x19:=[([w37,w3,w4,w20,w0,w2],[69,4,8,67,70,16,26,3,13,6,9,11,73,0]),([w5,w3,w50,w1,w0,w2],[6,2,70,10,18,9,7,3,1,68,15,4,76,75,0]),([w13,w3,w4,w1,w0,w2],[69,15,9,1,3,22,68,72,6,8,5,4,67,71,74,0]),([w13,w3,w4,w43,w0,w2],[9,4,2,6,8,7,22,32,14,72,15,1,13,69,5,35,70,67,95,0]),([w3,w4,w1,w161,w0,w2],[69,4,8,70,2,7,17,67,72,75,0]),([w13,w3,w10,w1,w0,w2],[2,6,68,9,8,15,3,1,16,4,7,79,73,5,10,32,69,0]),([w5,w3,w71,w1,w0,w2],[84,9,1,16,70,4,34,10,76,2,68,0]),([w8,w22,w4,w1,w0,w2],[88,7,13,5,1,6,8,71,4,17,69,3,28,11,67,73,0]),([w8,w11,w4,w1,w0,w2],[3,13,71,8,21,1,23,4,11,67,10,17,14,68,94,81,0]),([w8,w13,w3,w4,w1,w0,w2],[4,3,11,1,7,8,68,72,2,22,17,5,15,28,21,14,10,19,35,67,71,83,0]),([w3,w4,w1,w0,w164,w2],[73,25,16,2,1,70,51,69,4,71,67,0]),([w84,w5,w3,w1,w0,w2],[84,9,5,1,16,70,4,10,76,3,73,0])]
noncomputable def s16_G6x20:=[([w79,w3,w4,w1,w0,w2],[72,9,13,11,17,22,14,2,15,7,65,71,69,70,75,67,0]),([w33,w3,w4,w0,w2],[69,4,2,10,6,73,3,1,67,24,71,7,0]),([w13,w5,w3,w1,w0,w2],[2,6,1,3,16,4,9,10,68,7,22,32,15,76,5,36,73,69,70,0]),([w3,w4,w50,w1,w0,w2],[68,70,2,8,6,9,7,1,3,18,72,74,67,71,69]),([w3,w4,w1,w137,w0,w2],[69,4,8,70,12,2,16,72,67,75,0]),([w8,w84,w3,w4,w1,w0,w2],[7,4,5,1,6,67,8,13,2,3,26,21,10,73,71,70,83,0])]
noncomputable def s16_G6x21:=[([w3,w4,w52,w1,w0,w2],[68,67,8,3,72,6,74,12,2,91,73,0]),([w15,w3,w4,w71,w1,w0,w2],[4,2,8,9,3,7,67,69,1,14,10,19,11,17,68,70,72,71,85,0]),([w8,w3,w4,w71,w1,w0,w2],[4,6,7,14,8,1,67,2,72,21,10,19,11,17,68,71,70,83,0]),([w221,w3,w4,w1,w0,w2],[67,68,2,7,9,5,70,69,1]),([w13,w3,w130,w4,w1,w0,w2],[4,6,9,22,7,8,14,15,72,12,5,19,11,35,71,67,77,0]),([w5,w69,w3,w1,w0,w2],[76,7,13,5,73,2,1,4,22,18,70,3]),([w5,w11,w3,w1,w0,w2],[3,11,10,18,2,16,76,68,72,70,71,69,33,73,82,67,0]),([w212,w3,w4,w1,w0],[67,68,5,2,70,1,69,21,73]),([w3,w4,w1,w65,w0,w2],[69,4,67,9,8,70,2,7,1,72,75,0])]
noncomputable def s16_G6x22:=[([w280,w3,w4,w1,w0,w2],[67,8,69,7,71,70,12,5,73,0]),([w185,w3,w4,w1,w0,w2],[70,12,71,69,4,25,16,2,68,0]),([w3,w157,w1,w0,w2],[73,5,69,70,2,8,1,12,16,76,75,0]),([w120,w3,w4,w1,w0,w2],[68,23,70,7,1,8,69,25,16,71,67,74,0]),([w3,w4,w1,w35,w6,w0,w2],[23,1,14,4,10,68,8,69,72,9,22,7,67,74,73]),([w13,w3,w108,w1,w0,w2],[9,6,68,1,15,22,72,3,8,4,69,5,73,74,0])]
noncomputable def s16_G6x23:=[([w11,w4,w1,w20,w0,w2],[82,8,4,69,12,16,9,23,67,73,71,68,0]),([w13,w3,w4,w1,w20,w0,w2],[4,9,26,8,16,22,7,13,69,67,5,15,6,44,73,70,72,0]),([w8,w58,w3,w4,w1,w0,w2],[7,5,1,8,13,14,88,67,2,6,21,71,75,69,0]),([w8,w31,w3,w4,w1,w0,w2],[6,8,1,4,25,14,11,17,68,74,2,12,13,5,15,28,21,10,48,72,71,67]),([w3,w1,w162,w0,w2],[69,70,2,8,16,1,12,27,73,93,75,0]),([w3,w51,w1,w0,w2],[70,2,8,7,1,6,18,68,3,16,27,72,74,71,67,77,0]),([w3,w134,w1,w0,w2],[70,8,67,24,7,5,4,14,11,9,17,96,0]),([w3,w56,w1,w0,w2],[70,2,8,19,12,4,3,9,71,68,27,93,6,72,77,74,0]),([w31,w3,w4,w1,w0,w14,w2],[11,1,12,3,4,25,80,16,68,13,5,20,2,48,8,69,70,72])]
noncomputable def s16_G6x24:=[([w79,w15,w3,w4,w1,w0,w2],[4,6,17,2,13,10,11,15,26,7,71,22,20,3,77,67,0]),([w3,w4,w1,w0,w14,w2,w55],[3,1,12,25,13,11,80,16,20,2,19,4,8,5,67,69,75,70,0]),([w3,w105,w4,w1,w0,w2],[67,8,13,72,9,12,2,10,16,3,6,14,74,75,69,101,0]),([w5,w11,w3,w4,w1,w0,w2],[3,10,23,16,68,6,18,14,70,4,5,72,91,71,67,73,0]),([w3,w10,w1,w0,w29,w2],[79,2,7,1,73,5,4,40,70,69,3,68,0]),([w13,w17,w3,w4,w1,w0,w2],[4,6,2,9,14,7,22,15,12,5,1,8,28,19,11,41,67,90,68,72,0]),([w37,w9,w3,w4,w0,w2],[69,4,2,67,22,1,73,7,6,3,13,70,0])]
noncomputable def s16_G6x25:=[([w264,w15,w3,w4,w1,w0,w2],[15,7,5,9,2,8,13,67,4,1,10,71]),([w84,w15,w3,w4,w1,w0,w2],[4,7,5,2,9,6,8,67,13,3,1,10,73,85,70,0]),([w17,w3,w4,w1,w0,w2,w25],[4,6,14,7,16,15,2,12,9,1,17,18,11,30,22,5,90,0]),([w21,w11,w3,w4,w1,w0,w2],[4,3,11,12,2,16,13,72,68,9,5,24,33,18,67,71,0]),([w11,w3,w4,w1,w0,w18,w2],[3,10,4,18,23,16,6,68,13,70,5,72,73,71,67,0]),([w13,w9,w3,w4,w1,w0,w2],[2,13,9,4,3,1,32,22,7,69,5,6,70,73,0]),([w22,w3,w4,w1,w6,w0,w2],[4,8,5,9,6,22,11,69,3,72,15,7,71,68,67,70,73,0]),([w7,w5,w3,w1,w0,w2],[3,68,6,15,22,9,1,16,10,76,2,50,71,69,74,73,0]),([w5,w3,w1,w0,w2,w118],[1,6,2,3,68,10,70,7,18,13,72,76,75,0]),([w5,w3,w1,w0,w2,w25],[2,3,1,6,16,68,4,18,15,7,9,34,32,45,10,5,69,76,73,0]),([w13,w5,w3,w4,w1,w0,w2],[2,6,9,14,7,1,16,68,10,70,5,4,73])]
noncomputable def s16_G6x26:=[([w13,w15,w3,w4,w1,w0,w2],[4,6,2,9,7,8,15,26,14,17,5,1,22,20,10,19,11,35,67,85,72,77,0]),([w100,w3,w4,w1,w0,w2],[3,13,23,8,16,1,11,72,22,4,14,7,71,70,9,12,5,32,17,75,69,0]),([w147,w3,w4,w1,w0,w2],[67,10,73,12,4,71,3,7,69,74,0]),([w37,w3,w4,w1,w6,w0],[69,4,9,1,22,68,11,5,16,8,32,15,67,13,72,0]),([w48,w3,w4,w1,w0,w2],[71,7,15,22,14,11,17,13,9,32,37,72,69,70,75,67,0]),([w3,w4,w42,w0,w2],[73,69,10,15,3,2,6,1,4,31,16,7,77,0]),([w11,w3,w4,w44,w0,w2],[31,10,4,67,16,3,71,13,69,92,14,6,70,72,0]),([w3,w4,w1,w0,w75,w2],[69,4,67,8,70,2,1,72,11,75,0]),([w3,w4,w1,w0,w83,w2],[73,16,2,1,3,15,11,34,69,4,67,7,30,71,74,0])]
noncomputable def s16_G6x27:=[([w13,w3,w4,w46,w1,w0,w2],[14,23,15,8,7,6,9,10,68,67,5,20,4,19,72,74,73,0]),([w13,w60,w3,w4,w1,w0,w2],[6,8,16,23,4,3,7,68,74,5,15,20,14,10,67,72,71,73,0]),([w11,w3,w4,w1,w0,w2],[69,4,10,12,3,67,68,71,72,74,0]),([w184,w3,w4,w1,w0,w2],[67,69,4,7,10,73,9,5,71,74,0]),([w104,w3,w4,w1,w0,w2],[69,4,10,12,3,71,7,68,6,24,2,70,67,0]),([w22,w3,w10,w1,w0,w2],[79,7,73,12,9,8,16,4,5,3,69,70,68,0]),([w15,w3,w4,w1,w0,w2,w374],[15,26,7,14,2,8,4,17,71,1,12,20,10,19,11,72,67]),([w15,w3,w4,w1,w0,w2,w25],[15,26,16,14,2,7,4,17,11,1,12,46,47,8,5,67,71,85,0]),([w8,w3,w4,w1,w0,w2,w25],[4,3,11,7,1,17,68,2,12,15,21,14,19,47,8,5,67,71,83,0]),([w11,w3,w10,w1,w0,w2],[68,6,8,12,3,2,16,79,71,73,69,10,67,72,0])]
noncomputable def s16_D6:=(BN (BN (BN (BN (BN (BN (BL s16_G6x0) (BL s16_G6x1)) (BN (BL s16_G6x2) (BL s16_G6x3))) (BN (BN (BL s16_G6x4) (BL s16_G6x5)) (BN (BL s16_G6x6) (BL s16_G6x7)))) (BL s16_G6x8)) (BN (BN (BN (BL s16_G6x9) (BL s16_G6x10)) (BN (BN (BL s16_G6x11) (BL s16_G6x12)) (BN (BL s16_G6x13) (BL s16_G6x14)))) (BL s16_G6x15))) (BN (BN (BN (BL s16_G6x16) (BN (BL s16_G6x17) (BL s16_G6x18))) (BN (BL s16_G6x19) (BN (BL s16_G6x20) (BL s16_G6x21)))) (BN (BN (BL s16_G6x22) (BL s16_G6x23)) (BN (BN (BL s16_G6x24) (BL s16_G6x25)) (BN (BL s16_G6x26) (BL s16_G6x27))))))
set_option maxHeartbeats 0 in theorem s16_C6x0 : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x1 : K true s16_T s16_t 5 s16_D5 s16_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x2 : K true s16_T s16_t 5 s16_D5 s16_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x3 : K true s16_T s16_t 5 s16_D5 s16_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x4 : K true s16_T s16_t 5 s16_D5 s16_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x5 : K true s16_T s16_t 5 s16_D5 s16_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x6 : K true s16_T s16_t 5 s16_D5 s16_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x7 : K true s16_T s16_t 5 s16_D5 s16_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x8 : K true s16_T s16_t 5 s16_D5 s16_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x9 : K true s16_T s16_t 5 s16_D5 s16_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x10 : K true s16_T s16_t 5 s16_D5 s16_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x11 : K true s16_T s16_t 5 s16_D5 s16_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x12 : K true s16_T s16_t 5 s16_D5 s16_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x13 : K true s16_T s16_t 5 s16_D5 s16_G6x13 = true := rfl
theorem s16_C6x14 : K true s16_T s16_t 5 s16_D5 s16_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x15 : K true s16_T s16_t 5 s16_D5 s16_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x16 : K true s16_T s16_t 5 s16_D5 s16_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x17 : K true s16_T s16_t 5 s16_D5 s16_G6x17 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x18 : K true s16_T s16_t 5 s16_D5 s16_G6x18 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x19 : K true s16_T s16_t 5 s16_D5 s16_G6x19 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x20 : K true s16_T s16_t 5 s16_D5 s16_G6x20 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x21 : K true s16_T s16_t 5 s16_D5 s16_G6x21 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x22 : K true s16_T s16_t 5 s16_D5 s16_G6x22 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x23 : K true s16_T s16_t 5 s16_D5 s16_G6x23 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x24 : K true s16_T s16_t 5 s16_D5 s16_G6x24 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x25 : K true s16_T s16_t 5 s16_D5 s16_G6x25 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x26 : K true s16_T s16_t 5 s16_D5 s16_G6x26 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C6x27 : K true s16_T s16_t 5 s16_D5 s16_G6x27 = true := rfl
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x0) (LL s16_B s16_W s16_I5 s16_C6x1)) (LN (LL s16_B s16_W s16_I5 s16_C6x2) (LL s16_B s16_W s16_I5 s16_C6x3))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x4) (LL s16_B s16_W s16_I5 s16_C6x5)) (LN (LL s16_B s16_W s16_I5 s16_C6x6) (LL s16_B s16_W s16_I5 s16_C6x7)))) (LL s16_B s16_W s16_I5 s16_C6x8)) (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x9) (LL s16_B s16_W s16_I5 s16_C6x10)) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x11) (LL s16_B s16_W s16_I5 s16_C6x12)) (LN (LL s16_B s16_W s16_I5 s16_C6x13) (LL s16_B s16_W s16_I5 s16_C6x14)))) (LL s16_B s16_W s16_I5 s16_C6x15))) (LN (LN (LN (LL s16_B s16_W s16_I5 s16_C6x16) (LN (LL s16_B s16_W s16_I5 s16_C6x17) (LL s16_B s16_W s16_I5 s16_C6x18))) (LN (LL s16_B s16_W s16_I5 s16_C6x19) (LN (LL s16_B s16_W s16_I5 s16_C6x20) (LL s16_B s16_W s16_I5 s16_C6x21)))) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x22) (LL s16_B s16_W s16_I5 s16_C6x23)) (LN (LN (LL s16_B s16_W s16_I5 s16_C6x24) (LL s16_B s16_W s16_I5 s16_C6x25)) (LN (LL s16_B s16_W s16_I5 s16_C6x26) (LL s16_B s16_W s16_I5 s16_C6x27))))))
noncomputable def s16_G7x0:=[([w15,w3,w4,w1,w0,w2],[15,6,5,13,7,23,8,67,14,9,71,26,85,10,25,11,17,69,1,20,74,0]),([w8,w3,w4,w1,w0,w2],[4,6,7,14,25,67,1,8,71,13,10,83,11,17,69,2,15,28,21,74,75,0]),([w3,w10,w1,w0,w2],[2,6,16,5,75,8,40,15,3,13,9,68,1,73,10,0]),([w3,w4,w46,w1,w0,w2],[70,8,7,67,6,23,3,5,68,75,9,4,74,0]),([w60,w3,w4,w1,w0,w2],[70,12,7,3,23,8,6,75,9,5,71,67,68,74,0]),([w3,w4,w16,w1,w0,w2],[73,32,9,69,4,10,67,3,1,5,6,31,0]),([w12,w3,w4,w1,w0,w2],[69,4,68,6,2,3,1,5,18,15,17,8,7,35,67,0])]
noncomputable def s16_G7x1:=[([w3,w4,w1,w20,w0,w2],[67,8,16,13,70,5,3,69,4,61,9,6,26,0]),([w9,w3,w4,w1,w0,w2],[70,1,7,67,13,2,5,3,69,22,6,40,4,55,0]),([w37,w3,w4,w1,w0,w2],[69,4,22,68,9,16,8,67,11,1,6,2,57,0]),([w57,w3,w4,w1,w0,w2],[69,70,4,2,8,67,1,6,57,5,32,77,73,0]),([w5,w3,w1,w0,w2],[2,3,11,7,1,5,4,70,10,18,15,16,69,75,0]),([w5,w3,w4,w1,w0,w2],[70,1,7,6,2,10,18,3,75,16,68,5,4,74,67,0]),([w17,w3,w4,w1,w0,w2],[67,16,13,3,12,11,5,22,2,4,9,90,1,8,28,14,74,77,0])]
noncomputable def s16_G7x2:=[([w3,w4,w1,w0,w14,w2],[67,13,3,12,7,1,25,22,11,4,86,20,2,21,14,8,75,74,77,0]),([w3,w4,w1,w6,w0,w2],[2,4,6,1,13,68,22,5,14,9,8,11,69,72,15,25,67,7,30,74,0]),([w91,w3,w4,w1,w0,w2],[67,69,4,43,73,32,6,3,60,2,1,5,70,0]),([w39,w3,w4,w1,w0,w2],[67,13,17,6,10,7,23,25,68,14,11,4,16,53,72,74,0]),([w3,w4,w1,w0,w2,w169],[68,67,10,4,6,3,5,9,1,33,2,7,16,69,0]),([w3,w4,w1,w0,w18,w2],[70,2,5,6,16,10,1,3,18,75,68,74,67,0])]
noncomputable def s16_G7x3:=[([w13,w3,w4,w1,w0,w2],[2,4,6,9,8,69,16,22,14,7,68,32,72,15,1,67,5,35,74,75,0]),([w3,w4,w1,w0,w2,w55],[69,70,2,8,16,1,6,75,12,25,74,4,67,0]),([w84,w3,w4,w1,w0,w2],[69,9,73,5,4,10,26,1,16,67,3,6,55,75,0]),([w3,w4,w71,w1,w0,w2],[69,4,9,34,8,73,3,16,67,6,1,2,42,77,75,0])]
noncomputable def s16_G7x4:=[([w3,w4,w1,w35,w0,w2],[73,67,8,70,2,1,5,7,69,75,74,0]),([w3,w4,w1,w0,w2,w76],[69,70,2,8,67,4,1,42,6,5,32,68,75,73,0]),([w69,w3,w4,w1,w0,w2],[67,73,13,10,69,2,4,3,61,6,1,5,7,70,0]),([w22,w3,w4,w1,w0,w2],[67,12,7,13,70,8,6,9,5,69,3,4,60,16,11,75,0]),([w11,w3,w4,w1,w0,w2],[4,6,8,12,69,16,14,67,23,68,10,71,2,33,13,11,72,74,91,75,0]),([w7,w3,w4,w1,w0,w2],[69,15,22,68,3,9,1,16,6,71,67,2,53,0]),([w3,w4,w1,w0,w29,w2],[67,13,70,2,7,1,5,6,69,22,40,4,31,3,11,75,0]),([w3,w4,w1,w0,w2,w25],[68,3,2,15,69,6,1,16,18,4,17,7,30,8,5,67,75,0]),([w58,w3,w4,w1,w0,w2],[70,69,49,51,5,16,8,75,1,67,74,0]),([w31,w3,w4,w1,w0,w2],[68,70,2,8,6,1,3,12,16,25,75,74,77,0])]
noncomputable def s16_D7:=(BN (BN (BN (BN (BL s16_G7x0) (BL s16_G7x1)) (BL [])) (BL s16_G7x2)) (BN (BL s16_G7x3) (BL s16_G7x4)))
set_option maxHeartbeats 0 in theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x1 : K true s16_T s16_t 6 s16_D6 s16_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x2 : K true s16_T s16_t 6 s16_D6 s16_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x3 : K true s16_T s16_t 6 s16_D6 s16_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem s16_C7x4 : K true s16_T s16_t 6 s16_D6 s16_G7x4 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LN (LN (LN (LN (LL s16_B s16_W s16_I6 s16_C7x0) (LL s16_B s16_W s16_I6 s16_C7x1)) levelEmpty) (LL s16_B s16_W s16_I6 s16_C7x2)) (LN (LL s16_B s16_W s16_I6 s16_C7x3) (LL s16_B s16_W s16_I6 s16_C7x4)))
noncomputable def s16_G8x0:=[([w3,w4,w1,w0,w2],[2,4,6,8,16,5,14,22,9,13,75,15,1,12,11,0])]
noncomputable def s16_D8:=(BL s16_G8x0)
theorem s16_C8x0 : K true s16_T s16_t 7 s16_D7 s16_G8x0 = true := rfl
theorem s16_I8 : LevelNT true s16_T 8 s16_D8 := (LL s16_B s16_W s16_I7 s16_C8x0)
theorem s16_L : LowN true s16_R s16_T 9 := lowSearchT s16_B s16_I8 48 (rfl)
def s17_T : Nat := 0x2c802c802c802c802c802c802c802c8
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s3_B s3_L rfl,mkSlice (w:=0) s17_B s1_B s1_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s17_t : Tabs := (2,10,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (9,8)) (RL (3,11))) (RL (6,4))) (RN (RL (6,2)) (RL (9,11)))) (RN (RN (RN (RL (3,2)) (RL (6,5))) (RL (9,1))) (RN (RL (9,13)) (RL (6,12))))),RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D2 : BTree StP := BL []
theorem s17_I2 : LevelNT true s17_T 2 s17_D2 := levelEmpty
noncomputable def s17_G3x0:=[([w243,w4,w1,w0],[1,4,3,2,5,8,6]),([w32,w5,w3,w1],[1,4,3,2,8]),([w3,w4,w346,w0],[5,1,3,4,2,8,6]),([w148,w3,w4,w0],[3,4,5,7,1,2]),([w128,w4,w1,w0],[2,4,3,1,10,7])]
noncomputable def s17_D3:=(BL s17_G3x0)
set_option maxHeartbeats 0 in theorem s17_C3x0 : K true s17_T s17_t 2 s17_D2 s17_G3x0 = true := rfl
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := (LL s17_B s17_W s17_I2 s17_C3x0)
noncomputable def s17_G4x0:=[([w3,w4,w1,w0,w18],[1,4,3,2,8,7,9,5,6,11,12,0]),([w5,w3,w4,w1,w0],[2,4,3,1,7,6,5,9,0]),([w3,w10,w4,w1,w0],[1,4,3,2,5,7,9,8,6,11,12,0]),([w32,w3,w4,w1,w0],[1,3,4,2,5,9,6,7,0])]
noncomputable def s17_D4:=(BL s17_G4x0)
set_option maxHeartbeats 0 in theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
noncomputable def s17_G5x0:=[([w3,w4,w1,w0],[1,5,7,3,4,6,11,12,2,9,0])]
noncomputable def s17_D5:=(BL s17_G5x0)
theorem s17_C5x0 : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_C5x0)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 5 (rfl)
def s18_T : Nat := 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := []
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  intro s hs; cases hs
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s18_t : Tabs := (0,9,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (3,5))) (RN (RL (4,5)) (RL (4,6)))) (RN (RN (RL (4,0)) (RL (3,6))) (RN (RL (2,0)) (RL (1,5))))),RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D0 : BTree StP := BL []
theorem s18_I0 : LevelNT true s18_T 0 s18_D0 := levelEmpty
noncomputable def s18_G1x0:=[([w46,w1],[1,3])]
noncomputable def s18_D1:=(BL s18_G1x0)
theorem s18_C1x0 : K true s18_T s18_t 0 s18_D0 s18_G1x0 = true := rfl
theorem s18_I1 : LevelNT true s18_T 1 s18_D1 := (LL s18_B s18_W s18_I0 s18_C1x0)
noncomputable def s18_G2x0:=[([w46,w1],[1,3,2,5]),([w4,w46,w1],[2,6,4]),([w3,w46,w1],[2,5,1]),([w60,w4,w1],[6,2,1,3,0]),([w152,w3,w1],[4,7,1,3,0])]
noncomputable def s18_D2:=(BL s18_G2x0)
set_option maxHeartbeats 0 in theorem s18_C2x0 : K true s18_T s18_t 1 s18_D1 s18_G2x0 = true := rfl
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := (LL s18_B s18_W s18_I1 s18_C2x0)
noncomputable def s18_G3x0:=[([w3,w4,w1],[1,4,2,3,7,8,9,0])]
noncomputable def s18_D3:=(BL s18_G3x0)
theorem s18_C3x0 : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := rfl
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_C3x0)
theorem s18_L : LowN true s18_R s18_T 4 := lowSearchT s18_B s18_I3 63 (rfl)
def s19_T : Nat := 0x3a803a803a803a803a803a803a803a8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s19_B s18_B s18_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s19_t : Tabs := (1,0,s19_C.map (mkCut true s19_Z),RE,RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s19_D4:=(BL s19_G4x0)
theorem s19_C4x0 : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_C4x0)
theorem s19_L : LowN true s19_R s19_T 5 := lowSearchT s19_B s19_I4 5 (rfl)
def s20_T : Nat := 0xac00ac00ac00ac00ac00ac00ac00ac0
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s20_B s2_B s2_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s20_t : Tabs := (1,0,s20_C.map (mkCut true s20_Z),RE,RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D3 : BTree StP := BL []
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := levelEmpty
noncomputable def s20_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s20_D4:=(BL s20_G4x0)
theorem s20_C4x0 : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_C4x0)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 5 (rfl)
def s21_T : Nat := 0x6060606060606060606060606060606
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  intro s hs; cases hs
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,7,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RL (1,0)) (RL (1,4))) (RN (RL (2,6)) (RL (1,3)))) (RN (RN (RL (2,3)) (RL (1,5))) (RL (2,0)))),RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D0 : BTree StP := BL []
theorem s21_I0 : LevelNT true s21_T 0 s21_D0 := levelEmpty
noncomputable def s21_G1x0:=[([w22,w38],[1,2]),([w20,w35],[1,2])]
noncomputable def s21_D1:=(BL s21_G1x0)
theorem s21_C1x0 : K true s21_T s21_t 0 s21_D0 s21_G1x0 = true := rfl
theorem s21_I1 : LevelNT true s21_T 1 s21_D1 := (LL s21_B s21_W s21_I0 s21_C1x0)
noncomputable def s21_G2x0:=[([w22,w4,w1],[4,1,2,5,3,0]),([w4,w1,w20],[4,5,2,1,3,0]),([w3,w1,w35],[1,2,3,6,0]),([w38,w3,w1],[1,2,3,5,0])]
noncomputable def s21_D2:=(BL s21_G2x0)
set_option maxHeartbeats 0 in theorem s21_C2x0 : K true s21_T s21_t 1 s21_D1 s21_G2x0 = true := rfl
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := (LL s21_B s21_W s21_I1 s21_C2x0)
noncomputable def s21_G3x0:=[([w3,w4,w1],[1,4,3,6,2,7,0])]
noncomputable def s21_D3:=(BL s21_G3x0)
theorem s21_C3x0 : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_C3x0)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 63 (rfl)
def s22_T : Nat := 0x1a001a001a001a001a001a001a001a
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,2,3])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s21_B s21_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0x2fc02fc02fc02fc02fc02fc02fc02fc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s23_B s18_B s18_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s23_t : Tabs := (1,0,s23_C.map (mkCut true s23_Z),RE,RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
theorem s23_L : LowN true s23_R s23_T 5 := lowSearchT s23_B s23_I4 5 (rfl)
def s24_T : Nat := 0x280028002800280028002800280028
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s24_B s21_B s21_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D3 : BTree StP := BL []
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := levelEmpty
noncomputable def s24_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s24_D4:=(BL s24_G4x0)
theorem s24_C4x0 : K true s24_T s24_t 3 s24_D3 s24_G4x0 = true := rfl
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := (LL s24_B s24_W s24_I3 s24_C4x0)
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchT s24_B s24_I4 5 (rfl)
def s25_T : Nat := 0x1accc0001accc0001accc0001accc0
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,2,10),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,7,[0,1,2,4]),(0x55555555555555555555555555555555,6,[2,1,3,4]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4]),(0x33333333333333333333333333333333,5,[4,0,2,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,5,[1,0,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,4,[0,3,4]),(0x33330000333300003333000033330000,4,[0,2,3]),(0x88888888888888888888888888888888,4,[2,3,4]),(0x50505050505050505050505050505050,4,[1,3,4]),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,4,[1,4,3]),(0x330033003300330033003300330033,4,[4,0,2]),(0xff000000ff000000ff000000ff0000,4,[0,1,2])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s4_B s4_L rfl,mkSlice (w:=0) s25_B s17_B s17_L rfl,mkSlice (w:=1) s25_B s19_B s19_L rfl,mkSlice (w:=0) s25_B s20_B s20_L rfl,mkSlice (w:=16) s25_B s22_B s22_L rfl,mkSlice (w:=2) s25_B s23_B s23_L rfl,mkSlice (w:=0) s25_B s24_B s24_L rfl,mkSlice (w:=4) s25_B s14_B s14_L rfl,mkSlice (w:=2) s25_B s2_B s2_L rfl,mkSlice (w:=16) s25_B s21_B s21_L rfl,mkSlice (w:=3) s25_B s18_B s18_L rfl,mkSlice (w:=4) s25_B s3_B s3_L rfl,mkSlice (w:=1) s25_B s2_B s2_L rfl,mkSlice (w:=0) s25_B s1_B s1_L rfl,mkSlice (w:=16) s25_B s3_B s3_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (0,[(3,0,3),(3,2,3)]))) (RL (1,[(0,1,3)]))) (RN (RN (RL (12,[])) (RL (0,[(1,0,2)]))) (RL (0,[(1,1,2),(0,4,3)])))) (RN (RN (RN (RL (7,[])) (RL (0,[(0,0,3)]))) (RL (0,[(3,1,3)]))) (RN (RN (RL (2,[])) (RL (0,[(2,1,3),(1,0,1)]))) (RL (0,[(1,1,3),(2,4,0)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,2,3),(0,0,3)]))) (RL (1,[(2,1,3)]))) (RN (RN (RL (5,[])) (RL (0,[(1,0,1),(0,4,3)]))) (RL (0,[(3,1,2),(3,4,3)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(1,0,2),(0,4,3)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (13,[])) (RL (2,[(2,0,3)]))) (RL (0,[(1,1,3),(0,4,2)])))))) (RN (RN (RN (RN (RN (RL (10,[])) (RL (0,[(1,0,3)]))) (RL (4,[(1,0,1)]))) (RN (RN (RL (6,[])) (RL (0,[(3,0,1)]))) (RL (0,[(3,1,2)])))) (RN (RN (RN (RL (11,[])) (RL (0,[(3,0,2)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (0,[])) (RL (3,[(2,1,3)]))) (RL (0,[(3,2,3),(1,4,1)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,3),(3,1,2)]))) (RL (0,[(0,1,2),(1,4,0)]))) (RN (RN (RL (14,[])) (RL (0,[(1,0,1)]))) (RL (0,[(1,1,3)])))) (RN (RN (RN (RL (4,[])) (RL (1,[(0,0,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(0,2,3)])))))))
def s25_t : Tabs := (47,30,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RL (10,2)) (RL (19,18))) (RN (RL (20,16)) (RL (19,1)))) (RN (RN (RL (6,4)) (RL (20,0))) (RN (RL (20,21)) (RL (19,23))))) (RN (RN (RN (RL (20,4)) (RL (20,18))) (RN (RL (17,21)) (RL (7,3)))) (RN (RN (RL (6,2)) (RL (6,0))) (RL (6,3))))) (RN (RN (RN (RN (RL (20,28)) (RL (7,5))) (RN (RL (20,22)) (RL (17,5)))) (RN (RN (RL (17,1)) (RL (6,5))) (RN (RL (6,22)) (RL (19,27))))) (RN (RN (RN (RL (11,9)) (RL (7,23))) (RN (RL (17,16)) (RL (10,8)))) (RN (RN (RL (17,25)) (RL (17,3))) (RL (10,26)))))),RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D5 : BTree StP := BL []
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := levelEmpty
noncomputable def s25_G6x0:=[([w154,w4,w1,w0,w2],[42,32,2,22,1,37,15,33,40,41]),([w3,w4,w1,w99,w2],[31,39,5,11,16,42,9,21,44,33]),([w3,w298,w1,w0,w2],[36,45,8,4,12,6,1,31,35,41]),([w3,w4,w333,w0,w2],[31,32,1,37,14,2,4,61,41,33,38]),([w269,w4,w1,w0,w2],[31,34,7,1,43,59,2,18,33,38]),([w3,w322,w1,w0,w2],[34,36,4,60,32,1,2,3,35,40])]
noncomputable def s25_G6x1:=[([w57,w39,w4,w1,w0,w2],[31,1,36,4,63,39,34,8,2,38,32]),([w270,w4,w1,w0,w2],[36,31,1,6,32,42,43,35,33]),([w47,w3,w46,w1,w0,w2],[9,2,77,1,3,48,18,4,75,6,17,5,10,49,40,41,76]),([w3,w4,w1,w365,w2],[34,45,31,39,3,1,11,9,19,44]),([w3,w4,w321,w1,w0,w2],[31,1,32,3,13,57,12,2,8,41,37]),([w11,w4,w71,w1,w0,w2],[31,1,36,4,10,65,15,2,34,35,8,6]),([w288,w4,w1,w0,w2],[42,32,2,39,1,40,15,33,37,35]),([w4,w191,w1,w0,w2],[32,31,1,3,50,2,37,33]),([w58,w11,w4,w1,w0,w2],[36,8,32,3,13,31,15,2,66,1,37])]
noncomputable def s25_G6x2:=[([w47,w58,w3,w1,w0,w2],[31,1,32,2,13,3,34,45,5,36]),([w3,w4,w52,w1,w0,w2],[34,2,3,43,5,9,73,47,11,8,7,1,48]),([w3,w4,w1,w96,w0,w2],[31,1,32,2,36,6,55,34,35]),([w231,w3,w4,w0,w2],[34,31,36,3,32,16,33]),([w3,w4,w1,w137,w0,w2],[32,2,11,1,70,4,10,69,35]),([w120,w3,w4,w1,w2],[42,34,4,14,32,9,31,33,44,35])]
noncomputable def s25_D6:=(BN (BN (BL s25_G6x0) (BL s25_G6x1)) (BL s25_G6x2))
set_option maxHeartbeats 0 in theorem s25_C6x0 : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s25_C6x1 : K true s25_T s25_t 5 s25_D5 s25_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s25_C6x2 : K true s25_T s25_t 5 s25_D5 s25_G6x2 = true := rfl
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LN (LN (LL s25_B s25_W s25_I5 s25_C6x0) (LL s25_B s25_W s25_I5 s25_C6x1)) (LL s25_B s25_W s25_I5 s25_C6x2))
noncomputable def s25_G7x0:=[([w3,w4,w1,w20,w0,w2],[32,2,16,4,1,35,10,71,28,33,11,27,37,38,0]),([w37,w3,w4,w1,w0,w2],[42,34,5,2,39,16,7,11,9,21,6,33,44,35,0]),([w57,w3,w4,w1,w0,w2],[36,8,4,12,52,20,7,3,1,31,34,35,21,38,0]),([w3,w4,w46,w1,w0,w2],[34,2,3,43,9,74,7,1,33,18,12,38,0]),([w152,w3,w4,w1,w0,w2],[31,7,1,43,14,72,18,2,33,4,34,40,35])]
noncomputable def s25_G7x1:=[([w38,w3,w4,w1,w0,w2],[34,45,36,8,6,1,23,35,31,37,41]),([w47,w3,w4,w1,w0,w2],[42,7,40,1,17,8,13,3,6,10,32,2,5,49,25,33,35,37,0]),([w39,w4,w1,w0,w2],[22,9,2,1,15,46,10,39,17,20,31,6,33,32,35,0]),([w91,w3,w4,w1,w0,w2],[36,32,2,1,68,37,5,10,43,33,35]),([w39,w3,w4,w1,w0,w2],[39,10,2,32,9,46,33,5,7,1,38]),([w3,w70,w4,w1,w0,w2],[34,31,53,3,39,2,14,11,9,19,1,33,36,41,0]),([w3,w27,w4,w1,w0,w2],[31,17,29,30,45,2,3,6,18,9,13,34,5,4,24,1,32,47,38,35]),([w3,w4,w1,w0,w2,w169],[31,1,7,32,64,5,2,6,33,43,36,46,37])]
noncomputable def s25_G7x2:=[([w3,w4,w1,w35,w0,w2],[34,36,6,8,12,54,1,32,19,5,10,35,37,40,38,0]),([w11,w4,w1,w0,w2],[11,8,4,67,15,33,10,16,3,17,31,1,2,12,6,36,35,46,0]),([w3,w4,w1,w0,w2,w55],[31,34,32,2,14,58,9,24,5,1,33,38,40,0]),([w3,w4,w1,w0,w2,w76],[31,36,4,1,12,42,8,20,26,7,35,33,37,0]),([w3,w4,w71,w1,w0,w2],[34,13,2,39,10,62,16,5,7,26,1,31,36,0]),([w58,w3,w4,w1,w0,w2],[32,2,3,37,13,56,4,1,23,31,7,41,35,0]),([w31,w3,w4,w1,w0,w2],[31,34,32,2,14,9,51,5,25,1,38,40])]
noncomputable def s25_D7:=(BN (BN (BL s25_G7x0) (BL s25_G7x1)) (BL s25_G7x2))
set_option maxHeartbeats 0 in theorem s25_C7x0 : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s25_C7x1 : K true s25_T s25_t 6 s25_D6 s25_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem s25_C7x2 : K true s25_T s25_t 6 s25_D6 s25_G7x2 = true := rfl
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LN (LN (LL s25_B s25_W s25_I6 s25_C7x0) (LL s25_B s25_W s25_I6 s25_C7x1)) (LL s25_B s25_W s25_I6 s25_C7x2))
noncomputable def s25_G8x0:=[([w3,w4,w1,w0,w2],[12,5,11,8,3,44,7,4,6,1,10,33,17,13,2,14,0])]
noncomputable def s25_D8:=(BL s25_G8x0)
theorem s25_C8x0 : K true s25_T s25_t 7 s25_D7 s25_G8x0 = true := rfl
theorem s25_I8 : LevelNT true s25_T 8 s25_D8 := (LL s25_B s25_W s25_I7 s25_C8x0)
theorem s25_L : LowN true s25_R s25_T 9 := lowSearchT s25_B s25_I8 48 (rfl)
def s26_T : Nat := 0x35a035a035a035a035a035a035a035a
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,4,[0,2,3]),(0x33333333333333333333333333333333,4,[0,3,2]),(0x55555555555555555555555555555555,4,[2,1,3]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,3,1])]
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s26_B s21_B s21_L rfl,mkSlice (w:=0) s26_B s18_B s18_L rfl,mkSlice (w:=0) s26_B s3_B s3_L rfl,mkSlice (w:=0) s26_B s10_B s10_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (3,[]))) (RN (RL (0,[])) (RL (0,[(1,0,2),(1,1,2)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,2)]))) (RN (RL (1,[])) (RL (0,[(1,1,2)])))))
def s26_t : Tabs := (8,14,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RL (8,10)) (RL (8,5))) (RN (RL (3,10)) (RL (9,12)))) (RN (RN (RL (4,0)) (RL (1,2))) (RL (4,2)))) (RN (RN (RN (RL (4,5)) (RL (8,0))) (RN (RL (4,12)) (RL (6,14)))) (RN (RN (RL (1,0)) (RL (3,2))) (RL (8,12))))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w4,w1,w14,w29],[1,4,2,21,9,3,16]),([w9,w4,w1,w14],[1,3,4,5,9,10,7,12,2,16]),([w292,w4,w1,w0],[2,1,3,6,5,7,17,15])]
noncomputable def s26_D3:=(BL s26_G3x0)
set_option maxHeartbeats 0 in theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
noncomputable def s26_G4x0:=[([w3,w4,w1,w0,w29],[4,1,2,6,8,22,3,19,18,0]),([w4,w1,w0,w14],[1,3,13,20,4,5,2,16,15,0]),([w9,w3,w4,w1,w0],[4,1,6,3,8,11,2,7,14,19,15,18,17,0])]
noncomputable def s26_D4:=(BL s26_G4x0)
set_option maxHeartbeats 0 in theorem s26_C4x0 : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := rfl
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_C4x0)
noncomputable def s26_G5x0:=[([w3,w4,w1,w0],[4,17,3,10,15,8,1,2,6,5,18,19,0])]
noncomputable def s26_D5:=(BL s26_G5x0)
theorem s26_C5x0 : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := rfl
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_C5x0)
theorem s26_L : LowN true s26_R s26_T 6 := lowSearchT s26_B s26_I5 5 (rfl)
def s27_T : Nat := 0x2560256025602560256025602560256
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s27_B s3_B s3_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s27_t : Tabs := (1,0,s27_C.map (mkCut true s27_Z),RE,RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D3 : BTree StP := BL []
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := levelEmpty
noncomputable def s27_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s27_D4:=(BL s27_G4x0)
theorem s27_C4x0 : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := rfl
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LL s27_B s27_W s27_I3 s27_C4x0)
theorem s27_L : LowN true s27_R s27_T 5 := lowSearchT s27_B s27_I4 5 (rfl)
def s28_T : Nat := 0x2eee0e002eee0e002eee0e002eee0e
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,5,21)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,6,[0,3,1,4])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s28_B s17_B s17_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s28_t : Tabs := (1,0,s28_C.map (mkCut true s28_Z),RE,RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D5 : BTree StP := BL []
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := levelEmpty
noncomputable def s28_G6x0:=[([w3,w4,w1,w0,w2],[1])]
noncomputable def s28_D6:=(BL s28_G6x0)
theorem s28_C6x0 : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LL s28_B s28_W s28_I5 s28_C6x0)
theorem s28_L : LowN true s28_R s28_T 7 := lowSearchT s28_B s28_I6 48 (rfl)
def s29_T : Nat := 0x1efe1efe1efe1efe1efe1efe1efe1efe
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s5_B s5_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D3 : BTree StP := BL []
theorem s29_I3 : LevelNT true s29_T 3 s29_D3 := levelEmpty
noncomputable def s29_G4x0:=[([w3,w4,w1,w0],[1])]
noncomputable def s29_D4:=(BL s29_G4x0)
theorem s29_C4x0 : K true s29_T s29_t 3 s29_D3 s29_G4x0 = true := rfl
theorem s29_I4 : LevelNT true s29_T 4 s29_D4 := (LL s29_B s29_W s29_I3 s29_C4x0)
theorem s29_L : LowN true s29_R s29_T 5 := lowSearchT s29_B s29_I4 5 (rfl)
def s30_T : Nat := 0x285f7c00285f7c00285f7c00285f7c
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x33333333333333333333333333333333,6,[2,0,4,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,6,[1,4,2,3]),(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,4,1,2]),(0xffff0000ffff0000ffff0000ffff,5,[1,3,2,0]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s13_B s13_L rfl,mkSlice (w:=1) s30_B s26_B s26_L rfl,mkSlice (w:=0) s30_B s6_B s6_L rfl,mkSlice (w:=0) s30_B s29_B s29_L rfl,mkSlice (w:=16) s30_B s24_B s24_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s30_t : Tabs := (5,12,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RL (12,13)) (RL (2,18))) (RL (5,7))) (RN (RN (RL (19,18)) (RL (4,20))) (RL (5,13)))) (RN (RN (RN (RL (2,0)) (RL (21,17))) (RL (19,25))) (RN (RN (RL (4,0)) (RL (8,16))) (RL (8,0))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D6 : BTree StP := BL []
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := levelEmpty
noncomputable def s30_G7x0:=[([w3,w4,w1,w0,w2],[1,3,2,4,7,9,13,15,10,14,5,8,11,17,6,12,16])]
noncomputable def s30_D7:=(BL s30_G7x0)
theorem s30_C7x0 : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_C7x0)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 48 (rfl)
def s31_T : Nat := 0x34466000344660003446600034466
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,6,[0,2,1,4])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s31_B s26_B s26_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D5 : BTree StP := BL []
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := levelEmpty
noncomputable def s31_G6x0:=[([w3,w4,w1,w0,w2],[1])]
noncomputable def s31_D6:=(BL s31_G6x0)
theorem s31_C6x0 : K true s31_T s31_t 5 s31_D5 s31_G6x0 = true := rfl
theorem s31_I6 : LevelNT true s31_T 6 s31_D6 := (LL s31_B s31_W s31_I5 s31_C6x0)
theorem s31_L : LowN true s31_R s31_T 7 := lowSearchT s31_B s31_I6 48 (rfl)
def s32_T : Nat := 0xafff2000afff2000afff2000afff2
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,3,19)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
def s32_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,5,[0,1,3,4])]
theorem s32_Y : ∀ s ∈ s32_Z, SliceN true s32_R s32_T s := by
  unfold s32_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s32_B s8_B s8_L rfl,by simp⟩
def s32_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s32_t : Tabs := (1,0,s32_C.map (mkCut true s32_Z),RE,RE)
theorem s32_W : TabsP true s32_R s32_T s32_t := ⟨cutsGoodT s32_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s32_D4 : BTree StP := BL []
theorem s32_I4 : LevelNT true s32_T 4 s32_D4 := levelEmpty
noncomputable def s32_G5x0:=[([w3,w4,w1,w0,w2],[1])]
noncomputable def s32_D5:=(BL s32_G5x0)
theorem s32_C5x0 : K true s32_T s32_t 4 s32_D4 s32_G5x0 = true := rfl
theorem s32_I5 : LevelNT true s32_T 5 s32_D5 := (LL s32_B s32_W s32_I4 s32_C5x0)
theorem s32_L : LowN true s32_R s32_T 6 := lowSearchT s32_B s32_I5 48 (rfl)
def s33_T : Nat := 0xa8a8fffca8a8fffca8a8fffca8a8fffc
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
def s33_Z : List SliceD := [(0x33333333333333333333333333333333,4,[2,0,3,4])]
theorem s33_Y : ∀ s ∈ s33_Z, SliceN true s33_R s33_T s := by
  unfold s33_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s33_B s11_B s11_L rfl,by simp⟩
def s33_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s33_t : Tabs := (1,0,s33_C.map (mkCut true s33_Z),RE,RE)
theorem s33_W : TabsP true s33_R s33_T s33_t := ⟨cutsGoodT s33_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s33_D3 : BTree StP := BL []
theorem s33_I3 : LevelNT true s33_T 3 s33_D3 := levelEmpty
noncomputable def s33_G4x0:=[([w3,w4,w1,w0,w2],[1])]
noncomputable def s33_D4:=(BL s33_G4x0)
theorem s33_C4x0 : K true s33_T s33_t 3 s33_D3 s33_G4x0 = true := rfl
theorem s33_I4 : LevelNT true s33_T 4 s33_D4 := (LL s33_B s33_W s33_I3 s33_C4x0)
theorem s33_L : LowN true s33_R s33_T 5 := lowSearchT s33_B s33_I4 48 (rfl)
def s34_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
def s34_Z : List SliceD := []
theorem s34_Y : ∀ s ∈ s34_Z, SliceN true s34_R s34_T s := by
  intro s hs; cases hs
def s34_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s34_t : Tabs := (0,7,s34_C.map (mkCut true s34_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s34_W : TabsP true s34_R s34_T s34_t := ⟨cutsGoodT s34_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s34_D2 : BTree StP := BL []
theorem s34_I2 : LevelNT true s34_T 2 s34_D2 := levelEmpty
noncomputable def s34_G3x0:=[([w3,w4,w1,w0],[1,3,4,6,7,5,2])]
noncomputable def s34_D3:=(BL s34_G3x0)
theorem s34_C3x0 : K true s34_T s34_t 2 s34_D2 s34_G3x0 = true := rfl
theorem s34_I3 : LevelNT true s34_T 3 s34_D3 := (LL s34_B s34_W s34_I2 s34_C3x0)
theorem s34_L : LowN true s34_R s34_T 4 := lowSearchT s34_B s34_I3 5 (rfl)
def stop_T : Nat := 0x55556474025f207c55556474025f207c
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x33333333333333333333333333333333,9,[3,2,5,4,0]),(0xffff0000ffff0000ffff0000ffff,9,[2,5,3,1,0]),(0xff00ff00ff00ff00ff00ff00ff00ff00,9,[2,5,4,1,0]),(0xaaaaaaaa00000000aaaaaaaa,6,[4,3,2,1]),(0xaa00aa00aa00aa00aa00aa00aa00aa,5,[2,1,4,5]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,7,[4,1,3,5,0]),(0xf000f000f000f000f000f000f000f00,6,[4,5,1,0]),(0xffffffff00000000ffffffff,8,[0,4,2,1,3]),(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[4,2,3,5,1]),(0xffffffff00000000ffffffff00000000,6,[2,3,1,4,0]),(0x55555555555555555555555555555555,5,[5,1,4,2,3]),(0xf000f00000000000f000f00000000000,4,[1,4,0]),(0xaa00aa0000000000aa00aa00,4,[2,4,1]),(0xf0f0f0f000000000f0f0f0f,4,[4,0,1,3])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=0) stop_B s16_B s16_L rfl,mkSlice (w:=8) stop_B s25_B s25_L rfl,mkSlice (w:=1) stop_B s26_B s26_L rfl,mkSlice (w:=1) stop_B s27_B s27_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=8) stop_B s17_B s17_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,mkSlice (w:=1) stop_B s31_B s31_L rfl,mkSlice (w:=32) stop_B s32_B s32_L rfl,mkSlice (w:=0) stop_B s33_B s33_L rfl,mkSlice (w:=44) stop_B s18_B s18_L rfl,mkSlice (w:=9) stop_B s21_B s21_L rfl,mkSlice (w:=0) stop_B s34_B s34_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (4,[]))) (RN (RL (0,[(0,1,4),(1,5,2)])) (RL (0,[(1,1,4)])))) (RN (RN (RL (3,[(2,1,2)])) (RL (0,[(0,1,4),(3,5,0)]))) (RN (RL (0,[])) (RL (1,[(3,0,4),(1,5,1)]))))) (RN (RN (RN (RL (6,[])) (RL (1,[(2,0,1)]))) (RN (RL (1,[(1,1,4),(1,0,1)])) (RL (1,[])))) (RN (RN (RL (0,[(1,1,2),(0,5,4)])) (RL (2,[(0,0,4),(1,5,1),(0,4,6)]))) (RN (RL (0,[(1,1,2)])) (RL (1,[(2,0,4)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,0,1),(3,5,4)]))) (RN (RL (0,[(1,2,4),(1,1,2)])) (RL (1,[(1,1,4)])))) (RN (RN (RL (1,[(1,0,1),(0,5,4),(2,2,6)])) (RL (1,[(0,0,4)]))) (RN (RL (2,[(3,1,4)])) (RL (1,[(1,0,1),(3,5,4)]))))) (RN (RN (RN (RL (9,[])) (RL (2,[(1,0,4)]))) (RN (RL (1,[(1,1,4),(2,5,0)])) (RL (0,[(3,1,4),(1,5,2)])))) (RN (RN (RL (1,[(1,0,1),(0,5,4)])) (RL (1,[(0,0,4),(1,5,1),(0,4,6),(2,2,7)]))) (RL (1,[(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (0,[(2,1,2)]))) (RN (RL (2,[])) (RL (1,[(1,0,4)])))) (RN (RN (RL (0,[(1,1,2),(0,5,4),(2,0,6)])) (RL (1,[(0,0,4),(3,5,2)]))) (RN (RL (0,[(3,2,4)])) (RL (0,[(3,2,4),(2,5,1)]))))) (RN (RN (RN (RL (8,[])) (RL (12,[]))) (RN (RL (0,[(1,2,4),(2,5,1)])) (RL (1,[(3,0,4)])))) (RN (RN (RL (4,[(1,0,3)])) (RL (0,[(0,1,4),(1,5,2),(0,4,6),(2,0,7)]))) (RN (RL (2,[(1,0,1)])) (RL (0,[(1,2,4)])))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(2,1,2),(3,5,4)]))) (RN (RL (13,[])) (RL (2,[(3,0,4)])))) (RN (RN (RL (10,[])) (RL (0,[(0,1,4),(1,5,2),(0,4,6)]))) (RN (RL (1,[(3,1,4)])) (RL (0,[(2,1,4)]))))) (RN (RN (RN (RL (0,[(3,1,4)])) (RL (0,[(0,1,4)]))) (RN (RL (2,[(1,1,4)])) (RL (2,[(3,0,4),(1,5,1)])))) (RN (RN (RL (1,[(0,0,4),(1,5,1)])) (RL (1,[(0,0,4),(1,5,1),(0,4,6)]))) (RL (2,[(1,0,1),(0,5,4)])))))))
def stop_t : Tabs := (62,37,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RL (25,27)) (RL (13,9))) (RL (3,35))) (RN (RL (4,0)) (RL (19,15)))) (RN (RN (RN (RL (2,10)) (RL (16,8))) (RL (16,24))) (RN (RL (46,14)) (RL (4,12))))) (RN (RN (RN (RN (RL (2,0)) (RL (38,15))) (RL (6,7))) (RN (RL (25,24)) (RL (3,1)))) (RN (RN (RL (16,0)) (RL (4,1))) (RN (RL (13,12)) (RL (60,44)))))) (RN (RN (RN (RN (RN (RL (36,44)) (RL (3,7))) (RL (3,11))) (RN (RL (25,9)) (RL (5,1)))) (RN (RN (RL (5,21)) (RL (34,32))) (RN (RL (36,32)) (RL (25,57))))) (RN (RN (RN (RN (RL (5,7)) (RL (4,32))) (RL (48,32))) (RN (RL (34,35)) (RL (5,0)))) (RN (RN (RL (42,10)) (RL (42,11))) (RN (RL (16,32)) (RL (46,44))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D5 : BTree StP := BL []
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := levelEmpty
noncomputable def stop_G6x0:=[([w126,w3,w4,w1,w2,w142],[51,3,10,13,9,21,12,4,6,11,1,2,83,84,35])]
noncomputable def stop_D6:=(BL stop_G6x0)
theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LL stop_B stop_W stop_I5 stop_C6x0)
noncomputable def stop_G7x0:=[([w126,w3,w4,w1,w2,w26],[70,8,47,48,5,11,34,10,19,39,1,2,25,14,13,16]),([w126,w129,w3,w4,w1,w2,w26],[46,3,7,2,8,4,6,47,48,11,1,39,10,24,16,49,75,51,0]),([w129,w3,w4,w1,w0,w2,w142],[3,5,6,9,38,10,4,2,49,1,85,81,82,12,0]),([w126,w3,w4,w1,w2,w26,w143],[39,3,7,46,1,11,21,5,14,10,19,47,48,8])]
noncomputable def stop_D7:=(BL stop_G7x0)
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LL stop_B stop_W stop_I6 stop_C7x0)
noncomputable def stop_G8x0:=[([w233,w3,w4,w1,w0,w2,w26],[39,27,10,5,43,13,59,17,60,18,9,7,3,1,2,40]),([w129,w3,w4,w1,w0,w2,w26,w143],[39,57,4,6,2,38,11,1,50,52,3,8,44,0]),([w274,w3,w4,w1,w2,w26],[42,19,4,7,17,78,26,79,5,8,14,10,2,12,22,20,46,1,25]),([w287,w3,w4,w1,w0,w2,w26],[38,42,73,72,5,17,7,8,3,1,18,10,2,15,4,6,36,16]),([w3,w4,w1,w0,w2,w206,w143],[39,3,7,38,5,56,2,58,13,12,24,1,40,41]),([w3,w4,w1,w0,w2,w26,w375],[38,2,92,94,5,44,7,93,3,15,12,4,6,1,8]),([w3,w4,w1,w0,w2,w142],[42,4,6,12,11,54,9,53,5,3,7,2,38,8,23,1,44,41,0]),([w3,w4,w1,w0,w2,w26,w142],[38,42,44,3,9,11,6,53,5,54,4,1,2,10]),([w207,w3,w4,w1,w0,w2,w26],[39,27,38,2,7,96,18,15,95,11,10,17,3,9,1,44]),([w129,w3,w4,w1,w0,w2,w26],[38,2,50,52,69,8,3,6,4,10,11,5,9,39,24,1,16,40,0])]
noncomputable def stop_D8:=(BL stop_G8x0)
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LL stop_B stop_W stop_I7 stop_C8x0)
noncomputable def stop_G9x0:=[([w69,w3,w4,w1,w0,w2,w26],[42,4,6,12,77,80,5,9,11,8,2,20,38,22,14,15,23,1,43,45,55,41,0]),([w22,w3,w4,w1,w0,w2,w26],[3,89,7,17,45,91,13,38,2,18,15,1,14,39,10,40,28,4,6,16,0]),([w208,w3,w4,w1,w0,w2,w26],[38,2,3,9,7,64,63,8,65,12,4,6,13,5,1,16,41,40,43,39,0]),([w91,w3,w4,w1,w0,w2,w26],[42,38,32,31,2,13,97,21,98,15,9,28,3,1,43]),([w3,w4,w1,w20,w0,w2,w26],[38,3,7,5,8,86,76,87,13,15,2,4,6,23,1,9,16,40,43,45]),([w3,w4,w1,w0,w2,w26,w206],[43,3,7,9,5,39,17,2,30,88,99,12,14,33,41,4,1,6,37,8,61,40,0]),([w209,w3,w4,w1,w0,w2,w26],[42,4,6,19,17,71,41,29,74,14,7,8,40,13,3,38,1,16,0]),([w3,w4,w1,w0,w2,w26,w143],[15,3,5,7,39,2,14,13,68,12,66,38,11,67,40,4,6,1,20,41,0])]
noncomputable def stop_D9:=(BL stop_G9x0)
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_C9x0)
noncomputable def stop_G10x0:=[([w3,w4,w1,w0,w2,w26],[15,3,9,55,7,17,12,90,62,13,6,5,4,26,2,14,20,41,18,1,22,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (6148931315663052924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 113427762306854497748732976081380778108
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = false := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  have heq : graphF = graph := by decide +kernel
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using heq
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨4, by omega⟩ ⟨12, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨12, by omega⟩ ⟨13, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨13, by omega⟩ ⟨15, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨4, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨12, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨13, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨15, by omega⟩ graphF = false := by decide +kernel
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

def tableWitness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127846__k13

theorem PEqualNP.Outside.V_meta_127846__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148931315663052924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148931315663052924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127846__k13.Main.upper, PEqualNP.Outside.V_meta_127846__k13.LB.lower⟩

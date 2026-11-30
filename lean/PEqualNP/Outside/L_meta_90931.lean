import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90931

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec
      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
      true (knownClosesTopF bounds st))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hkt : knownClosesTopF bounds st = false := by
    cases h : knownClosesTopF bounds st
    · rfl
    · have hk1 := knownClosesTopF_imp hgoals h
      have hk0 := knownCloses_sound hknown hsub nd hk hlive
      rw [hk0] at hk1; exact Bool.noConfusion hk1
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hkt, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
          have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
          obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
          obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
          have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
          have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
              ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                  (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
            by_cases hlt : ia0 < ib0
            · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                by simp only [hlt, ite_true]; exact hea0,
                by simp only [hlt, ite_true]; exact heb0,
                by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
            · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
              have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                  dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
              exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                by simp only [hlt, ite_false]; exact heb0,
                by simp only [hlt, ite_false]; exact hea0,
                by rw [hea0, heb0, hopEq],
                by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x202020202020202
def s_0 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_0 : Nat := 0x200020202
def ep_0 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x202020202020202 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x202020202020202 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0x404040404040404
def s_1 : List Nat := [0x4000400040004, 0x40400000404, 0x4040404]
def g_1 : Nat := 0x400040404
def ep_1 : Nat := 0x4040000000004000004000000000400040000000000000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x404040404040404 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x404040404040404 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0x44004400440044
def s_2 : List Nat := [0x4000400040004, 0x4400000044, 0x440044]
def g_2 : Nat := 0x400040044
def ep_2 : Nat := 0x4004000000004000000400000000000000000000000040004000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x44004400440044 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x44004400440044 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0x444400004444
def s_3 : List Nat := [0x40400000404, 0x4400000044, 0x4444]
def g_3 : Nat := 0x400000444
def ep_3 : Nat := 0x44000000000000000000000000400000040000000040000040000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x444400004444 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x444400004444 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xf0000000f00
def s_4 : List Nat := [0x50000000500, 0x30000000300, 0xf00]
def g_4 : Nat := 0x10000000700
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000000000000000100000002000000010000000400
theorem epk_4 : ep_4 = edgePack 0xf0000000f00 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0000000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xf0000000f0000
def s_5 : List Nat := [0x5000000050000, 0x3000000030000, 0xf0000]
def g_5 : Nat := 0x1000000070000
def ep_5 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040000
theorem epk_5 : ep_5 = edgePack 0xf0000000f0000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0000000f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0x44444444
def s_6 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_6 : Nat := 0x40444
def ep_6 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x44444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xa0a0a0a
def s_7 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_7 : Nat := 0x2020a
def ep_7 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_7 : ep_7 = edgePack 0xa0a0a0a g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x50505050
def s_8 : List Nat := [0x10101010, 0x500050, 0x5050]
def g_8 : Nat := 0x101050
def ep_8 : Nat := 0x10400000000000100040000000000000000000000000001010000000000000000000
theorem epk_8 : ep_8 = edgePack 0x50505050 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0x50505050 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xc0c0c0c
def s_9 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_9 : Nat := 0x4040c
def ep_9 : Nat := 0x4080000000000040008000000000000000000000000000000000000000000040400
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x55005500
def s_10 : List Nat := [0x11001100, 0x5000500, 0x5500]
def g_10 : Nat := 0x1001500
def ep_10 : Nat := 0x14000000000000000000000000000100040000000000010010000000000000000000
theorem epk_10 : ep_10 = edgePack 0x55005500 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0x55005500 &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_10 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 1 bds_10 (dagTraceF m_10 s_10 3 f_10) (cur_10 0) s_10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10 : treeBlockF 0 1 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 1 (dagTraceF m_10 s_10 3 f_10) cur_10) i = true := fun _ h1 h2 => treeBlockF_at nb_10 h1 h2
theorem lb_10 : LowerBin m_10 s_10 g_10 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc
def s_11 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_11 : Nat := 0x4004c
def ep_11 : Nat := 0x480000000000000000000000000004000800000000000000000000000000040040
theorem epk_11 : ep_11 = edgePack 0xcc00cc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_11 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 1 bds_11 (dagTraceF m_11 s_11 3 f_11) (cur_11 0) s_11 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 1 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 1 (dagTraceF m_11 s_11 3 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x33003300
def s_12 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_12 : Nat := 0x1001300
def ep_12 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
theorem epk_12 : ep_12 = edgePack 0x33003300 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0x33003300 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_12 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 1 bds_12 (dagTraceF m_12 s_12 3 f_12) (cur_12 0) s_12 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12 : treeBlockF 0 1 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 1 (dagTraceF m_12 s_12 3 f_12) cur_12) i = true := fun _ h1 h2 => treeBlockF_at nb_12 h1 h2
theorem lb_12 : LowerBin m_12 s_12 g_12 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f00
def s_13 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_13 : Nat := 0x1000700
def ep_13 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_13 : ep_13 = edgePack 0xf000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_13 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 1 bds_13 (dagTraceF m_13 s_13 3 f_13) (cur_13 0) s_13 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13 : treeBlockF 0 1 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 1 (dagTraceF m_13 s_13 3 f_13) cur_13) i = true := fun _ h1 h2 => treeBlockF_at nb_13 h1 h2
theorem lb_13 : LowerBin m_13 s_13 g_13 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x55550000
def s_14 : List Nat := [0x11110000, 0x5050000, 0x550000]
def g_14 : Nat := 0x1150000
def ep_14 : Nat := 0x140000000000000104000000000000011000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x55550000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0x55550000 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_14 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 1 bds_14 (dagTraceF m_14 s_14 3 f_14) (cur_14 0) s_14 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14 : treeBlockF 0 1 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 1 (dagTraceF m_14 s_14 3 f_14) cur_14) i = true := fun _ h1 h2 => treeBlockF_at nb_14 h1 h2
theorem lb_14 : LowerBin m_14 s_14 g_14 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc
def s_15 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_15 : Nat := 0x44c
def ep_15 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_15 : ep_15 = edgePack 0xcccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_15 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 1 bds_15 (dagTraceF m_15 s_15 3 f_15) (cur_15 0) s_15 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15 : treeBlockF 0 1 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 1 (dagTraceF m_15 s_15 3 f_15) cur_15) i = true := fun _ h1 h2 => treeBlockF_at nb_15 h1 h2
theorem lb_15 : LowerBin m_15 s_15 g_15 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x33330000
def s_16 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_16 : Nat := 0x1130000
def ep_16 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_16 : ep_16 = edgePack 0x33330000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_16 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 1 bds_16 (dagTraceF m_16 s_16 3 f_16) (cur_16 0) s_16 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16 : treeBlockF 0 1 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 1 (dagTraceF m_16 s_16 3 f_16) cur_16) i = true := fun _ h1 h2 => treeBlockF_at nb_16 h1 h2
theorem lb_16 : LowerBin m_16 s_16 g_16 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0000
def s_17 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_17 : Nat := 0x1070000
def ep_17 : Nat := 0x60000000000000000000000000000010200000000000001040000
theorem epk_17 : ep_17 = edgePack 0xf0f0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0000 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_17 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 1 bds_17 (dagTraceF m_17 s_17 3 f_17) (cur_17 0) s_17 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17 : treeBlockF 0 1 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1 (dagTraceF m_17 s_17 3 f_17) cur_17) i = true := fun _ h1 h2 => treeBlockF_at nb_17 h1 h2
theorem lb_17 : LowerBin m_17 s_17 g_17 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00
def s_18 : List Nat := [0x5500, 0x3300, 0xf00]
def g_18 : Nat := 0x1700
def ep_18 : Nat := 0x60000000000000012000000000000001400
theorem epk_18 : ep_18 = edgePack 0xff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_18 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 1 bds_18 (dagTraceF m_18 s_18 3 f_18) (cur_18 0) s_18 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18 : treeBlockF 0 1 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 1 (dagTraceF m_18 s_18 3 f_18) cur_18) = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 1 (dagTraceF m_18 s_18 3 f_18) cur_18) i = true := fun _ h1 h2 => treeBlockF_at nb_18 h1 h2
theorem lb_18 : LowerBin m_18 s_18 g_18 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff0000
def s_19 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_19 : Nat := 0x170000
def ep_19 : Nat := 0x6000000000000001200000000000000140000
theorem epk_19 : ep_19 = edgePack 0xff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_19 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 1 bds_19 (dagTraceF m_19 s_19 3 f_19) (cur_19 0) s_19 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19 : treeBlockF 0 1 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1 (dagTraceF m_19 s_19 3 f_19) cur_19) = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1 (dagTraceF m_19 s_19 3 f_19) cur_19) i = true := fun _ h1 h2 => treeBlockF_at nb_19 h1 h2
theorem lb_19 : LowerBin m_19 s_19 g_19 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x2222222222222222
def s_20 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_20 : Nat := 0x200020202
def ep_20 : Nat := 0x2020000000002000002000000000200020000000000020002020200000000000000000000000000000000
theorem epk_20 : ep_20 = edgePack 0x2222222222222222 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_20 : ∀ b ∈ bds_20, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0x4444444444444444
def s_21 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_21 : Nat := 0x400040444
def ep_21 : Nat := 0x4044000000004000004400000000400040040000000040004040000000000000000000000000000000000
theorem epk_21 : ep_21 = edgePack 0x4444444444444444 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_3
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_21_1 (Nat.sub p 32)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 43 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 43 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 43 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x505050505050505
def s_22 : List Nat := [0x101010101010101, 0x5000500050005, 0x50500000505, 0x5050505]
def g_22 : Nat := 0x101010501050505
def ep_22 : Nat := 0x4040000000004000004000000000400040000000000000000000001010100010000000000000000000000
theorem epk_22 : ep_22 = edgePack 0x505050505050505 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_22 : ∀ b ∈ bds_22, 0x505050505050505 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xa0a0a0a0a0a0a0a
def s_23 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_23 : Nat := 0xa0002020a
def ep_23 : Nat := 0x202000000000a000002080000000a00020008000000000000000000000000000202000000000000000000
theorem epk_23 : ep_23 = edgePack 0xa0a0a0a0a0a0a0a g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5050505050505050
def s_24 : List Nat := [0x1010101010101010, 0x50005000500050, 0x505000005050, 0x50505050]
def g_24 : Nat := 0x10101000101050
def ep_24 : Nat := 0x4000001000000010400010000000100040000000000000000000101010001010000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5050505050505050 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0x5050505050505050 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x303030303030303
def s_25 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_25 : Nat := 0x101010301030303
def ep_25 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_25 : ep_25 = edgePack 0x303030303030303 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xc0c0c0c0c0c0c0c
def s_26 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_26 : Nat := 0xc0004040c
def ep_26 : Nat := 0x404000000000c000004080000000c00040008000000000000000000000000000000000000000000040400
theorem epk_26 : ep_26 = edgePack 0xc0c0c0c0c0c0c0c g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_9, s_9, 4, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x55005500550055
def s_27 : List Nat := [0x11001100110011, 0x5000500050005, 0x5500000055, 0x550055]
def g_27 : Nat := 0x11001500150055
def ep_27 : Nat := 0x4004000000004000000400000000000000000000000040004000000110010001000000000000000000000
theorem epk_27 : ep_27 = edgePack 0x55005500550055 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0x55005500550055 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0x5500550055005500
def s_28 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_28 : Nat := 0x100110001001500
def ep_28 : Nat := 0x40000001000000014000000000000000000010000000100040001001100010010000000000000000000
theorem epk_28 : ep_28 = edgePack 0x5500550055005500 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_28 : ∀ b ∈ bds_28, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xcc00cc00cc00cc
def s_29 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_29 : Nat := 0xc0004004c
def ep_29 : Nat := 0x400400000000c0000004800000000000000000000000c0004000800000000000000000000000000040040
theorem epk_29 : ep_29 = edgePack 0xcc00cc00cc00cc g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_11, s_11, 4, g_11)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_11
theorem sub_29 : ∀ b ∈ bds_29, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 4 f_29) (cur_29 0) s_29 4 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 4 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x3300330033003300
def s_30 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_30 : Nat := 0x100110001001300
def ep_30 : Nat := 0x20000001000000012000000000000000000010000000100020000000000000000000100110001001000
theorem epk_30 : ep_30 = edgePack 0x3300330033003300 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
theorem sub_30 : ∀ b ∈ bds_30, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 4 f_30) (cur_30 0) s_30 4 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 4 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf000f000f000f
def s_31 : List Nat := [0x5000500050005, 0x3000300030003, 0xf0000000f, 0xf000f]
def g_31 : Nat := 0x1000f0007000f
def ep_31 : Nat := 0x600000000000e000000080000000000000000000000000000000000010000000200000001000000040000
theorem epk_31 : ep_31 = edgePack 0xf000f000f000f g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_31 : ∀ b ∈ bds_31, 0xf000f000f000f &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 4 f_31) (cur_31 0) s_31 4 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 4 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf000f000f000f00
def s_32 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_32 : Nat := 0x100010001000700
def ep_32 : Nat := 0x60000000000000006000000000000000000000000000000000001000100010002000100010001000400
theorem epk_32 : ep_32 = edgePack 0xf000f000f000f00 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_13, s_13, 4, g_13)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_13
theorem sub_32 : ∀ b ∈ bds_32, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 4 f_32) (cur_32 0) s_32 4 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 4 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0x555500005555
def s_33 : List Nat := [0x111100001111, 0x50500000505, 0x5500000055, 0x5555]
def g_33 : Nat := 0x111500001555
def ep_33 : Nat := 0x44000000000000000000000000400000040000000040000040000001110000010000000000000000000
theorem epk_33 : ep_33 = edgePack 0x555500005555 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_33 : ∀ b ∈ bds_33, 0x555500005555 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 4 f_33) (cur_33 0) s_33 4 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 4 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x5555000055550000
def s_34 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_34 : Nat := 0x111000001150000
def ep_34 : Nat := 0x4000000000000000000000010000000140000010000000104000001110000011000000000000000000000
theorem epk_34 : ep_34 = edgePack 0x5555000055550000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_34 : ∀ b ∈ bds_34, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 4 f_34) (cur_34 0) s_34 4 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 4 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xcccc0000cccc
def s_35 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_35 : Nat := 0xc0000044c
def ep_35 : Nat := 0x44000000000000000000000000c000000480000000c0000040800000000000000000000000000000440
theorem epk_35 : ep_35 = edgePack 0xcccc0000cccc g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_15, s_15, 4, g_15)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_15
theorem sub_35 : ∀ b ∈ bds_35, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 4 f_35) (cur_35 0) s_35 4 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 4 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x3333000033330000
def s_36 : List Nat := [0x1111000011110000, 0x303000003030000, 0x33000000330000, 0x33330000]
def g_36 : Nat := 0x111000001130000
def ep_36 : Nat := 0x2000000000000000000000010000000120000010000000102000000000000000000000111000001100000
theorem epk_36 : ep_36 = edgePack 0x3333000033330000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 4, g_16)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_16
theorem sub_36 : ∀ b ∈ bds_36, 0x3333000033330000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 4 f_36) (cur_36 0) s_36 4 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 4 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xf0f00000f0f
def s_37 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_37 : Nat := 0x10f0000070f
def ep_37 : Nat := 0x60000000000000000000000000e00000008000000000000000000000100000002000000010000000400
theorem epk_37 : ep_37 = edgePack 0xf0f00000f0f g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_37 : ∀ b ∈ bds_37, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 4 f_37) (cur_37 0) s_37 4 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 4 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xf0f00000f0f0000
def s_38 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_38 : Nat := 0x101000001070000
def ep_38 : Nat := 0x6000000000000000000000000000000060000000000000000000001010000010200000101000001040000
theorem epk_38 : ep_38 = edgePack 0xf0f00000f0f0000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_17, s_17, 4, g_17)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_17
theorem sub_38 : ∀ b ∈ bds_38, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 4 f_38) (cur_38 0) s_38 4 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 4 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xff000000ff00
def s_39 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_39 : Nat := 0x110000001700
def ep_39 : Nat := 0x60000000000000000000000000000000000000000000000060000001100000012000000110000001400
theorem epk_39 : ep_39 = edgePack 0xff000000ff00 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_18, s_18, 4, g_18)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_18
theorem sub_39 : ∀ b ∈ bds_39, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_39 : Nat → List (Nat × Nat) := fun _ => []
def f_39 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 0 bds_39 (dagTraceF m_39 s_39 4 f_39) (cur_39 0) s_39 4 = true := by decide +kernel
theorem nc_39 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_39 g_39 ep_39 bds_39 0 (dagTraceF m_39 s_39 4 f_39) cur_39 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_39 : LowerBin m_39 s_39 g_39 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xff000000ff0000
def s_40 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_40 : Nat := 0x11000000170000
def ep_40 : Nat := 0x6000000000000000000000000000000000000000000000006000000110000001200000011000000140000
theorem epk_40 : ep_40 = edgePack 0xff000000ff0000 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_19, s_19, 4, g_19)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_19
theorem sub_40 : ∀ b ∈ bds_40, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := fun _ => []
def f_40 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 0 bds_40 (dagTraceF m_40 s_40 4 f_40) (cur_40 0) s_40 4 = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_40 g_40 ep_40 bds_40 0 (dagTraceF m_40 s_40 4 f_40) cur_40 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_40 : LowerBin m_40 s_40 g_40 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0x55555555
def s_41 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_41 : Nat := 0x1151555
def ep_41 : Nat := 0x14400000000000140040000000000104040000000000011010000000000000000000
theorem epk_41 : ep_41 = edgePack 0x55555555 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_10, s_10, 4, g_10), (m_14, s_14, 4, g_14)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_10
  · exact lb_14
theorem sub_41 : ∀ b ∈ bds_41, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_41_1 (Nat.sub p 32)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 43 bds_41 (dagTraceF m_41 s_41 6 f_41) (cur_41 0) s_41 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 43 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 43 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 43 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 43 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 43 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := nj_41_1
theorem lb_41 : LowerBin m_41 s_41 g_41 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xaaaaaaaa
def s_42 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_42 : Nat := 0x2020a
def ep_42 : Nat := 0x2080000000000020008000000000002020a00000000000202000000000000000000
theorem epk_42 : ep_42 = edgePack 0xaaaaaaaa g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_42 : ∀ b ∈ bds_42, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_42 : Nat → List (Nat × Nat) := fun _ => []
def f_42 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 0 bds_42 (dagTraceF m_42 s_42 4 f_42) (cur_42 0) s_42 4 = true := by decide +kernel
theorem nc_42 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_42 g_42 ep_42 bds_42 0 (dagTraceF m_42 s_42 4 f_42) cur_42 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_42 : LowerBin m_42 s_42 g_42 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def m_43 : Nat := 0x5555555500000000
def s_43 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_43 : Nat := 0x111111500000000
def ep_43 : Nat := 0x1004000000000010000400000000010000040000000001111110000000000000000000000000
theorem epk_43 : ep_43 = edgePack 0x5555555500000000 g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_43 : KnownBin bds_43 := by intro b hb; simp [bds_43] at hb
theorem sub_43 : ∀ b ∈ bds_43, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp [bds_43] at hb
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_43] at hb
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_43_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_43_2 (Nat.sub p 64)) (cc_43_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 m_43 g_43 ep_43 64 bds_43 (dagTraceF m_43 s_43 5 f_43) (cur_43 0) s_43 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 64 (dagTraceF m_43 s_43 5 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 64 (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 64 (dagTraceF m_43 s_43 5 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 64 (dagTraceF m_43 s_43 5 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_43 g_43 ep_43 bds_43 64 (dagTraceF m_43 s_43 5 f_43) cur_43) i = true := nj_43_1
theorem lb_43 : LowerBin m_43 s_43 g_43 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def m_44 : Nat := 0x33333333
def s_44 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_44 : Nat := 0x1131313
def ep_44 : Nat := 0x12000000000000120000000000000102020200000000000000000000000001101010
theorem epk_44 : ep_44 = edgePack 0x33333333 g_44 := by decide +kernel
def bds_44 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 4, g_12), (m_16, s_16, 4, g_16)]
theorem kn_44 : KnownBin bds_44 := by
  intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_12
  · exact lb_16
theorem sub_44 : ∀ b ∈ bds_44, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_44 : ∀ b ∈ bds_44, canon b.1 g_44 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_44, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_44 : Nat → List (Nat × Nat) := fun _ => []
def f_44 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_44 : dagCheckRootsV4 m_44 g_44 ep_44 0 bds_44 (dagTraceF m_44 s_44 4 f_44) (cur_44 0) s_44 4 = true := by decide +kernel
theorem nc_44 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_44 g_44 ep_44 bds_44 0 (dagTraceF m_44 s_44 4 f_44) cur_44 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_44 : LowerBin m_44 s_44 g_44 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_44 kn_44 sub_44 gl_44 rc_44 nc_44

def m_45 : Nat := 0xcccccccc
def s_45 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_45 : Nat := 0x4044c
def ep_45 : Nat := 0x4480000000000040048000000000004040800000000000000000000000000040440
theorem epk_45 : ep_45 = edgePack 0xcccccccc g_45 := by decide +kernel
def bds_45 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_11, s_11, 4, g_11), (m_15, s_15, 4, g_15)]
theorem kn_45 : KnownBin bds_45 := by
  intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_9
  · exact lb_11
  · exact lb_15
theorem sub_45 : ∀ b ∈ bds_45, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_45 : ∀ b ∈ bds_45, canon b.1 g_45 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_45, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_45_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_45_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_45 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_45_1 (Nat.sub p 32)) (cc_45_0 p) (Nat.blt p 32)
def f_45 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_45 : dagCheckRootsV4 m_45 g_45 ep_45 43 bds_45 (dagTraceF m_45 s_45 6 f_45) (cur_45 0) s_45 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_0 : treeBlockF 0 32 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_45_1 : treeBlockF 32 43 (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) = true := by decide +kernel
theorem nj_45_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_45_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_45_1 h1 h2)
theorem nc_45 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_45 g_45 ep_45 bds_45 43 (dagTraceF m_45 s_45 6 f_45) cur_45) i = true := nj_45_1
theorem lb_45 : LowerBin m_45 s_45 g_45 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_45 kn_45 sub_45 gl_45 rc_45 nc_45

def m_46 : Nat := 0x3333333300000000
def s_46 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_46 : Nat := 0x111111300000000
def ep_46 : Nat := 0x1002000000000010000200000000010000020000000000000000000000000111111000000000
theorem epk_46 : ep_46 = edgePack 0x3333333300000000 g_46 := by decide +kernel
def bds_46 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_46 : KnownBin bds_46 := by intro b hb; simp [bds_46] at hb
theorem sub_46 : ∀ b ∈ bds_46, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp [bds_46] at hb
theorem gl_46 : ∀ b ∈ bds_46, canon b.1 g_46 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_46] at hb
def cc_46_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_46_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_46_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_46 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_46_2 (Nat.sub p 64)) (cc_46_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_46_0 p) (Nat.blt p 32)
def f_46 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_46 : dagCheckRootsV4 m_46 g_46 ep_46 64 bds_46 (dagTraceF m_46 s_46 5 f_46) (cur_46 0) s_46 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_0 : treeBlockF 0 32 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 64 (dagTraceF m_46 s_46 5 f_46) cur_46) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_46_1 : treeBlockF 32 64 (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 64 (dagTraceF m_46 s_46 5 f_46) cur_46) = true := by decide +kernel
theorem nj_46_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 64 (dagTraceF m_46 s_46 5 f_46) cur_46) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_46_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_46_1 h1 h2)
theorem nc_46 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_46 g_46 ep_46 bds_46 64 (dagTraceF m_46 s_46 5 f_46) cur_46) i = true := nj_46_1
theorem lb_46 : LowerBin m_46 s_46 g_46 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_46 kn_46 sub_46 gl_46 rc_46 nc_46

def m_47 : Nat := 0xf0f0f0f
def s_47 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_47 : Nat := 0x107070f
def ep_47 : Nat := 0x6080000000000060008000000000000000000000000010202000000000001040400
theorem epk_47 : ep_47 = edgePack 0xf0f0f0f g_47 := by decide +kernel
def bds_47 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_9, s_9, 4, g_9), (m_13, s_13, 4, g_13), (m_17, s_17, 4, g_17)]
theorem kn_47 : KnownBin bds_47 := by
  intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_13
  · exact lb_17
theorem sub_47 : ∀ b ∈ bds_47, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_47 : ∀ b ∈ bds_47, canon b.1 g_47 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_47, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_47_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_47_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_47 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_47_1 (Nat.sub p 32)) (cc_47_0 p) (Nat.blt p 32)
def f_47 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_47 : dagCheckRootsV4 m_47 g_47 ep_47 43 bds_47 (dagTraceF m_47 s_47 6 f_47) (cur_47 0) s_47 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47_0 : treeBlockF 0 32 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 43 (dagTraceF m_47 s_47 6 f_47) cur_47) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_47_1 : treeBlockF 32 43 (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 43 (dagTraceF m_47 s_47 6 f_47) cur_47) = true := by decide +kernel
theorem nj_47_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 43 (dagTraceF m_47 s_47 6 f_47) cur_47) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_47_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_47_1 h1 h2)
theorem nc_47 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_47 g_47 ep_47 bds_47 43 (dagTraceF m_47 s_47 6 f_47) cur_47) i = true := nj_47_1
theorem lb_47 : LowerBin m_47 s_47 g_47 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_47 kn_47 sub_47 gl_47 rc_47 nc_47

def m_48 : Nat := 0xf0f0f0f0
def s_48 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_48 : Nat := 0x101050
def ep_48 : Nat := 0x10400000000000100040000000000000000000000000001010000000000000101050
theorem epk_48 : ep_48 = edgePack 0xf0f0f0f0 g_48 := by decide +kernel
def bds_48 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_48 : KnownBin bds_48 := by
  intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_48 : ∀ b ∈ bds_48, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_48 : ∀ b ∈ bds_48, canon b.1 g_48 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_48, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_48 : Nat → List (Nat × Nat) := fun _ => []
def f_48 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_48 : dagCheckRootsV4 m_48 g_48 ep_48 0 bds_48 (dagTraceF m_48 s_48 4 f_48) (cur_48 0) s_48 4 = true := by decide +kernel
theorem nc_48 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_48 g_48 ep_48 bds_48 0 (dagTraceF m_48 s_48 4 f_48) cur_48 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_48 : LowerBin m_48 s_48 g_48 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_48 kn_48 sub_48 gl_48 rc_48 nc_48

def m_49 : Nat := 0xff00ff
def s_49 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_49 : Nat := 0x17005f
def ep_49 : Nat := 0x480000000000000000000000000006000a00000000001200000000000000140050
theorem epk_49 : ep_49 = edgePack 0xff00ff g_49 := by decide +kernel
def bds_49 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 4, g_11), (m_19, s_19, 4, g_19)]
theorem kn_49 : KnownBin bds_49 := by
  intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_19
theorem sub_49 : ∀ b ∈ bds_49, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_49 : ∀ b ∈ bds_49, canon b.1 g_49 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_49, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_49 : Nat → List (Nat × Nat) := fun _ => []
def f_49 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_49 : dagCheckRootsV4 m_49 g_49 ep_49 0 bds_49 (dagTraceF m_49 s_49 4 f_49) (cur_49 0) s_49 4 = true := by decide +kernel
theorem nc_49 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_49 g_49 ep_49 bds_49 0 (dagTraceF m_49 s_49 4 f_49) cur_49 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_49 : LowerBin m_49 s_49 g_49 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_49 kn_49 sub_49 gl_49 rc_49 nc_49

def m_50 : Nat := 0xff00ff00
def s_50 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_50 : Nat := 0x1001700
def ep_50 : Nat := 0x16000000000000000000000000000100060000000000010012000000000001001400
theorem epk_50 : ep_50 = edgePack 0xff00ff00 g_50 := by decide +kernel
def bds_50 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 4, g_10), (m_12, s_12, 4, g_12), (m_13, s_13, 4, g_13), (m_18, s_18, 4, g_18)]
theorem kn_50 : KnownBin bds_50 := by
  intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_12
  · exact lb_13
  · exact lb_18
theorem sub_50 : ∀ b ∈ bds_50, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_50 : ∀ b ∈ bds_50, canon b.1 g_50 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_50, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_50_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_50_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_50 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_50_1 (Nat.sub p 32)) (cc_50_0 p) (Nat.blt p 32)
def f_50 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_50 : dagCheckRootsV4 m_50 g_50 ep_50 43 bds_50 (dagTraceF m_50 s_50 6 f_50) (cur_50 0) s_50 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_0 : treeBlockF 0 32 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 43 (dagTraceF m_50 s_50 6 f_50) cur_50) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_50_1 : treeBlockF 32 43 (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 43 (dagTraceF m_50 s_50 6 f_50) cur_50) = true := by decide +kernel
theorem nj_50_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 43 (dagTraceF m_50 s_50 6 f_50) cur_50) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_50_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_50_1 h1 h2)
theorem nc_50 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_50 g_50 ep_50 bds_50 43 (dagTraceF m_50 s_50 6 f_50) cur_50) i = true := nj_50_1
theorem lb_50 : LowerBin m_50 s_50 g_50 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_50 kn_50 sub_50 gl_50 rc_50 nc_50

def m_51 : Nat := 0xffff
def s_51 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_51 : Nat := 0x175f
def ep_51 : Nat := 0x48000000000000060a00000000000012000000000000001450
theorem epk_51 : ep_51 = edgePack 0xffff g_51 := by decide +kernel
def bds_51 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 4, g_15), (m_18, s_18, 4, g_18)]
theorem kn_51 : KnownBin bds_51 := by
  intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_15
  · exact lb_18
theorem sub_51 : ∀ b ∈ bds_51, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_51 : ∀ b ∈ bds_51, canon b.1 g_51 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_51, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_51 : Nat → List (Nat × Nat) := fun _ => []
def f_51 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_51 : dagCheckRootsV4 m_51 g_51 ep_51 0 bds_51 (dagTraceF m_51 s_51 4 f_51) (cur_51 0) s_51 4 = true := by decide +kernel
theorem nc_51 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_51 g_51 ep_51 bds_51 0 (dagTraceF m_51 s_51 4 f_51) cur_51 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_51 : LowerBin m_51 s_51 g_51 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_51 kn_51 sub_51 gl_51 rc_51 nc_51

def m_52 : Nat := 0xffff0000
def s_52 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_52 : Nat := 0x1170000
def ep_52 : Nat := 0x160000000000000106000000000000011200000000000001140000
theorem epk_52 : ep_52 = edgePack 0xffff0000 g_52 := by decide +kernel
def bds_52 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 4, g_14), (m_16, s_16, 4, g_16), (m_17, s_17, 4, g_17), (m_19, s_19, 4, g_19)]
theorem kn_52 : KnownBin bds_52 := by
  intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_16
  · exact lb_17
  · exact lb_19
theorem sub_52 : ∀ b ∈ bds_52, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_52 : ∀ b ∈ bds_52, canon b.1 g_52 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_52, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_52_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_52_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_52 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_52_1 (Nat.sub p 32)) (cc_52_0 p) (Nat.blt p 32)
def f_52 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_52 : dagCheckRootsV4 m_52 g_52 ep_52 43 bds_52 (dagTraceF m_52 s_52 6 f_52) (cur_52 0) s_52 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_0 : treeBlockF 0 32 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_52_1 : treeBlockF 32 43 (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) = true := by decide +kernel
theorem nj_52_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_52_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_52_1 h1 h2)
theorem nc_52 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_52 g_52 ep_52 bds_52 43 (dagTraceF m_52 s_52 6 f_52) cur_52) i = true := nj_52_1
theorem lb_52 : LowerBin m_52 s_52 g_52 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_52 kn_52 sub_52 gl_52 rc_52 nc_52

def m_53 : Nat := 0x5555555555555555
def s_53 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_53 : Nat := 0x111111501151555
def ep_53 : Nat := 0x4044000001004000014400010000400140040010000040104040001111110011010000000000000000000
theorem epk_53 : ep_53 = edgePack 0x5555555555555555 g_53 := by decide +kernel
def bds_53 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21), (m_41, s_41, 7, g_41), (m_27, s_27, 5, g_27), (m_33, s_33, 5, g_33), (m_28, s_28, 5, g_28), (m_34, s_34, 5, g_34), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_43, s_43, 6, g_43)]
theorem kn_53 : KnownBin bds_53 := by
  intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_41
  · exact lb_27
  · exact lb_33
  · exact lb_28
  · exact lb_34
  · exact lb_22
  · exact lb_24
  · exact lb_43
theorem sub_53 : ∀ b ∈ bds_53, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_53 : ∀ b ∈ bds_53, canon b.1 g_53 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_53, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x202876d1c6a6f15935576d27b3af8d2c26f073418a04ea11141b500b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb533888098f5297a52b4a4e948d3a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d2909f4f5e9c7d35f27b64b6c8ef90cf1f9e3b4c7278dcf199e313a96d528ea49d473a8c750cea09d373a6c74d4e979d2b3a4e748dba7b74b6e8edd0cf27b64e3c9a791cf22ae435c8478fd71d9e375c66751cea31d455a7e94f969dad375a6694c9697ad2e5a5a7d3cfa72f4d3c9e792cf249e473c869905b1fb63b6c6ed8ccea79d4e3a9a74fce9f1d3b3a7274cda991d31726074bce959d273a46710a2201e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48ce193f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696a74b4e86793df271e4b3c94791db231e433c8478fd31f1e3d3a9e752cea39d433a7274cce989e4f5c96791d7219e3d7a9cd519297374a7e84753cea59d473a8674f4e909120886094fd29da5374a6694b53a5a7433c9eb92cf23ae433c7e78f4f1a92344a9ef5392a5a54a4a8ed5192a1a5423a7e74f8e9efa3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_53 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_53 : dagCheckRootsV4 m_53 g_53 ep_53 16 bds_53 (dagTraceF m_53 s_53 8 f_53) (cur_53 0) s_53 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_53 : treeBlockF 0 16 (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 16 (dagTraceF m_53 s_53 8 f_53) cur_53) = true := by decide +kernel
theorem nc_53 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_53 g_53 ep_53 bds_53 16 (dagTraceF m_53 s_53 8 f_53) cur_53) i = true := fun _ h1 h2 => treeBlockF_at nb_53 h1 h2
theorem lb_53 : LowerBin m_53 s_53 g_53 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_53 kn_53 sub_53 gl_53 rc_53 nc_53

def m_54 : Nat := 0xaaaaaaaaaaaaaaaa
def s_54 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_54 : Nat := 0xa0002020a
def ep_54 : Nat := 0x202000000000a000002080000000a000200080000000a0002020a00000000000202000000000000000000
theorem epk_54 : ep_54 = edgePack 0xaaaaaaaaaaaaaaaa g_54 := by decide +kernel
def bds_54 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 5, g_20), (m_23, s_23, 5, g_23), (m_42, s_42, 5, g_42)]
theorem kn_54 : KnownBin bds_54 := by
  intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_23
  · exact lb_42
theorem sub_54 : ∀ b ∈ bds_54, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_54 : ∀ b ∈ bds_54, canon b.1 g_54 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_54, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_54 : Nat → List (Nat × Nat) := fun _ => []
def f_54 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_54 : dagCheckRootsV4 m_54 g_54 ep_54 0 bds_54 (dagTraceF m_54 s_54 5 f_54) (cur_54 0) s_54 5 = true := by decide +kernel
theorem nc_54 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_54 g_54 ep_54 bds_54 0 (dagTraceF m_54 s_54 5 f_54) cur_54 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_54 : LowerBin m_54 s_54 g_54 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_54 kn_54 sub_54 gl_54 rc_54 nc_54

def m_55 : Nat := 0x3333333333333333
def s_55 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_55 : Nat := 0x111111301131313
def ep_55 : Nat := 0x2020000001002000012000010000200120000010000020102020200000000000000000111111001101010
theorem epk_55 : ep_55 = edgePack 0x3333333333333333 g_55 := by decide +kernel
def bds_55 : List (Nat × List Nat × Nat × Nat) := [(m_46, s_46, 6, g_46), (m_25, s_25, 5, g_25), (m_30, s_30, 5, g_30), (m_36, s_36, 5, g_36), (m_20, s_20, 5, g_20), (m_44, s_44, 5, g_44), (m_0, s_0, 4, g_0), (m_12, s_12, 4, g_12)]
theorem kn_55 : KnownBin bds_55 := by
  intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_46
  · exact lb_25
  · exact lb_30
  · exact lb_36
  · exact lb_20
  · exact lb_44
  · exact lb_0
  · exact lb_12
theorem sub_55 : ∀ b ∈ bds_55, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_55 : ∀ b ∈ bds_55, canon b.1 g_55 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_55, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab9502a8052128854029c24d0a68134077224b885005e001 0xd6b26b51252f1293a82ba395950aa8e544e24a4846341f1b16896bc6b5a35ab12d4894bc913d1c9cc84d472626125342b0f17878ba6b5935a8c097544aa495e1cae92538729239421ca08e4a8a24c4846341f1b16896bc6b5a35ab12d48769a923d711a9257872a439411c9510498d0ac582c59a816170b068582c1d280e54072704b5e61ad28d5896a4934e41a11c958c49c3a3e1cad14558829c39421c949e158f09c783e2c1e1692cb4925a433520928ec9466594f2ca3924fc926e692f2c278e12cb08e3843241f8e0ec906e383334178e08c7036781725279692cb4945a4735231290c929e69472c979649c909e384b34238e10cb05e382b2c138e08c7036781735a592d0c949f3247891f9253c7296f1471ca1b44fc7266392b189388118207c001f 13 8191 5 31 11 2047 17 131071
def f_55 : Nat → Nat × Nat := unpackForestF 0x515d0c8f24d431fc25d0a8ee8d429f935a5ea04d589a7134224ac49388ab114e0a4e111821f001f 5 10
set_option maxHeartbeats 0 in
theorem rc_55 : dagCheckRootsV4 m_55 g_55 ep_55 21 bds_55 (dagTraceF m_55 s_55 7 f_55) (cur_55 0) s_55 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_55 : treeBlockF 0 21 (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 21 (dagTraceF m_55 s_55 7 f_55) cur_55) = true := by decide +kernel
theorem nc_55 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_55 g_55 ep_55 bds_55 21 (dagTraceF m_55 s_55 7 f_55) cur_55) i = true := fun _ h1 h2 => treeBlockF_at nb_55 h1 h2
theorem lb_55 : LowerBin m_55 s_55 g_55 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_55 kn_55 sub_55 gl_55 rc_55 nc_55

def m_56 : Nat := 0xcccccccccccccccc
def s_56 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_56 : Nat := 0xc0004044c
def ep_56 : Nat := 0x404400000000c000004480000000c000400480000000c0004040800000000000000000000000000040440
theorem epk_56 : ep_56 = edgePack 0xcccccccccccccccc g_56 := by decide +kernel
def bds_56 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 7, g_21), (m_45, s_45, 7, g_45), (m_29, s_29, 5, g_29)]
theorem kn_56 : KnownBin bds_56 := by
  intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_21
  · exact lb_45
  · exact lb_29
theorem sub_56 : ∀ b ∈ bds_56, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_56 : ∀ b ∈ bds_56, canon b.1 g_56 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_56, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_56 : Nat → List (Nat × Nat) := fun _ => []
def f_56 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_56 : dagCheckRootsV4 m_56 g_56 ep_56 0 bds_56 (dagTraceF m_56 s_56 7 f_56) (cur_56 0) s_56 7 = true := by decide +kernel
theorem nc_56 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_56 g_56 ep_56 bds_56 0 (dagTraceF m_56 s_56 7 f_56) cur_56 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_56 : LowerBin m_56 s_56 g_56 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_56 kn_56 sub_56 gl_56 rc_56 nc_56

def m_57 : Nat := 0xf0f0f0f0f0f0f0f
def s_57 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_57 : Nat := 0x101010f0107070f
def ep_57 : Nat := 0x606000000000e000006080000000e00060008000000000000000001010100010202000101010001040400
theorem epk_57 : ep_57 = edgePack 0xf0f0f0f0f0f0f0f g_57 := by decide +kernel
def bds_57 : List (Nat × List Nat × Nat × Nat) := [(m_47, s_47, 7, g_47), (m_23, s_23, 5, g_23), (m_25, s_25, 5, g_25)]
theorem kn_57 : KnownBin bds_57 := by
  intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_47
  · exact lb_23
  · exact lb_25
theorem sub_57 : ∀ b ∈ bds_57, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_57 : ∀ b ∈ bds_57, canon b.1 g_57 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_57, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_57 : Nat → List (Nat × Nat) := fun _ => []
def f_57 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_57 : dagCheckRootsV4 m_57 g_57 ep_57 0 bds_57 (dagTraceF m_57 s_57 7 f_57) (cur_57 0) s_57 7 = true := by decide +kernel
theorem nc_57 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_57 g_57 ep_57 bds_57 0 (dagTraceF m_57 s_57 7 f_57) cur_57 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_57 : LowerBin m_57 s_57 g_57 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_57 kn_57 sub_57 gl_57 rc_57 nc_57

def m_58 : Nat := 0xf0f0f0f0f0f0f0f0
def s_58 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_58 : Nat := 0x10101000101050
def ep_58 : Nat := 0x4000001000000010400010000000100040000000000000000000101010001010000010101000101050
theorem epk_58 : ep_58 = edgePack 0xf0f0f0f0f0f0f0f0 g_58 := by decide +kernel
def bds_58 : List (Nat × List Nat × Nat × Nat) := [(m_24, s_24, 5, g_24), (m_48, s_48, 5, g_48), (m_8, s_8, 4, g_8)]
theorem kn_58 : KnownBin bds_58 := by
  intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_24
  · exact lb_48
  · exact lb_8
theorem sub_58 : ∀ b ∈ bds_58, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_58 : ∀ b ∈ bds_58, canon b.1 g_58 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_58, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_58 : Nat → List (Nat × Nat) := fun _ => []
def f_58 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_58 : dagCheckRootsV4 m_58 g_58 ep_58 0 bds_58 (dagTraceF m_58 s_58 5 f_58) (cur_58 0) s_58 5 = true := by decide +kernel
theorem nc_58 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_58 g_58 ep_58 bds_58 0 (dagTraceF m_58 s_58 5 f_58) cur_58 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_58 : LowerBin m_58 s_58 g_58 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_58 kn_58 sub_58 gl_58 rc_58 nc_58

def m_59 : Nat := 0xff00ff00ff00ff
def s_59 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_59 : Nat := 0x11001f0017005f
def ep_59 : Nat := 0x600400000000e0000004800000000000000000000000e0006000a00110010001200000011001000140050
theorem epk_59 : ep_59 = edgePack 0xff00ff00ff00ff g_59 := by decide +kernel
def bds_59 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 5, g_27), (m_29, s_29, 5, g_29), (m_31, s_31, 5, g_31), (m_40, s_40, 5, g_40), (m_49, s_49, 5, g_49), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2), (m_11, s_11, 4, g_11), (m_19, s_19, 4, g_19)]
theorem kn_59 : KnownBin bds_59 := by
  intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_29
  · exact lb_31
  · exact lb_40
  · exact lb_49
  · exact lb_5
  · exact lb_2
  · exact lb_11
  · exact lb_19
theorem sub_59 : ∀ b ∈ bds_59, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_59 : ∀ b ∈ bds_59, canon b.1 g_59 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_59, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_59 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_59 : dagCheckRootsV4 m_59 g_59 ep_59 14 bds_59 (dagTraceF m_59 s_59 7 f_59) (cur_59 0) s_59 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_59 : treeBlockF 0 14 (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 14 (dagTraceF m_59 s_59 7 f_59) cur_59) = true := by decide +kernel
theorem nc_59 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_59 g_59 ep_59 bds_59 14 (dagTraceF m_59 s_59 7 f_59) cur_59) i = true := fun _ h1 h2 => treeBlockF_at nb_59 h1 h2
theorem lb_59 : LowerBin m_59 s_59 g_59 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_59 kn_59 sub_59 gl_59 rc_59 nc_59

def m_60 : Nat := 0xff00ff00ff00ff00
def s_60 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_60 : Nat := 0x100110001001700
def ep_60 : Nat := 0x60000001000000016000000000000000000010000000100060001001100010012000100110001001400
theorem epk_60 : ep_60 = edgePack 0xff00ff00ff00ff00 g_60 := by decide +kernel
def bds_60 : List (Nat × List Nat × Nat × Nat) := [(m_50, s_50, 7, g_50), (m_30, s_30, 5, g_30), (m_32, s_32, 5, g_32)]
theorem kn_60 : KnownBin bds_60 := by
  intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_50
  · exact lb_30
  · exact lb_32
theorem sub_60 : ∀ b ∈ bds_60, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_60 : ∀ b ∈ bds_60, canon b.1 g_60 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_60, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_60 : Nat → List (Nat × Nat) := fun _ => []
def f_60 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_60 : dagCheckRootsV4 m_60 g_60 ep_60 0 bds_60 (dagTraceF m_60 s_60 7 f_60) (cur_60 0) s_60 7 = true := by decide +kernel
theorem nc_60 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_60 g_60 ep_60 bds_60 0 (dagTraceF m_60 s_60 7 f_60) cur_60 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_60 : LowerBin m_60 s_60 g_60 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_60 kn_60 sub_60 gl_60 rc_60 nc_60

def m_61 : Nat := 0xffff0000ffff
def s_61 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_61 : Nat := 0x111f0000175f
def ep_61 : Nat := 0x64000000000000000000000000e000000480000000e0000060a00001110000012000000111000001450
theorem epk_61 : ep_61 = edgePack 0xffff0000ffff g_61 := by decide +kernel
def bds_61 : List (Nat × List Nat × Nat × Nat) := [(m_33, s_33, 5, g_33), (m_35, s_35, 5, g_35), (m_37, s_37, 5, g_37), (m_39, s_39, 5, g_39), (m_51, s_51, 5, g_51), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3), (m_15, s_15, 4, g_15), (m_18, s_18, 4, g_18)]
theorem kn_61 : KnownBin bds_61 := by
  intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_33
  · exact lb_35
  · exact lb_37
  · exact lb_39
  · exact lb_51
  · exact lb_4
  · exact lb_3
  · exact lb_15
  · exact lb_18
theorem sub_61 : ∀ b ∈ bds_61, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_61 : ∀ b ∈ bds_61, canon b.1 g_61 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_61, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_61 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_61 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_61 : dagCheckRootsV4 m_61 g_61 ep_61 14 bds_61 (dagTraceF m_61 s_61 7 f_61) (cur_61 0) s_61 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_61 : treeBlockF 0 14 (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 14 (dagTraceF m_61 s_61 7 f_61) cur_61) = true := by decide +kernel
theorem nc_61 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_61 g_61 ep_61 bds_61 14 (dagTraceF m_61 s_61 7 f_61) cur_61) i = true := fun _ h1 h2 => treeBlockF_at nb_61 h1 h2
theorem lb_61 : LowerBin m_61 s_61 g_61 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_61 kn_61 sub_61 gl_61 rc_61 nc_61

def m_62 : Nat := 0xffff0000ffff0000
def s_62 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_62 : Nat := 0x111000001170000
def ep_62 : Nat := 0x6000000000000000000000010000000160000010000000106000001110000011200000111000001140000
theorem epk_62 : ep_62 = edgePack 0xffff0000ffff0000 g_62 := by decide +kernel
def bds_62 : List (Nat × List Nat × Nat × Nat) := [(m_52, s_52, 7, g_52), (m_36, s_36, 5, g_36), (m_38, s_38, 5, g_38)]
theorem kn_62 : KnownBin bds_62 := by
  intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_52
  · exact lb_36
  · exact lb_38
theorem sub_62 : ∀ b ∈ bds_62, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_62 : ∀ b ∈ bds_62, canon b.1 g_62 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_62, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_62 : Nat → List (Nat × Nat) := fun _ => []
def f_62 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_62 : dagCheckRootsV4 m_62 g_62 ep_62 0 bds_62 (dagTraceF m_62 s_62 7 f_62) (cur_62 0) s_62 7 = true := by decide +kernel
theorem nc_62 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_62 g_62 ep_62 bds_62 0 (dagTraceF m_62 s_62 7 f_62) cur_62 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_62 : LowerBin m_62 s_62 g_62 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_62 kn_62 sub_62 gl_62 rc_62 nc_62

def m_63 : Nat := 0xffffffff
def s_63 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_63 : Nat := 0x117175f
def ep_63 : Nat := 0x16480000000000160048000000000106060a00000000011212000000000001141450
theorem epk_63 : ep_63 = edgePack 0xffffffff g_63 := by decide +kernel
def bds_63 : List (Nat × List Nat × Nat × Nat) := [(m_41, s_41, 7, g_41), (m_45, s_45, 7, g_45), (m_47, s_47, 7, g_47), (m_50, s_50, 7, g_50), (m_52, s_52, 7, g_52), (m_48, s_48, 5, g_48), (m_49, s_49, 5, g_49), (m_51, s_51, 5, g_51), (m_42, s_42, 5, g_42), (m_44, s_44, 5, g_44), (m_16, s_16, 4, g_16), (m_18, s_18, 4, g_18), (m_19, s_19, 4, g_19), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_11, s_11, 4, g_11), (m_17, s_17, 4, g_17), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9), (m_12, s_12, 4, g_12), (m_15, s_15, 4, g_15), (m_13, s_13, 4, g_13), (m_14, s_14, 4, g_14), (m_10, s_10, 4, g_10)]
theorem kn_63 : KnownBin bds_63 := by
  intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_41
  · exact lb_45
  · exact lb_47
  · exact lb_50
  · exact lb_52
  · exact lb_48
  · exact lb_49
  · exact lb_51
  · exact lb_42
  · exact lb_44
  · exact lb_16
  · exact lb_18
  · exact lb_19
  · exact lb_7
  · exact lb_8
  · exact lb_11
  · exact lb_17
  · exact lb_6
  · exact lb_9
  · exact lb_12
  · exact lb_15
  · exact lb_13
  · exact lb_14
  · exact lb_10
theorem sub_63 : ∀ b ∈ bds_63, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_63 : ∀ b ∈ bds_63, canon b.1 g_63 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_63, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_63_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2136776b07d600a6973e3e3b0c09b7e0cfb05ee23d427a80ee1da2ead5c5984b205524a2de44848804fe49fc03f807f00f0397d920bc14b40298001 0x9b5803a3806a340593c099380f93405930048380783409c5e1e35309b4903a5f03a5303a4503a3f03a330995f0895e0995308952069450993f0593e09933059320392b0392a0485f04853048450483f048330382f0382b038230381f0381d08a3b08a330393f03937039330392f039230483f04837048330482f048230381f0381b0381308d6005b501b25c05a5806a5405a5009a440392806924048280782405a4f05a430394f039430392f03927039230484f048430482f04827048230381f0381b0381306c5f06c5e06c5906c5308c5206c511c45006b4e1a25306a4e06a4b05a4906a4306a4205a41192400395f039530394f0694e0394d0392f039230485f048530484f0684e0484d0482f048230381f0381b038130ec5f05a5f08a5e05a5305a5205a4b05a4a05a4709a4605a3d0395f039530394b039470392705926039250485f048530484b048470482705826048250381f0381b038131536005b4c06b4406a440784403820038301546005a4c0896c0383008a60038100a9541213c0392c049240382004818038141646206b6e143620fb5a06b5606b4d05b4c03a5a06a5603a4d04a3e03a3d1316e111620a95a0a9560694d0392a0485a078560484d0383e0383d0382e048290382203821038200381d0ec5f05b5203a5f03a5303a4b03a4703a3d0595f0895e05953059520594b0594a05947099460593d0392b0392a0485f048530484b048470483d0382f0382b038230381f0381d0704404830050340e25c06a5409a440d128069240485004044048280782406c5f06c5303b4e0c25306a4b06a430695f069530494b04949069390692f069230485f048530484f0684e0484b048490484304842048410484004835030340482f048230381f0381e0381d0604403830051340a25c07a5409a4409128069240385004044038280682403b400714c069440613c07934050180681406b4f06b4307a4f07a4303a3f03a3e04a3b04a3903a3303a3203a3103a30041430693b069330792b079230684f068430483b048390382b038290681f0681307c5f07c5304b4e0825307a4b07a430695f079530394b03949079390692f079230385f038530384f0784e0384b038490384303842038410384003835030340382f038230381f0481e0381d2f45f263532434b06a5f2325e202531f2520fa4b1d24a06a471824606a3f1723e102330f2320395f039530394b0394a039470b1460393f039330392f0492e0392d0485f048530484b0484a04847020460483f048330382f0382e0382d0381f0381e0381b0481903813038120381103810a134f912438b23b8614f039430393b6d1376512f039235d04f048430483b3c0373102f048230381f0481b01017038130001f 15 32767 6 63 11 2047 20 1048575
def cc_63_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x99078fe5876280da7b5675196ed96956625c60875765509b4c1243e14207392438c1374633ce33c03342310930432e0921f120071724105b0ec60e42071d001c 0x231803e2e0ec580f8a82314034a60394017adc37588262f3e26e194c42e978652e95a5c0f4b4169642d2c07a56174aa1e9505d2905a510b4a00e8f464b703962172bc0e57434ae03959072aa0e5481ca8839500728a0e4c424248482d090521209424108381a0702c1f17ee22f5a453b28a412d3a792987a4b704932090e3920c515f072a62e53e18a68394b072921e51cc0a28394307282fc4d5e89783923090be1214c241c8482f090460e07c240d8481a0902e080581c0988a5e154ba22970552d05a590b4b02a958752a90a54114a4169442d2804a3d152ba0e56464aa839511d25a0e4a47c9283921090ba12164242a84851090621717445a788b4d1168e26d1444a78694d072960e52444a386945072860e5041c9db5137090ba120ec241b8381f090361205c1c0985a5d0b496169282d2389a460b47a0e52c5ca38592f0b25a0e4ac1c94859270d24a0e48c1c908484b0908e1209c2c13048250703e1206c240b838130b4be229782d2985a520b48a168f45caf839530b25e164b41c95839290b24e1a4941c9183921090be1214c2413858260904a0e07c240d84817070262717c462f09c53118a416d389caf839531329e1a5341ca5839491328e1a5141ca183941090be1214c241a8381f090361205c1c0983d6d158ba2b154352f0ba5d0d4b82e9682d2c85a58194ac2e954852a06a520b4a2169405d2513a460947a0e5841c96839290724a0e484242e84859090aa12144241888c600d8b83b160362a08c500f0981210056b70dd62078bcd49b85d310aa5e174ba42970352d05a590b4b01a958552a86a54154a4169442d2804a3d072920e4b41c9483925072422e1b824310a85e090ba1e170242c84855090a412144242804845090620e074240a8fc5f0d6be1ad7835a988b520d69626d2835a386b46072be0e54c1ca5839470727e164f81c9e8485f090a61212c242383833070620e07c1c0e838170902a0e04c262e87b4f0f68e1e9283cae8593b0f26e124b43c278384b0f08e0e10c1c1d8b8370b03e0e06c3c0b83813768be3a97dd12f05a53724a41692dc12510a476e48c128f5b0af8395307296d051c2c979712d072560e4a45c93b3125072460e484242fb205e090a612148242584847090620e07c240d8481707026269602d2005a3c1b4701a8d02d1803810606b22ad4455a488a5e0d4ba1a970552d0fa59234b02a958352a86a54114a42a94445280aa49134903a8f875190395d072b20e5541ca88492e0725a12174242c84855090a20e0b81c168381e090320e0481c08838100d268164f0249403920070400e0701c0803a4a1a48c265284ca30392e072540e4981c910484a1208c0e074240c8381507022acd60911e03a3c112c01650024980592c0b240120c024142802407240120801c0804a3c112c0165001c980592c0b2400e0c01c1428024156b42ad59113088a603c4b468958b12085a400b47c1a8f42d1e2e23a5a472b08e1511b06a350d468168c8891885a30072b4305581c9e8393a072720e4e1489b039350d2680e4c424970392d090b420158241e8483a09072120e1381b048350f068120c41c170382d0703c120641c09038110702022980352e0ea580d4a8229404d240381015adc94db855b10da6e1b4c42a9644d2c05a3e0d47a168f0551d0fa39254702a8d8351a86a340b4642a8c42d180393d072720e4d41c988492e0725a120f4241c84835090620e0b81c168381e090320e0481c08838100d8ba1ad3c35a686b471368a1a92c2d2486a430b482368ec1ca3869460728a0e4ec1c9b8392f072461211c34230484509076120dc2417848230703e0e06c1c09953500d6981ad1035220784407040169001c08224610d6da1adb07dad06b560d69c50d081d3683a5a0d4ac128f81d1e8696d152b42a55908a71114207254121b4242d078560707c0e0f41c1704829070440e0841c100381d116a236d2c1d2e83a4b0748e0e8fc1d198695d112962252844a3899461127e164f8449985932072560e4a8242e8484b0908e120fc24198382f070560e08c1c0f8381d 16 65535 6 63 11 2047 19 524287
def cc_63_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4b968869ecd3819baf1f62342c6028b830f221e0430382110305fa335a76986d3019c2b3416680c81562ba658490e6d94c84915f218441086a60035 0x4d6d178ba4f1543d2f0ba5d0f4b82e9682d2c85a58174ac32954ad2a07a520b4a21694055250aa460747a0e5741cac83955072a20e4c424308482d0905212094241084c5d0f69f70d34a5a3e43451b4978c9243d21b9241c44761e53d18a68394b072922e51f08a283943072820e4eef89bde12f0724612144241d848370905ec80b82411848220703e1206c240b838130f8ba1ed183d2585a490f486169043ca78694d072960e5243ca386945072860e5045c97839230908e1e11824228482f090460e07c240d848170702616d403eb687d6c098bc1edb6c13087a599c4a36c8e6491883961172ba0e5643caa839511328a2e4f41c9c8b93507262121b424248481a0f02c1ed74452888a3b0b472228cc2d18839511127e1a4f41c9d839391126e1a4d41c99839311b25e0e48c242e8482f090460e07c240d848170702734d803d3407a64134a81e0902dae04b480f48904514349e839390d26a0e4c4241c8481a1402d28972a0ae03950118c0131402da005a480b4801214024145102409680235802da8059580b2a14451024965856111ac01317a61a905b50ae4bd58976a92e07a5a0b4b2169603d2b532550f4a9249482d2885a50a448a2691220ae83959342aa0e54600a28c92d07252324941c90848490905a120a8241484828a004c120943c1204821090342005a69b005b48114d9355802dac07b54136881e0d046304a25c094880e4a06492048280fadd39588262f4c3620f6b416d625937492620f47a2e5741cac87955072a2265141c988b92d072522e4941c90848490907a120683c0b05b520b4be229782d2985a520b47a3a57c1ca9839310b25e164b41c95839290b24e1a4941c9183921090be1214c241e8381f090361205c1c0985b501b4b8169603d2a05a500d2b80e5401eb686c5e0f8ba1b170662d0bc592f8b02f1583e2a87c540d8a42f144362804b4e8c4b2329445d248ea41072c22e5381ca68694c072920e5141ca103941072800e4d4649703922090ba12164242a84851090720e0681c0b09a540d498169205d2205a400d2580e4802414078240d6be22d7835a986b52884a61a8ec2d1c86a330b4620e57c34af03953072a40e4dc349b039350725e1a4b81c9183922090be1214c1c1d838390905e1208c1c0f8381d0702e120541c09848300e0280e4c0300a03c50844b81a952092607a44072800e4a0349204850090501e090200a06c5f138a61ed7c4da983b4f0769c12d2c25a483b47076860ed081da083b40804a61a92c4d2187a3b134660e57c1ca98393f1327c0e4ec1c9c83937072660e4c81c98839300725e0e48c242f848530909e261382425848490708e1210c24210484109080120bc24118381f0703a0e06c1c0d038170702c12054180a03813 15 32767 6 63 11 2047 19 524287
def cc_63_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84c884c08403820881c1804676a775c375c074857441744073056d57675865095d5f54e24e5a48d642993c5936d632522b9b23611dd6185611da0b1b09470025 0x3939420450783d0483907835048310381d0e0157325c7d05c0485008c6003c5005b4005a4805a4003950039287a12403b4008d6005b5005958059507a1440392c8156108d6003c5e7535205b508025e7f25d7e25c06a5a05a5905a5806a567c25506a547225205a5105a507b24509a44039490392d0392a0392903928791260392506924039216f05d048591a05504851400450b82d048290b825048210381d0c0157636005b4808a6c7656005b5806b5409b440693408c607325c03a4403928048280b82406d6e7756203c5e7536206b5a05b587426e7226206a3d039490393d0a85d04859068550485109845048310a82d048290a825048210381d0681505b5205a5f08a5e05a5305a5205a3d0395f039530393d0e85f04853048310582f0582d0482b04829058270782504823048210381f0381b038170381307a5c05a580aa5405a5009a4403928069240782c0482007c5f08c5e07c5307c526f25307a4b05a4907a4305a410395f039530394b039490392f039230485f0785e04853048520484706846048450482f0782e04823048220381b0381a03817038160381306c5f8545e834538245203b4e7825306a4b6924971243702410395f03953039390392f039235f05f048530a84f6e04d0484b04849068471804504843048413f0353402f048230381f0381d0381b038170b0150381308a5e0da5d08a5c0da5a05a5905a580da560ea5511a5408a5205a5105a5003a3d0395d039590395503951039310b85d048590b855048510e82d04829148250482105c5d08b4f08b4d08b4709b450395d0393b039370884f0784d0484b04849088470784504843048410483b3e0370381f0381b038170381305a5d05a4b05a4a05a4709a4605a3d0394b039470392705926039250484b0c8470582f0582d0482b04829058270782504823048210381f0381b038170381305a5f08a5e05a5305a5205a4505a3d0395f039530392705926039250a85f048530582f0582d0482b04829058270782504823048210381f0381b038170381309c5f08c5e09c5308c5205b4e0395f03953039350a85f048530984f0784d0484b04849098470784504843048410381f0381b038170381303c5d06b4f06b4706a4a0695d0593b069370392d0684f0484b06847048430483b0c8370581f0481b068170481314c5f07a5f07a5e07a5308a5207a4b09a4a07a4707a460395f039530394b0394703923039210485f048530484b048470482f0582e0482d0381b0381a0381703816038136c45f0ea5f6b25e05a536a25205a4b6924a0fa476824603a3d0395f6715e03953039520394b03947039315e05f048530484b3d0470582f1702d0482b048290c8276602504823048210381f0381b038170381307b5e09a5b05a5909a5305a510995f0695d0395b03959099570695503953039511392f03923048350482f048230381f0481b048170381305a4b05a4a05a4709a4605a3d0394b601470592f0592d0392b03929059270692503923039210484b048470483d0381f0481b048170381304d6d07a5e0aa5d07a5c0aa5a05a5905a580da560aa5512a5407a5205a5105a500d95d039590f955039510a92d039290c92503921048610482d04829048250482106b5f09b5d06b5706b5506a5b05a5906a5305a510fa3b0395f0695e0395d0393b039370392f0392303853038510483b048370482f048230381f0381d03817048150381305b500da5c05a5806a5405a500785c0485004d6d07c5e06c5d06c5c0bc5a0ac5916c580ac5606c5506c5407c520ac5107c5003b4e602590ba510aa490ea410395d03959039550395103939048610a84e0484d0784c0484904845048420484104840048350b82e048220381d04815 16 65535 6 63 11 2047 20 1048575
def cc_63_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8915835782c281858006791c725b71c270856f066cc965dc5f1b581c52964d55479741d73c1734dd2f5629d6235a1c9b14610e190dc10817021800c500420001 0x5c5e05a4905a48a015d039597c155039517b1450592d039299b125039219f05d048595305504851520450582d04829960250482105b4e0994f0694d0394b0394909947069450394303941099350984f0784d0484b0484909847078450484304841098350381f0481b0a8170381309b5403a3803a5809a480695c039507a14403a3c04a3803a3403a3004828078249c35a7c35605a5a9b25603a3e03a3d03a3c0395a791560593e0393d0592e0392d0592c039290392203921039209a03d048392a035048310582d0482994025048210381d2901506a4b09a4a06a4706a460394b0394a03947069460392f0592e0392d0484b0c8470682f0782d0482b04829068270682504823048210381f0381d0381b03817068150381309b5404a3804a5809a480785c048505104403a3c04a3803a3403a30039380693403a3c04a3803a3403a300692c039200783c04830280149735a5335605a5a9625604a3e04a3d04a3c9513d039392a135039310592d0392994125039210485a500560583e0483d0582e0482d0582c048290482204821048200481a2701607a4b09a4a07a4707a460394b0b9470792f0692d0392b03929079270692503923039210484b0484a04847078460482f0582e0482d0381f0481b0481a04817078160381305a4b8e24a9e2479d2460394b781470592f6a12d0392b03929991279812503923039210484b4f0470582f3902d0482b04829930279202504823048210381f0481b260170381309b4a09a5d0894f0394b09947039430592f0392b09927039230884f0484b09847048430582f0482b09827048230381f0481b0a8170381305c5d0894f0694d0394b03949089470694503943039410884f0784d0484b04849088470784504843048410381f0481b250170381305a5d05a4505a3d0592f0592d0392b03929059270692503923039210582f0582d0482b04829058270782504823048210381f0481b0a8170381306a5f06a5e06a5308a520395f039530392f0592e0392d0c85f048530682f0782d0482b04829068270682504823048210381f0381b038170381307a5f07a5e07a5308a520b95f039530792f0692d0392b03929079270692503923039210485f048530482f0582e0482d0381f0481b04817038139045e0ea5f8f25e05a538e2528815f039530592f6912d0392b03929129278d12503923039216205f048530582f3802d0482b048290a8278c02504823048210381f0481b240170381306b5e09a5b05a5909a5305a51039350392f039230985f0785d0485b04859098570785504853048510a82f048230381f0381b038170381305a4b05a4a05a4709a4605a3d0394b039470393d0484b460470582f0582d0482b04829058270782504823048210381f0381b038170381303d6d06a5e0da5d06a5c0da5a05a5905a580da560ea5512a5406a5205a5105a50039610392d0392903925039210d85d0485914855048510b82d048290b8250482107b4f09b4d07b4707b4507a4b05a4907a4305a4114a3b03943039410393b039370392f039230484f0684e0484d0483b048370482f048230381b0381a03817038160381303c5d06b4f8534d0fb478a3450da4b8924906a436a2418823b039510393b039370392f6712e03923039220684f2304d0484b048490c8478704504843048410483b450373602f048230381f0381b038170381306c5d06b4606a4b05a4906a4305a410394706946039450392f039230684f0684d0484b04849068470784504843048410a82f048230381f0381b038170381305b5006d6d06d6c03c5e06b6d8126106a597725184239722310396d03949048610a85d048590685504851098450a83d048390a835048310381d0681506b5d08a5108a3b05a3908a3305a310395d0392f03923048510883f0783d0483b04839088370783504833048310d82f048230381f0381b03817038137636006a6806a6409a540692405b5c03b4806a44 16 65535 6 63 11 2047 20 1048575
def cc_63_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa357574770dd063003 0x171e82d2f05a5a074ac0e9482d2706a4a0748c0e9082c2f0585a090ac121482c270784a0908c121081c1f048366005c0e098364b05c920d90c172081d4f06a9c075340e9781d230689e0f1341225824490688e0d1141221824410c85e0908c0e0f81c1b0382e0704c1f2582e4907c860b9041ea78354d03a96075241ea38354503a86075042e9781d230489e0f13812268242f048460707c120d82417038261b92e9124846438e483208e422a7c294d03a960752446a3d194503a8607505b09781d230889eb81341225824490a88f441141221824413b05e0908c0e0f8241b2f02e0704c0f2c01d2806a4809960121403c24 12 4095 5 31 10 1023 19 524287
def cur_63 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_63_5 (Nat.sub p 160)) (cc_63_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_63_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_63_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_63_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_63_0 p) (Nat.blt p 32)
def f_63 : Nat → Nat × Nat := unpackForestF 0x51249a228b4411405a7cf95d9f0bb2491e49234d35a9a4ad340f64893c9125946b52895a509eca1259204f240940521c645e8c4bd1894a3092c6025014770ed161d24c3a3b8708a0253dba2f422396e8a6dd149e6b0bca5e794baf2971f42e3ca557948af4511e4933725372ac4ed581c9b13926e734b8e4989b921b72416f4a6dc134049bb345f664bccc949992533246662bccc0940497af3455e492bc8ed78a2b02595e26ebc4bc04279ec5e5b4727b14cf62928561504bca0975412e2a15c504aaa091544a2280263d4a69358936b024b62494dc9497125311ea433d4828c964f4afa22533d29a829710526202533d26a7c9b8f49780837328be64978c9291924a3248c6457cd537191473224a64178041798359028be4e8e89d1c93a382b6b04e8d89c9b140242706c04d4c95b70134b024bc4318484a701253024a43cd4c09250cc501b4b83294c6520012460247c23188563008b62112dc244f044b101233024641a9703494062530228c12970249401a53052980a4f0140c021430306804118040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_63 : dagCheckRootsV4 m_63 g_63 ep_63 165 bds_63 (dagTraceF m_63 s_63 9 f_63) (cur_63 0) s_63 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_0 : treeBlockF 0 32 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_1 : treeBlockF 32 64 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_2 : treeBlockF 64 96 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_3 : treeBlockF 96 128 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_4 : treeBlockF 128 160 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_63_5 : treeBlockF 160 165 (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) = true := by decide +kernel
theorem nj_63_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_63_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_63_1 h1 h2)
theorem nj_63_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := block_join nj_63_1 (fun _ h1 h2 => treeBlockF_at nb_63_2 h1 h2)
theorem nj_63_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := block_join nj_63_2 (fun _ h1 h2 => treeBlockF_at nb_63_3 h1 h2)
theorem nj_63_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := block_join nj_63_3 (fun _ h1 h2 => treeBlockF_at nb_63_4 h1 h2)
theorem nj_63_5 : ∀ i, 0 ≤ i → i < 165 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := block_join nj_63_4 (fun _ h1 h2 => treeBlockF_at nb_63_5 h1 h2)
theorem nc_63 : ∀ i, 0 ≤ i → i < 165 → (dagCheckNodeV4 m_63 g_63 ep_63 bds_63 165 (dagTraceF m_63 s_63 9 f_63) cur_63) i = true := nj_63_5
theorem lb_63 : LowerBin m_63 s_63 g_63 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_63 kn_63 sub_63 gl_63 rc_63 nc_63

def m_64 : Nat := 0xffffffff00000000
def s_64 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_64 : Nat := 0x111111f00000000
def ep_64 : Nat := 0x100e000000000010000e000000000100000e0000000001111110000000000111111000000000
theorem epk_64 : ep_64 = edgePack 0xffffffff00000000 g_64 := by decide +kernel
def bds_64 : List (Nat × List Nat × Nat × Nat) := [(m_43, s_43, 6, g_43), (m_46, s_46, 6, g_46)]
theorem kn_64 : KnownBin bds_64 := by
  intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_43
  · exact lb_46
theorem sub_64 : ∀ b ∈ bds_64, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_64 : ∀ b ∈ bds_64, canon b.1 g_64 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_64, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_64 : Nat → List (Nat × Nat) := fun _ => []
def f_64 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_64 : dagCheckRootsV4 m_64 g_64 ep_64 0 bds_64 (dagTraceF m_64 s_64 6 f_64) (cur_64 0) s_64 6 = true := by decide +kernel
theorem nc_64 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_64 g_64 ep_64 bds_64 0 (dagTraceF m_64 s_64 6 f_64) cur_64 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_64 : LowerBin m_64 s_64 g_64 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_64 kn_64 sub_64 gl_64 rc_64 nc_64

def g_65 : Nat := 0x111111f0117175f
def ep_65 : Nat := 0x606400000100e000016480010000e001600480100000e0106060a01111110011212000111111001141450
theorem epk_65 : ep_65 = edgePack fullMask g_65 := by decide +kernel
def bds_65 : List (Nat × List Nat × Nat × Nat) := [(m_63, s_63, 10, g_63), (m_53, s_53, 9, g_53), (m_56, s_56, 8, g_56), (m_57, s_57, 8, g_57), (m_59, s_59, 8, g_59), (m_61, s_61, 8, g_61), (m_60, s_60, 8, g_60), (m_62, s_62, 8, g_62), (m_55, s_55, 8, g_55), (m_21, s_21, 7, g_21), (m_54, s_54, 6, g_54), (m_58, s_58, 6, g_58), (m_20, s_20, 5, g_20), (m_24, s_24, 5, g_24), (m_64, s_64, 7, g_64), (m_23, s_23, 5, g_23), (m_22, s_22, 5, g_22), (m_45, s_45, 7, g_45), (m_46, s_46, 6, g_46), (m_0, s_0, 4, g_0), (m_40, s_40, 5, g_40), (m_5, s_5, 4, g_5), (m_47, s_47, 7, g_47), (m_26, s_26, 5, g_26), (m_31, s_31, 5, g_31), (m_25, s_25, 5, g_25), (m_29, s_29, 5, g_29), (m_32, s_32, 5, g_32), (m_43, s_43, 6, g_43), (m_27, s_27, 5, g_27), (m_30, s_30, 5, g_30), (m_28, s_28, 5, g_28), (m_37, s_37, 5, g_37), (m_1, s_1, 4, g_1), (m_38, s_38, 5, g_38), (m_4, s_4, 4, g_4), (m_35, s_35, 5, g_35), (m_39, s_39, 5, g_39), (m_49, s_49, 5, g_49), (m_33, s_33, 5, g_33), (m_34, s_34, 5, g_34), (m_36, s_36, 5, g_36)]
theorem kn_65 : KnownBin bds_65 := by
  intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_63
  · exact lb_53
  · exact lb_56
  · exact lb_57
  · exact lb_59
  · exact lb_61
  · exact lb_60
  · exact lb_62
  · exact lb_55
  · exact lb_21
  · exact lb_54
  · exact lb_58
  · exact lb_20
  · exact lb_24
  · exact lb_64
  · exact lb_23
  · exact lb_22
  · exact lb_45
  · exact lb_46
  · exact lb_0
  · exact lb_40
  · exact lb_5
  · exact lb_47
  · exact lb_26
  · exact lb_31
  · exact lb_25
  · exact lb_29
  · exact lb_32
  · exact lb_43
  · exact lb_27
  · exact lb_30
  · exact lb_28
  · exact lb_37
  · exact lb_1
  · exact lb_38
  · exact lb_4
  · exact lb_35
  · exact lb_39
  · exact lb_49
  · exact lb_33
  · exact lb_34
  · exact lb_36
theorem sub_65 : ∀ b ∈ bds_65, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_65 : ∀ b ∈ bds_65, canon b.1 g_65 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_65, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_65_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf10cf56677867ba04dc816dc133b679413c28f5d67ee0176f02b740d944e956b401598cec58de0f3af7a06c5f3149d5d5a982d478920078cf624eb21760042f001400001 0x4a3f0128ec04a370128cc0693f01a4ec0693701a4cc0492f0124b80692d0460fc0e83b0460dc0e8330120bc0482e0120ac0482701208c0482201a07c0681b01a05c06813050d642934900ed1404a6101296404a4901291404a3f0128ec04a370128cc0695501a5240694801a5141f14401a4fc0693b01a4dc069330124bc0492e01a4b41e04801208803d6d00f17c03c5d00f16c03c5702315403c5300ed8403b4f00ed2c03b4700ed0c03a5f00e97403a5b01296403a5701295403a5300e94404a4f01292c04a4701290c03a3f00e8ec03a3900e8dc03a330128c40696d00e57c0395d00e56c0695900e55c0695500e54c0395101a53c0694b01a51c0694300e4fc0393b00e4dc039330124bc0492e01a4b4048220271b008c64048df009b5c022d6009b50022d6009b500129b01a26000f1b403c5f04d16c03c5702714c03b6d026d7c1b35b022d6819357022d5809b5301298404a5f01296c04a5701294c04a4f00e92c04a4900e91c04a4301290404a3f0128f404a3b0128e404a370128d404a330128c40695f01a56c0695701a54c0694f00e52c0394701a50c0693f01a4f40693b01a4e40693701a4d40693301a4c40492f0124b80692d01208809b5f026d4c03a5f00e94c03a3f00e8ec03a3700e8cc0495f01254c0493b0124e40392f00e4ac0392900e49c039230124840481200ed7c03b5301297c04a5300e8fc03a3b00e8dc03a3301a57c0695300e4fc0393b00e4dc039330124bc0492e01a4b40985f02614c0383b0120bc0482e0120ac0482701208c0482201a07c0681b01a05c068130271b803b6f00ed8c03b5900ed1404a6f01298c04a4901291403a3f00e8ec03a3900e8dc03a330128c40696f01a58c0695501a5240694801a5141714400e4fc0393b00e4dc039330124bc0492e01a4b41604801208803c55022d5404a6101296404a390128c40693d01a4d40492e01a4b4048220491f008b64022d5008d6d0231b403c5d048d8404a6101297404a5901295404a5101292404a4101a5b40695d01a5640695501a5440492e01a4b4048220235bc08d6e05158803c6f04d18c03c5d00f15c03c55022dbc1136e022d8c08b6200ed5c03b5600ed5404a6f01298c04a5b01296404a5701294404a4f00e92c03a4701290c04a3f0128f404a3b0128e404a370128d404a330128c40696f01a58c0695b01a55c0694f00e52c0394701a50c0693f01a4f40693b01a4e40693701a4d40693301a4c40492f0124b80692d01208808d6d00f1b408c5a00edb403b5900ed4404a6101293404a4901291404a4101a5840695d01a5540694d01a5240694501a5040492e01a4b40482202317c03b5f00ed4c03b4b00ed2403b4105697c15a5302292c04a4700e8fc03a3700e8cc0695f01a54c0694d01a52c0694701a5140393f00e4ec0393700e4cc0692f01a4b40392b00e49c0392500e48c03d6f00f5b803d6303d58808c6f00f17c03c5e02317403b6f00ed8c03b4b00ed2403b410129bc04a6300e97c03a5e01297404a5c00e96c03a5900e95c03a5500e94c03a520129440e25001292c04a4700e8fc03a3b00e8dc03a3301a5bc0696300e57c0695d00e56c0395900e55c0395500e54c0695101a5340694b01a51c0694500e4fc0393b00e4dc039330124bc0492e01a4b4048220275b803c6f02718c03c55026db808b4e0129bc04a6301296404a4f00e92c04a4900e91c04a4301290404a390128d40696f01a58c0694f00e52c0394701a50c0693901a4d40492f0124b80692d0120882a45f07514c1c35f060d4c1534f040d2c0d347030d0c04a5f01294c04a4f01292c04a4701290c04a3f0128ec04a370128cc0695f01a54c0694f01a52c0694701a50c0693f01a4ec0693701a4cc0492f0124b80692d01208803d6f00f5b403d6b00f5a803d6701b59803d6501b59003d6302b1bc09c6b02b19c09c6300f17c03c5b00f15c03c5300edbc03b6b02ada803b6900ed9c03b6600ed8c03b6100ed3c03b4b00ed1c03b4301698c03a5f00e96c06a5900e95c03a5300e94404a4f01a92c04a4701a90c03a3f00e8ec03a3700e8cc0496300e57c0395b01e5640395700e54c0395101653c0794b01651c0794300e4fc0393b00e4dc039330164bc0492b01249c03c6d00f17c0bc5b00f15c09c5301adb406b6c026d7c0bb5b022d680bb57022d5809b5302ad3c0ab4e02ad3404a5f01a96c04a5701a94c04a4f00e92c03a4701a90c06a3b01a8e40595f01e56c0595701e54c0594f00e52c0394701e50c0793b01e4e40592f0124ac0492701b5b40ac5f02317409c5b03315c08c5502714c0a36d02ad7c03b5d03ed6c0935903ed5c03b5502ad4c03351026d3c0cb4b032d1c09b4301a98405a5301694404a4f01a92c04a4701a90c04a3f01a8ec04a3701a8cc0796101254c0495101653c0794b01651c079430164fc0793b0164dc079330164bc0492b01249c03c6d0271a403c6502318408c5902714408b6e022db408b6c022da809b69026da008b66026d9409b64022d8808b61022d8008b5a022d6408b58022d5809b5101ad3806b4d0129b406a6901299406a6101a92406a4100e8f405a3900e8d405a310165b4079690165940796101e5240794100e4f40493900e4d40493101ad3806b4d01a92406a4100e8f405a3900e8d405a3101e5240794100e4f40493900e4d4049310360f40e8390460d40d83102f1a40bc5902f16003c5500f1500bb69022da00bb5902ed600db55056d5006b4e01ad3406a5901295406a4901a90403a3d0168e403a350168c4079590165540794901e5040393d0124e4039350124c40605802b5b40ac5f02317409c5b02b15c08c5502714c0ab6101ad4c06b5100ed3c0bb4b00ed1c09b4300e97c03a5d01a96c06a5901295c03a5501a94c06a5101293c06a4b01291c06a430128fc03a3b00e8dc06a3300e57c0395d01e56c0795901655c0395501e54c0795101653c0794b01651c079430164fc0393b00e4dc079330164bc0492b01249c03c6d00f17c0bc5b00f15c09c5302adb409b5f02ad6c08b5a02ad5c08b56026d4c0ab4f02ed380ab4d01297c06a5b01295c06a5301293c03a4b00e91c06a430128fc04a3d01a8ec05a390128dc04a350168cc05a3101657c0795b01655c0795301653c0394b00e51c079430164fc0593d01e4ec049390164dc059350124cc049310164bc0492b01249c0756f01558c03c6f02f18c03c5f02f16c03c5702f14c0db6f010db80bb6300cd8815b5f02ed6c08b5a056d5c08b5602ed4c06b4f01ad3806b4d0129bc06a6301297c06a5b01295c06a5301293c03a4b01a92403a4701a90c06a410128fc03a3d01a8ec05a3900e8dc03a350168cc05a310165bc0796301657c0795b01655c0795301653c0394b01e5240394701e50c079410164fc0393d01e4ec0493900e4dc039350124cc049310164bc0492b01249c4f56f10158c3e46f0e518c3645f0c116c2d4570ad14c04b6f01ad8c04b5f01ad6c04b5701ad4c04b4f01ad2c04b4701ad0c05a6f01e98c05a5f01e96c05a5701e94c05a4f01e92c05a4701e90c05a3f0168f404a3b0128e804a370128d805a3502c8d00696f0205b80696301a5880695f01a56c0695a01a55c0895601a54c0694f0085380694b00e5280694700e5180694301a5080593f0164f80593d0124bc0492e0124b62245f87d14e1e35f80cd4e0134f7f0d2dfa3477e4d0df325f7a894de824f77892dd124773c90dc323f6f48edb32376a08cd9415f5f054d7114f56452d3b1474c050d1413f4044ece61373244cca712f2144ac5012700448c0003f 17 131071 7 127 11 2047 22 4194303
def cc_65_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6ed71c378b07bd90d2d85e762cd4d493b971b48a5e3a171b048354baae178baa430451a15d988b462bb409d802c4416000b00058002c00110a08800440022000d08000d 0x3e7d0f5bc3d6d0f5ac3d67235943d630f1c43c5f0f16c3c570f14c3b6f0edb43b6b1ada43b6712d943b630ed844b5f1ad6c4b571ad4c3b4f0ed2c3b470ed0c3a6f0e9b43a6b1e9a43a67169943a630e9845a5f1e96c5a571e94c3a4f0e92c3a470e90c5a3f168f44a3b128e84a37128d85a35708d0697d285f0396f0e5b8396d0e5b0396b0e5a869691a5a039670e5986965fc59039630e58839610e580695f1a56c695a1a55c89561a54c394f0e538394b0e52839470e51839430e508593f164f8593d124bc492e124b49d7c235d3348c271b1b2342a57069584255069502253069488651069401ada06b641ad808c68271804b7c1adc05a7c1e9c19234f05f06978225d0697022590a94c1a52109441a5003c6d0f17d0c5b0f15c9c5326d7d0b5b22d690b5722d589b530ed2c3b4a1297c6a5b1295c6a531293c3a4b0e91c6a43128fc4a3d168ec5a39128dc4a351a8cc5a311657c795b1655c79531653c394b0e51c7943164fc593d124ec4939164dc59351e4cc4931164bc492b1249c3d7d0f5bf456b0f59c9d630f1f49c6ff51ac8c6aed19c8c662718c4b6f1adac4b671ad8c4b5f0ed6c3b571ad4c4b4f12d346b4b1ad244b4712d146b431ad045a6f1e9ac5a671e98c5a5f0e96c3a571e94c5a4f169347a4b1e9245a47169147a431e9045a3f168f44a3b128e84a37128d85a35608d0696f1a5ac696a1a59c89661a58c695f2e578395b0e56839570e55869531a548694f2a538694d0c530694b1a52869491a5206947425186945e851069431a50869411a500593f164f8593d124bc492e124b49c6f271b89c63271883b6f0ed8c3b4f0ed343b4b0ed243b470ed143b430ed044a6f1a98c5a4b169243a3f0e8ec3a370e8cc596f1e58c494b12524393f0e4ec39370e4cc592f164b4492b124a849271249859255c4903c6f0f18c4b6f1ad8c3b4f0ed2c3b470ed0c5a6f1e98c3a4f0e92c3a470e90c5a3f168f44a3b128e84a37128d85a35588d0696f265b869631a588394f0e538394b0e52839470e51839430e508593f164f8593d124bc492e124b4986f2618c384b1a0fc483b120dc68331e0bc582b1609c78231a07c681d1a06ce8191a05d18151a04c6811275f83c7f0f1cc3c690f1544b7f1adcc6b5912d543b4f0ed2c3b470ed0c5a7f1e9cc7a59169543a4f0e92c3a470e90c5a3f168f44a3b128e84a37128d85a35548d0697f265f869731a5c869652259069591a5606955e0550394f0e538394b0e52839470e51839430e508593f164f8593d124bc492e124b770580f5948c65168f44a3a128d85a35508d0b95e0e56839561a548894e1a534894c1a52889461a51579441a508593e164f4492e124b7358c231d132342257069585e55069502e53069484251069402319122342a5310944239f48d7d0f5b7347112db46b6912d946b61169b47a69169947a61168f44a3a128d85a35448d0697d2a5f0a96e1a5b4a96c1a5a869691a5a0d9661a594d9641a58869611a580695a22558b94e0e52839461a508593e164f4492e124b48d6f235b97d620f1bd7c630f1743c570f1557b6f2adb97b632ad886b5b0ed683b570ed583b4b0ed283b470ed186b43129bc6a631a96c4a571293c3a4b0e91c6a43128fc4a3d168ec5a39128dc4a351a8cc5a31165bc79631e56c59571653c394b0e51c7943164fc593d124ec4939164dc59351e4cc4931164bc492b1249c8e7f239fb56720f5ff45730f5b43d670f5948c7fc91f88c73231c83c670f1983c6512dfc6b731adac4b6712d7c3b5b0ed5c6b5312d3c4b4d1ad2c6b4912d1c4b451ad0c6b41169fc7a731e9ac5a671697c3a5b0e95c7a531693c5a4d1e92c7a491691c5a451e90c7a41168fc5a3d128ec4a3a128dc4a36168d502341a5fcc97e1a5cc69721a5ac696a1a59c89661a57cb95e0e56c395a0e55c39561a54c69521a53c894e1a534894c1a52c694a1a52469481a51c89461a51711441a50c69421a5046940164fc593e164f4492f124b8492d239f43d7d235a83c7d0f1a43c611adc44b5d1ad644b551ad447a71169747a59169547a51168f44a3a128d85a353c8d069711a5c0696d1a5a889661a59489642a578695d2a570695a1a56469584255869554255069521a54469500e538394a0e5183942164f8593d124b8492d575bcad6e5758cad62231bc8c5f231746c571b1543b6f0ed8c3b5b0ed643b570ed4c3b510ed2c4a6f1a98c3a5f0e9743a5b0e9643a570e9545a53169446a4b1291c3a3f0e8ec3a370e8cc596f1e58c395f0e574395b0e56439570e554495312544794b1651c393f0e4ec39370e4cc592f124ac49270f9fc3e7e0f9cef672235fc3d6f0f5b88d6d0f1fc3c730f16c3c590f1444b7f1adcc3b6f0edb84b6d12db03b6b0eda43b670ed943b630ed886b611ad806b5b12d5c3b4f0ed2c3b470ed0c5a7f1e9cc3a6f0e9b85a6d169b03a6b0e9a43a670e9943a630e9887a611e9807a5b1695c3a4f0e92c3a470e90c5a3f168f44a3b128e84a37128d85a35348d0697f325f869731a5c8396f0e5b8696db85b0396b0e5a839690e5a039670e59839650e59039630e58869611a580695d1a56c695a1a55c89561a55489540e53c394e0e52c394a0e51c39460e50c3942164fc593e164f4492f124b8492d275b83c6f2718c3c5526dbc9b6e26d8c9b6222d3c8b4e0ed2c3b4a0ed1c3b461ad0c6b42129bc6a631293c3a4b0e91c6a43168ec5a39165bc79631653c394b0e51c7943124ec4939164bc492b1249c9e7e0f5fc9d730f5949c7e231784b7f1adcc4b5f0ed6c3b571ad4c6b4912d145a7f1e9cc5a5f0e96c3a571e94c7a49169145a3f168f44a3b128e84a37128d85a35308d0697f265f869731a5c8695f2e578395b0e56839570e55869531a54869491a5206945b0510593f164f8593d124bc492e124b48b5f0ed748b5b26d648b570ed548b5322d448b4b22d248b4726d044a5f129744a5b129644a57129544a53129444a4b129244a47129044a3f128ec4a37128cc695f1a574695b1a56469571a55469531a544694d1a52c69471a514693f1a4ec69371a4cc492f124b8692d120884a61129644a4d129144a3d128e44a35128c4694d1a514693d1a4e469351a4c4492e1a4b44822231808c5812532614094102326c1a9522128840a2823f9c8ee4237808cc495112524493b124e4492f124ac49271248c4812 17 131071 7 127 11 2047 18 262143
def cc_65_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf598f4ac76189a792cf09e3c7add834e41a0cccbe923c46fb466d21312ad4b7c7b55335499210c8026204304196c2cb6005b002d0116604b2025489234e0b6c82f58002f 0xad6d0ac5f08c5d09c5b0ac5708c5509c530ab6104b5304b5103b4f0bb4b03b4709b4304a5f04a5d04a5b03a5904a5704a5503a5303a5104a4f04a4b04a4704a4304a3f03a3b03a3704a330595f0595d0595b03959059570595503953039510594f0594b05947059430593f0393b03937059330492f0492b0492303c5f0bc5b03c5709c5304b5f04b5b04b5704b5304b4f03b4b03b4704b430aa6d09a5f0aa5b08a5a0aa5708a5609a530aa4f0ba4e0aa4d04a3f04a3e04a3b04a3a04a3704a3604a3304a320595f0595b05957059530594f0394b03947059430493f0493b049330592f0592d0592b05929059270592505923059216556f6356303c6f6246e0bc636146203c5f6045e0bc5b03c570bc535f45204b6f04b6304b5f04b5b04b5704b5304b4f04b4d03b4b03b4704b4504b430da6f5e26e0ba635d26215a5f0ba5b08a5a15a5708a560ba5304a4f04a4e04a4d03a3f03a3e04a3b04a3a04a3704a3604a3303a320596f059630595f0595b05957059530594f0594d0394b0394705945059430493f0493b049330592f0592d0392b039290592705925059230392104a4d04a4504a3d04a3904a3504a310594d059450593d0593905935059311284d128451283d0e839128350e83112b510eb4926a3f26a3b26a3726a330493f0492f0492b04927049230583f0582f0582b05827058230481f0481b0481312b595b34903b4504a4904a4504a3f04a3b04a3704a3305949059450593f0593b05937059330492f0492b049230e8610e8590e8490e848128455a0441283f0e83b128370e8330482b0581b03d6d03c5f03c5d03c5b03c5708c5503c5303b6103b4f03b4b03b4703b4303a5f03a5d03a5b04a5903a5704a5503a5303a5104a4f04a4b04a4704a4303a3f03a3b03a3703a330395f0395d0395b05959039570595503953039510594f0594b05947059430393f0393b03937039330492f0492b049230385f0385d0385b0e859038571c85503853038510984f0e84b12847098430383f0383b03837038330482b0581b03c6d03c5f12c5b03c5709c5303b6d09b5f12b5b08b5a12b5708b5609b5304a5f04a5b04a5704a5304a4f03a4b03a4704a4304a3f04a3d04a3b04a3904a3704a3504a3304a310595f0595b05957059530594f0394b03947059430593f0593d0593b05939059370593505933059310492f0492b049230985f0e85b12857098531c84f0384b038470e8431c83f1c83d0e83b0e8391c8371c8350e8330e8310482b0581b09b5f09b5303a5f03a5303a3f03a3b03a3703a330495f049530493f0392f0392b03927039230585f058530583f0382f0382b03827038230481f0481b0481309c6e03b6f03b6303b5903b4504a6f04a6304a4904a4503a3f03a3b03a3703a330596f0596305949059450393f0393b03937039330492f0492b049230986f098630e8490e84812845560440383f0383b03837038330482b0581b09d6e03c6f09c6303c5509b6e08b4e04a6f04a6304a4f03a4b03a4704a4304a3904a350596f059630594f0394b039470594305939059350492f0492b049230986f098631284f0384b038470e8430e839128350482b0581b12d6f12d6303c6f1cc6303c5f12c5b03c5712c531cb6f1cb6e1cb631cb6212b5f12b5b08b5a12b5708b5612b530eb4f0eb4e0eb4d04a6f04a6304a5f04a5b04a5704a5304a4f03a4b03a4704a4304a3704a350596f059630595f0595b05957059530594f0394b039470594305937059350492f0492b049230e86f1c86e0e8630e8620e85f0e85b0e85a0e857128560e8530384b0384a0e84903847038460e8430e8410383703836038350482b0581b12d6f12d6303c6f03c6e03c631cc6203c5f03c5b08c5a03c5703c5603c5303b6f03b6303b5f03b5b03b5703b5303b4f03b4e03b4d04a6f04a6304a5f04a5b04a5704a5303a4f04a4d03a3f03a3b03a3703a330596f059630595f0595b05957059530394f0594d0393f0393b03937039330492f0492b049230e86f0e8630e85f0e85b0e8570e8530384f0384e0e84d0383f0383e0383b0383903833038320e8310482b0581b12c5f594535835f573535534f12b4b12b475434304a5f04a5304a4f04a4b04a4704a4304a3f04a3b04a3704a330595f059530594f0594b05947059430593f0593b05937059330492f0492b049231c85f0e8531284f0e84b128470e8435303f0e83b520370e8330482b0581b8456f805637e46f794637645f6f45b6c4576a45304b6f04b6e04b636636204b5f04b5b08b5a04b5704b5604b5304b4f04b4e04b4b03b4a04b4703b4604b435c34204a6f04a6304a5f04a5b04a5704a5304a4f04a4b04a4704a4304a3f04a3e04a3d0596f059630595f0595b05957059530594f0594b05947059430493f0493e0593d0492f0492e0492b049290492304922059210b120048325103008c6f03c6d08c6b09c6908c6703c6508c6308c6108c5b08c5908c5709c5104b6f04b6d06b6b06b6904b6704b6506b6306b6106b5b04b5704b4f06b4b04b4706b4305a6f05a6d07a6b07a6905a6705a6507a6307a6107a5b05a5705a4f07a4b05a4707a4305a3f05a3d04a3b04a3a04a3704a3605a352a2340696f0896e0696d0896c0696b0696a069690696806967089660696509964069630696206961069600695d0695b0695a069570895606955089540694f0714e0694b0394a069470394606943069420593f0593e0593d0492f0492e0492d04b5d04b5504b4d06b4904b4506b4105a5d05a5505a4d07a4905a4507a4105a3d04a3a04a3605a35292340b95e0695d0b95c0395a039560695503954069520b94e0694d0b94c0694a06949069480f946069450f9440694206941069400593e0593d0492e0492d0bc5c4c35803b5428124483444c45c0bc5003b542712403b4c473402512408d7008d680bc5c03b4c4634004a5c05a500595c04950241244a0504834c4704023124211240bc58464544537c06b6403b5c06a380793820124440384d34f03b4d4b34b0bb494934703b45433430bb4105a4b05a4904a3f06a3b04a3706a330494b049490593f0793b05937079330592f0592d0492b0492a0492704926059251f12404b4f06b4b04b4706b4305a4f07a4b05a4707a4305a3f05a3d04a3b04a3a04a3704a3605a351e2340694f0614e0694b0394a069470394606943069420593f0593e0593d0492f0492e0492d1184f0e84b118470e8430683f0483b04837068330782f0582b05827078230681f0681d0681b0e81906817118150681306811354694e45903c5506b5904b5504b4f06b4b04b4706b4307a5905a5505a4f07a4b05a4707a4305a3f05a3d04a3b04a3a04a3704a3605a351d2340696508964069590695806955421540694f0514e0694b0394a069470394606943069420593f0593e0593d0492f0492e0492d410580dc5f08c5d09c5b0dc5708c5509c5303b5303b5103b4f03b4b03b4703b4303a5f03a5d05a5b05a5903a5703a5503a5303a5104a4f06a4b04a4706a4303a3f03a3b03a3703a330395f0395d0495b04959039570395503953039510594f0794b05947079430393f0393b03937039330592f0492b04927 17 131071 7 127 11 2047 20 1048575
def cc_65_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1b7a7d929ea1a730f96ebe2be086691fa3f76cf9d88572875c2106f429a62e62cd95a6250abd253b3db74e5a231ef0bb98272f889a61cab859b213e50419c0b0ac16ab030540018 0xf9f41eb783d6d07ad60f59c46b283d63078e20f17c1e2d83c57078a60edbc1db703b6d076d80edac1db504b69fe6d00ed9c1db304b65096c80ed8c1db103b61076c012d7c25ad88b5a096ae12d5825a983b4f0769c0ed2c1da503b49076900ed1c1da303b430768412d0711a003a6f074da0e9ac253483a67094ca0e98c1d3084a5f094b61295c252983a4f074960e91c1d2184a3f0947c128f41cb78396d072d6165a41cb385965072c60e5842caf8595b0b2ae1654c1ca78394b0728e0e50c249f8493e0b27a124bc24970492b092521248c24910592138240120cac01809d7c11ae9c92304e360ab80116f00eda05db004b5c216b012d5055a804b4c4369012d1045a01b12025060231a04e3004a4c0948812900d09808c68138c02ae0025be08b78096e9f0dc01dac0bb500969842d2025a20ab40322404a0c01e2f90c5b078ae2714c25af84b5b096ae12d4c25a783b4b0768e12d0c4d2f90a5b114b44295c452b09a530748e0e918251f84a3e09476128e8251b84a3609466128c82caf8595b0b2ae1654c2ca78394b0728e1650c249f8493b09266164bc2c968592b0b2521649c2c92859230b2420f5f41eb7f356b07ace2758c1e3e89c6ffa8d6231abda3388c66138c612dc741b804b6f096d622da825b384b66096c612d7c25af03b5b076b412d641dac03b57076ac12d4c5da904b51c26a012d3c25a704b4d0969812d2c85a504b49f469012d1c25a304b450968812d0c55a104b41ba680129bc253584a67094c61297c1d2d83a57094a61293c252684a4b094921291c252284a4309482128fc251f04a3d0b2de165ac2cb3859630b2be0e56c1cab859530b29e165342ca5859490b28e165142ca1859410927e124f82c9e8492f0925c124ac2494849230924416484c09004832ae0600f1bc1e3183c59096de12d8c1da783b4b0768e0ed0c4d3789a6e134c6269881d2783a4e074960e9281d2383a46074860e908251d84a3a0b2de1658c1ca78394b0728e0e50c249f8493b09266164bc2c96958221d0400f1bc1e3184b6f096dc12d8c4db103b4f0769c0ed2c1da503b470768c0ed0c1da104a6f094c60e93c1d2583a4707486128fc251f04a3d0b2de1658c1ca78394b0728e0e50c249f8493e0b27a124bc24970492b092521248c2491059212c240261bc4c318384b0907e120f88c1e9183c09076120e4241b8483509066120c874188e8300905e120ac2413848230b03e1606c2c0b8581313afc0f1fc1e3983c69078aa12dfc25bf04b73136e412d67c1ac04b55096a80ed3c1da703b4b076940ed241da403b470768c0ed0c1da104b41c0680129fc253984a590d4b012954252a03a4f074960e91c1d2184a3f0947c128f42cbf859730b2b21e5602caa859540729e0e52c1ca3839430927e124f82c9e8492f0925c124ac2494849230924416484a8907705809065540c01d2d03a561149412918d41103d65118ca12dc465b804b69ea6d012d781dad03b56176a412d3845a504b492f69012d1845a104b4111680128f8251e8493e0b27a124b82494849220b24250480241912830e4b18231d065c008b78076d02ed8025ae17b58096a822d4025a610b48096882ed00989012830118c836de055b808b68076b02ed4085a40ab40242404a0c0473e88d7d07adbc91c425b88ab70096dc12db425b60db6a096d236da025b304b65096c82ad8825b08ab60116b412d6445ac04b56096a212d381da503b4617684129b4253484a65094c2128f8251e8596d0b2d2165942cb08493e0b27a124b82494849220b2424448024191283011ade235b8beb103c6f2f8c60f15c25b784b63096b612d5c25a783b4b0768e12d0cbd378aa6e2f4c62a9881d2d83a5a094ae0e958252783a4b074940e91c1d2304a3f0947c128ec251d04a370946c128cc25190596f0b2c61656c2cab8594f072960e51c2ca18493f09276124cc2c978592d0b256164a42c93859250b24616484473f88e7ee8ce40f5ff9ab983d6d07ace0f594463ff147e118e6231c81e3383c66078ca12dfc25bf04b73196e412dac45b504b69116d012d9c25b304b61096be12d781dad83b5a076ae0ed5825a98bb520969e12d3825a684b4c0969622d2825a4f03480968e12d1825a284b440968622d0825a088b40094fe129cc253584a67094be0e96c1d2b84a530949e12934252584a490948e12914252184a410947e128f8251e8597f0b2e6165ac2cb38595f072b60e55c2ca98594f0b29a1652c2ca4859470b28a1650c2ca08493f0927c164f424978492e09256124a42491849220b2424048024191283011cfa0f5f446b503c7d078d20f18425b88ab70116d412d9825af04b5d096b842d6825ac90b58096ac12d5425aa0ab52096a22ad401da703b4a0768c0ed08253884a5d094b212954252884a3e0947a165c42cae859590b2aa16544249f0593d0925c124a42491059211e240120c8941808d6f078de0f18c1e2d83c59078a212dbc25b184b5b096ae0ed3c1da583b4707686569bc553715a63154c42296c452d04a57094ac0e93c1d2703a47074860e9081d1f83a3e09476128e81d1b83a36074660e8c82cb7859630b2b61655c1ca78394b0728e0e50c249f8493e09276124e42499849320b262384c02c978592d072560e4a41c9383925072460e4841f3f83e7e07ce7b99c846bf83d6f07adc235b41e3f83c73078b60f1641e2884b7f096fc12dcc65b903b6f076dc12db425b603b6b076d40eda41db403b67076cc0ed941db203b63076c412d8769b004b5b116b412d5c25ab03b4f0769c0ed2c1da503b470768c0ed0c1da104a7f094e60e9bc253683a6b074d20e99c1d3283a63094c21296c252b83a4f074960e91c1d2184a3f0947c128f42cbf85973072de165b41cb583969072ce0e5941cb1859610b2b61655c1ca78394b0728e0e50c249f8493e0b27a124bc24970492b092521248c2491059211a240120c8941809d6e078de2718c25b784b630969e0ed2c1da384b43134de269b84d3189a620949e129381d2583a4a0748e0e918452188a4209476128e82cb7859630b29e0e52c1ca3859430927e124ec24998592f0b25a279f81ebf89d7307aca271f8462f04b7f096fc12dcc4db904b69116d012d7c25af03b5b076b412d641dac03b57076ac12d4c5da904b51be6a012d2759a404b4509688129fc253984a5f074b60e95c252984a490948a128fc251f04a3d0b2fe165cc2caf8395b072ae1654c2ca4859450927e124f82c9e8492f0925c124ac2494849230924416484609004832a8060331a47e2c84b550969e12d2c25a384b43154ca12954252a0aa4f154962a91c552184a3b0b2aa1653c2ca5859470b286124fc249d849330b25e0f5bc66b583d6713ac6271bc56358ac67138c612dbc25b584b67096c612d7c1dad83b57096a612d3c25a684b4b0968e12d1425a189a6f154d62a99c4d318aa5f154ba0e96c1d2d03a57074ac2a954252984a4f0949a0e92c1d2504a470748c129141d2204a4309476165bc2cb5859670b2c61657c1cad839570b2a61653c2ca68594b0b28e165142ca18493f09276124cc2c9783c5f178b62f1681e2b8cc56138a626d7c5dad88b5a176ae22d584da98ab4f1569c2ad34252f84a5b094ae1294c252783a4b0748e1290c251b84a350b2be1656c2cab859530b29e0e52c1ca3859430b26e164d424978492b09247a5587423089c5f198b63315c4e2984b6d096be12d6c25ab84b530969e12d2c25a384b43094da2697c552d88a5a194ae229584d298fa4fce49c2a92c1d250fa470748c2a90ee92104a3b09474165b42caf8595b0b2ae1654c2ca78594b0b28e1650c249f8493b09266164bc2c9683c6d118d4271a44e3408c66078ca0f190463088c59138a22714025b684b69096ca12d8425a684b45114dc229b4453608a6a134d2269a0453309a65134c822988453088a60114b422964452c08a56134a212938252683a3e09474128d81d190596d0b2d2165942cb08594d0b28a164b41c94859250724212d3425a284a4e0949a0e8f8251d04a3607464165342ca28592d07252164941c908d84d2308a360b47414918251b0422f1a45e2c83c55096b212d5425a684b45174d2229a05d2c8ba581b4aa56950252704a4d0747c128e8251b03a320b2b2165542ca6859450b25a0e4a42c9283921c80b00f5b41e2f83c5b078ae0f14c1daf83b5d076b60ed5c25aa83b530969e12d2c25a384b43074ae0e9586d2a89a4f174963691c4d2183a3f094760e8dc1d198395f072ba0e56c1cab85955072a61653c2ca5859470b286124fc249d849330b25e0e4ac1c9383923078da2717c5e2d8bc57138a612d7c25ad84b57096a612d3c25a684b4b0968e12d1425a18ba6d134be2e96c5d2b89a530949e129341d1f84a3b0946e128cc2caf8595b0b2ae1654c2ca78594d0b2961651c2ca2859430927e124ec24998592f072561649c2c9189c6e096de12d8c25a289a6f134c6569141d1f84a3b0746e0e8cc2cb7859630b28a124fc249d849330b25e0e4ac1c938392313adc271b825b784b630968a269bc4d318ba550948a129101d1f84a3b0946e128cc2cb7859630b28a124fc249d849330b25e0e4ac2c9385923 18 262143 7 127 11 2047 19 524287
def cc_65_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8232c92fa775e8c239bcea54b592e4a468a918063326864d1eb5c754b1ba3662d797aa1584cd4f244e4b1242a468510c1c3ccc8dab12eb009d3b1c75c5a2f134683236060d00030 0x8c6809c6004b7c06b702397c0497808974049700a94c04948109440494003c5f10c5b03c5709c5309b5f10b5b08b5a10b5708b5609b5303b4b03b4a04a5f04a5b04a5704a5304a4f03a4b03a4704a4304a3f04a3d04a3b04a3904a3704a3504a3304a310595f0795b05957079530594f0394b03947079430593f0593d0693b06939059370593507933069310492f049270492303d7d03d6f9756b03d6709d6303c7d09c6f9f46b08c6a9e46708c6609c6304b6f04b6b04b6704b6304b5f03b5b03b5704b5304b4f04b4d04b4b04b4904b4704b4504b4304b4105a6f07a6b05a6707a6305a5f03a5b03a5707a5305a4f05a4d07a4b07a4905a4705a4507a4307a4104a3f04a3e05a3d04a3704a3504a3304a320496f0496b0496a0496708966049630495f0b95e0395b0395a039570395604953049520494f0a94e0494d8714c0494b0494a04949049480494710946049459d144049430494204941049400493704936049350492f0692e0492d09c6f09c6e09c6309c6203b6f03b6303b4f03b4d03b4b03b4903b4703b4503b4303b4104a6f04a6304a4704a4503a3f03a3b03a3703a330596f079630694b069490393f0393b03937039330492f0592d04927049250492303c6f03c6304b6f04b6303b4f03b4b03b4703b4305a6f07a6303a4f03a4b03a4703a4304a3f04a3e05a3d04a3704a3504a3304a320496f0996e04963049620394f0394e0394b0394a039470394603943039420493704936049350492f0692e0492d0986f098630384b0483f0483b04837048330782f0582b05827078230481f0481d0481b0e8190481711815048130481109d7e03c7f03c7303c6903c5504b7f04b7304b5904b5503b4f03b4b03b4703b4305a7f07a7307a5907a5805a5505a5403a4f03a4b03a4703a4304a3f04a3e05a3d04a3704a3504a3304a320497f0997e04973049720495904958049559b1540394f0394e0394b0394a039470394603943039420493704936049350492f0692e0492d9a05803d6508c6504a3e05a3d04a3504a320b95e0395a03956049520894e0494a089460494204936049350692e0492d9658c08c740895c0495817954049500b94c04948109440494008c6408e7d08d7d03d6d9647104b6d04b6904b6504b6105a6d07a6905a6507a6104a3e05a3d04a3504a320a96e0496d0a96c0496a04969049680d966049650d9640496204961049600495a089560b94e0394a039460494204936049350692e0492d08d6f03c6f17c6303c5717b6f0ab6e17b630ab6204b5b03b5a03b5703b5603b4b03b4a03b4703b4604b4304a6f04a6304a5b04a5704a4f03a4b03a4704a4304a3f04a3d04a3b04a3904a3704a3504a3304a310596f079630795b059570594f0394b03947079430593f0593d0693b06939059370593507933069310492f049270492308e7f08e7e9867203d7f9757303d6d03d6703d6508c7f9547e08c7308c7203c6703c6603c6504b7f04b7304b6b04b6704b5f03b5b03b5704b5304b4f04b4d04b4b04b4904b4704b4504b4304b4105a7f07a7307a6b05a6705a5f03a5b03a5707a5305a4f05a4d07a4b07a4905a4705a4507a4307a4104a3f04a3e05a3d04a3704a3504a3304a320497f0c97e04973049720496b0496a04967089660495f0b95e0395b0395a039570395604953049520494f0894e0494d0894c0494b0494a049490494804947089460494594144049430494204941049400493704936049350492f0692e0492d08e7d03d7d08d6a03c7d03c6903c6104b7104b5d04b5904b5504b5107a7105a5d07a5905a5507a5104a3e05a3d04a3504a320497d0a97c0496a089660a95e0495d0a95c0495a04959049581095604955109540495204951049500394e0394a039460394204936049350692e0492d15d6f0ad6e15d630ad6208c6f08c5f08c5d04c5704c5503b6f03b6303b5b03b5903b5703b5303b5103b4b04a6f04a6304a5f04a5d03a5b03a5903a5703a5503a5303a5104a4b04a4703a3f03a3b03a3703a330596f079630395f0395d0395b03959039570395506953069510794b059470393f0393b03937039330492f0492e04927049230492203e7f03e7e03e739267208d7f03d6f03d6e08d6d03c7f03c7303c5b03c5903c5104b7f04b7303b6f03b6e04b6d04b6c03b6b03b6903b6703b6503b6303b6204b6106b6004b5b04b5703b4f03b4b03b4703b4305a7f07a7303a6f05a6d03a6b03a6903a6703a6503a6307a6107a5b05a5703a4f03a4b03a4703a4304a3f04a3e05a3d04a3704a3504a3304a320497f0c97e04973049720396f0396e0496d9116c0396b0396a039690396803967039660396503964039630396204961049600495b0495a04957089560394f0394e0394b0394a039470394603943039420493704936049350492f0692e0492d03c6f09c6309b6f09b6e09b6309b6208b4f08b4e03b4b03b4a03b4703b4604b4304b4204a6f04a6304a4f03a4b03a4704a4304a3704a350596f079630594f0394b03947079430693b069390492f049270492309e7e03d7f09d7303d6509c7e08c5e04b7f04b7304b5f03b5b03b5704b5304b4904b4505a7f07a7305a5f03a5b03a5707a5307a4905a4504a3f04a3e05a3d04a3704a3504a3304a320497f0997e04973049720495f0b95e0395b0395a039570395604953049520494904948049458f1440493704936049350492f0692e0492d03c5f0bc5b03c5709c5309b5f0bb5b08b5a0bb5708b5609b530ab4f0ab4e0ab4d04a5f04a5b04a5704a5304a4f03a4b03a4704a4304a3704a350595f0795b05957079530594f0394b03947079430793b079390492f049270492304d6d0ac5f08c5d09c5b0cc5708c5509c530ab5f03b5d0fb5b8d3590fb5703b550ab538735109b4f0cb4b0cb4709b4304a6d04a5f04a5d04a4f04a4b04a4704a4304a3f04a3b04a3704a330796106953069510594f0794b05947079430593f0793b05937079330492f049270492303c6d09c6903c6508c6108c5909c5108b6e08b6d08b6c08b6a09b6909b6808b6609b6509b6408b6208b6108b6008b5a08b5604b4e04b4d04a6d04a6904a6504a6104a4d04a4504a3d03a3904a3503a310596d07969059650796107949079410393d06939039350693104b4e04b4d04a4d04a4504a3d03a3904a3503a3107949079410393d0693903935069310e8490d8410d83d0e839118350d8310bc690bc590bc5803c5503c540bb590bb580db5515b5404b4e04b4d04a5904a5504a4d04a4504a3d03a3904a3503a31079590595507949079410393d0693903935069318a0580ad6d0ac5f08c5d09c5b0ac5708c5509c530ab6104b5304b5103b4f0bb4b03b4709b4304a5f04a5d04a5b03a5904a5704a5503a5303a5104a4f04a4b04a4704a4304a3f03a3b03a3704a330596d0395f0395d0795b07959059570395507953079510594f0794b05947079430593f0393b03937079330492f049270492303c5f0bc5b03c5709c530ab6d09b5f0ab5b08b5a0ab5708b5609b530ab4f0bb4e0ab4d04a5f04a5b04a5704a5304a4f03a4b03a4704a4304a3f04a3d04a3b04a3904a3704a3504a3304a310595f0795b05957079530594f0394b03947079430593f0593d0793b06939059370593506933069310492f04927049238b56f8956303c6f0bc6303c5f0bc5b03c570bc530db6f8836e0bb638736215b5f0bb5b08b5a15b5708b560bb5304b4f04b4e04b4d04a6f04a6304a5f04a5b04a5704a5304a4f04a4d03a4b03a4704a4504a4304a3f04a3d03a3b03a3904a3704a3504a3303a310596f079630595f0795b05957079530594f0394b079490394707943079410593f0393d0793b06939039370393506933069310492f0492704923a656fa2563a046f9c4639945f9345b904578e45304b6f04b6304b5f04b5b04b5704b5304b4f04b4b04b4704b4305a6f07a6305a5f07a5b05a5707a5305a4f07a4b05a4707a4304a3f04a3e05a3d04a3704a3504a3304a320496f8c16e04963049620495f0495b0495a0495708956049530494f8614e0494b0394a049470394604943049420493704936049350492f0692e0492d08c6f03c6d08c6b09c6908c6703c6508c6308c6108c5b08c5908c5709c5104b6f04b6e04b6d04b6c04b6b08b6a04b6909b6804b6704b6604b6504b6404b6308b6204b6108b6004b5b08b5a04b5908b5804b5704b5604b5104b4f04b4e04b4b03b4a04b4703b4604b436534204a6f04a6d04a6b04a6904a6704a6504a6304a6104a5b04a5704a4f04a4b04a4704a4304a3f04a3e04a3d0596f0596d0596b05969059670596505963059610595b059570594f0594b05947059430493f0493e0593d0492f0492e0492b049290492304922059212a120048321283004b710fb7004b6908b6804b5e04b5d04b5c03b5a03b5604b5503b540bb5204b4e04b4d04b4c0fb4a04b490fb4804b4604b4504b440bb4204b410bb4004a5d04a5504a4d04a4904a4504a4104a3e04a3d0595d059550594d0594905945059410493e0593d0492e04929049220592129120048325b0307545904b4f04b4b04b4704b431aa4f0ba4e1aa4b03a4a1aa4703a461aa430ba4204a3b04a3a0594f0594b05947059430493f0493b049330592f0592d1a8220e82004b4f04b4e04b4b03b4a04b4703b4604b436434204a4f04a4b04a4704a4304a3f04a3e04a3d0594f0594b05947059430493f0493e0593d0492f0492e0492b049290492304922059211e1201184f0e84b118470e8430483f0483e1183d1183c0483b04839048370483504833048320e8310e8300482f0482b04827048230581f0581b0581705813744698345903c5504b716937004b6908b6804b598235804b5504b5404b4f04b4e04b4b03b4a04b4703b4604b436334204a5906a5804a5504a5404a4f04a4b04a4704a4304a3f04a3e04a3d059590795805955059540594f0594b05947059430493f0493e0593d0492f0492e0492b049290492304922059211d12081058048325903003c6103c5f03c5b03c5703c5304b5f04b5b04b5704b5303b4f03b4b03b4703b4309a5f0da5b08a5a0da5708a5609a5303a4f03a4e03a3f03a3e04a3b04a3a03a3703a3603a3303a320595f0595b05957059530394f0394b03947039430493f0493b049330592f0592d0392b0392903927039250392303921 18 262143 7 127 11 2047 20 1048575
def cc_65_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb035eaf23a48ea77b59ba4a698a9a40656268f0d20e5c7e0b1dd366b9799da1610cd7224570b1472a4f4512f1c458c8fdb137700c03b25f4483a81dc645eb1124ac31af0195c000c 0x3d7d03d6fb956b03d6709d6303c7d09c6fc146b08c6ac046708c6609c6304b6f06b6b04b6706b6304b5f03b5b03b5706b5304b4f04b4d06b4b06b4904b4704b4506b4306b4105a6f05a6b05a6a05a6708a6605a6305a5f0ba5e03a5b03a5a03a5703a5605a5305a5205a4f0aa4e05a4da924c05a4b05a4a05a4905a4805a4710a4605a45bf24405a4305a4205a4105a4005a3f06a3e05a3d0596f0596b05967059630595f0395b03957059530594f0594d0594b05949059470594505943059410493b0493a059390493704936059330593104927049260492509c6f09c6e09c6309c6203b6f03b6303b4f03b4d03b4b03b4903b4703b4503b4303b4104a6f06a6306a4b06a4903a3f03a3b03a3703a330596f0596304947049450393f0393b03937039330492b0492a04927049260592303c6f03c6304b6f06b6303b4f03b4b03b4703b4305a6f09a6e05a6305a6203a4f03a4e03a4b03a4a03a4703a4603a4303a4205a3f06a3e05a3d0596f059630394f0394b03947039430493b0493a05939049370493605933059310492704926049250986f098630384b0683f0483b04837068330582f0582d0582b0e829058271182505823058210581f0581b058170581309d7e03c7f03c7303c6903c5504b7f06b7306b5906b5804b5504b5403b4f03b4b03b4703b4305a7f09a7e05a7305a7205a5905a5805a55bd25403a4f03a4e03a4b03a4a03a4703a4603a4303a4205a3f06a3e05a3d0597f0597305959059550394f0394b03947039430493b0493a0593904937049360593305931049270492604925bc05803d6508c650ba5e03a5a03a5605a5208a4e05a4a08a4605a4206a3e05a3d0493a0593904936059310492604925b858c08c7408a5c05a5815a5405a500ba4c05a4810a4405a4008c6408e7d08d7d03d6db847104b6d06b6904b6506b610aa6e05a6d0aa6c05a6a05a6905a680da6605a650da6405a6205a6105a6005a5a08a560ba4e03a4a03a4605a4206a3e05a3d0596d0596905965059610493a059390493605931049260492508d6f03c6f15c6303c5714b6f0ab6e14b630ab6205b5b03b5a03b5703b5603b4b03b4a03b4703b4605b4304a6f06a6306a5b04a5704a4f03a4b03a4706a4304a3f04a3d06a3b06a3904a3704a3506a3306a310596f059630595b059570594f0394b03947059430593f0493d0593b05939049370493505933059310492b049270592308e7f08e7eba67203d7fb957303d6d03d6703d6508c7fb747e08c7308c7203c6703c6603c6504b7f06b7306b6b04b6704b5f03b5b03b5706b5304b4f04b4d06b4b06b4904b4704b4506b4306b4105a7f0ca7e05a7305a7205a6b05a6a05a6708a6605a5f0ba5e03a5b03a5a03a5703a5605a5305a5205a4f08a4e05a4d08a4c05a4b05a4a05a4905a4805a4708a4605a45b624405a4305a4205a4105a4005a3f06a3e05a3d0597f059730596b059670595f0395b03957059530594f0594d0594b05949059470594505943059410493b0493a059390493704936059330593104927049260492508e7d03d7d08d6a03c7d03c6903c6106b7104b5d06b5904b5506b5105a7d0aa7c05a6a08a660aa5e05a5d0aa5c05a5a05a5905a5810a5605a5510a5405a5205a5105a5003a4e03a4a03a4603a4206a3e05a3d059710595d0595905955059510493a059390493605931049260492514d6f0ad6e14d630ad6208c6f08c5f08c5d05c5705c5503b6f03b6303b5b03b5903b5703b5303b5103b4b04a6f06a6303a5f03a5d03a5b03a5903a5703a5506a5306a5106a4b04a4703a3f03a3b03a3703a330596f059630495f0495d0395b03959039570395503953039510594b059470393f0393b03937039330492b0592904927059230592103e7f03e7e03e73b467208d7f03d6f03d6e08d6d03c7f03c7303c5b03c5903c5104b7f06b7303b6f04b6d03b6b03b6903b6703b6503b6306b6106b5b04b5703b4f03b4b03b4703b4305a7f0ca7e05a7305a7203a6f03a6e05a6db326c03a6b03a6a03a6903a6803a6703a6603a6503a6403a6303a6205a6105a6005a5b05a5a05a5708a5603a4f03a4e03a4b03a4a03a4703a4603a4303a4205a3f06a3e05a3d0597f059730396f0396e0596d0596c0396b039690396703965039630396205961079600595b059570394f0394b03947039430493b0493a059390493704936059330593104927049260492503c6f09c6309b6f09b6e09b6309b6208b4f08b4e03b4b03b4a03b4703b4605b4305b4204a6f06a6304a4f03a4b03a4706a4306a3b06a390596f059630594f0394b039470594304937049350492b049270592309e7e03d7f09d7303d6509c7e08c5e04b7f06b7304b5f03b5b03b5706b5306b4904b4505a7f09a7e05a7305a7205a5f0ba5e03a5b03a5a03a5703a5605a5305a5205a4905a4805a45b124405a3f06a3e05a3d0597f059730595f0395b039570595305949059450493b0493a059390493704936059330593104927049260492503c5f0bc5b03c5709c5309b5f0bb5b08b5a0bb5708b5609b530ab4f0ab4e0ab4d04a5f06a5b04a5706a5304a4f03a4b03a4706a4306a3b06a390595f0595b05957059530594f0394b039470594305937059350492b049270592305d6d0ac5f08c5d09c5b0cc5708c5509c530ab5f03b5d0fb5baf3590fb5703b550ab53a935109b4f0cb4b0cb4709b4306a6106a5306a5104a4f06a4b04a4706a4304a3f06a3b04a3706a330596d0495f0495d0594f0594b05947059430593f0593b05937059330492b049270592303c6d09c6903c6508c6108c5909c5108b6e08b6d08b6c08b6a09b6909b6808b6609b6509b6408b6208b6108b6008b5a08b5605b4e05b4d04a6d06a6904a6506a6106a4906a4103a3d06a3903a3506a310596d0596905965059610594d059450493d03939049350393105b4e05b4d06a4906a4103a3d06a3903a3506a310594d059450493d0393904935039310e8490d8410d83d0e839118350d8310bc690bc590bc5803c5503c540bb590bb580db551bb5405b4e05b4d06a5904a5506a4906a4103a3d06a3903a3506a3105959059550594d059450493d039390493503931ac0580ad6d0ac5f08c5d09c5b0ac5708c5509c530ab6105b5305b5103b4f0bb4b03b4709b4304a6d03a5f03a5d06a5b06a5904a5703a5506a5306a5104a4f06a4b04a4706a4304a3f03a3b03a3706a330595f0595d0595b03959059570595503953039510594f0594b05947059430593f0393b03937059330492b049270592303c5f0bc5b03c5709c530ab6d09b5f0ab5b08b5a0ab5708b5609b530ab4f0bb4e0ab4d04a5f06a5b04a5706a5304a4f03a4b03a4706a4304a3f04a3d06a3b06a3904a3704a3506a3306a310595f0595b05957059530594f0394b03947059430493f0493d0593b05939059370493505933059310492b0492705923ad56fab56303c6f0bc6303c5f0bc5b03c570bc530db6faa36e0bb63a93621bb5f0bb5b08b5a1bb5708b560bb5305b4f05b4e05b4d04a6f06a6304a5f06a5b04a5706a5304a4f03a4b06a4903a4706a4306a4104a3f03a3d06a3b06a3903a3703a3506a3306a310596f059630595f0595b05957059530594f0594d0394b0394705945059430493f0493d0393b03939059370493505933039310492b0492705923c856fc4563c246fbe463bb45fb545bb2457b045304b6f06b6304b5f06b5b04b5706b5304b4f06b4b04b4706b4305a6fae26e05a6305a6205a5f05a5b05a5a05a5708a5605a5305a4fa824e05a4b03a4a05a4703a4605a4305a4205a3f06a3e05a3d0596f059630595f0595b05957059530594f0594b05947059430493b0493a059390493704936059330593104927049260492508c6f03c6d08c6b09c6908c6703c6508c6308c6108c5b08c5908c5709c5104b6f04b6d04b6b04b6904b6704b6504b6304b6104b5b04b5704b4f04b4b04b4704b4305a6f05a6d07a6b07a6905a6705a6507a6307a6107a5b05a5705a4f07a4b05a4707a4304a3f04a3e05a3d04a3704a3504a3304a320496f0896e0496d0896c0496b0496a049690496804967089660496509964049630496204961049600495b0495a04957089560494f8b14e0494b0394a049470394604943049420493704936049350492f0692e0492d04b5d04b5504b4d04b4904b4504b4105a5d05a5505a4d07a4905a4507a4104a3e05a3d04a3504a320b95e0495d0b95c0395a039560495503954049520b94e0494d0b94c0494a04949049480f946049450f94404942049410494004936049350692e0492d1ab4f03b4d1ab4b0bb491ab4703b451ab430bb4104a4704a4504a3f04a3b04a3704a330694b069490593f0793b05937079330492f0592d04927049250492304b4f04b4b04b4704b4305a4f07a4b05a4707a4304a3f04a3e05a3d04a3704a3504a3304a320494f8a14e0494b0394a049470394604943049420493704936049350492f0692e0492d1184f0e84b118470e8430483f0483b04837048330782f0582b05827078230481f0481d0481b0e8190481711815048130481198469a545903c5504b5904b5504b4f04b4b04b4704b4307a5907a5805a5505a5405a4f07a4b05a4707a4304a3f04a3e05a3d04a3704a3504a3304a32049590495804955a41540494f8914e0494b0394a049470394604943049420493704936049350492f0692e0492da30580dc5f08c5d09c5b0dc5708c5509c5303b5303b5103b4f03b4b03b4703b4303a5f03a5d03a5b03a5904a5704a5503a5303a5104a4f04a4b04a4704a4303a3f03a3b03a3703a330395f0395d0695b06959039570395503953039510594f0794b05947079430393f0393b03937039330492f049270492303e7d03d6f03d6d03d6b03d6708d6503d6303c7103c5f03c5b03c5703c5303b6f03b6d03b6b04b6903b6704b6503b6303b6104b5f04b5b04b5704b5303b4f03b4b03b4703b4303a6f03a6d03a6b07a6903a6705a6503a6303a6105a5f07a5b05a5707a5303a4f03a4b03a4703a4304a3f04a3e05a3d04a3704a3504a3304a320396f0396e0396d0396c0396b0396a0496904968039670396604965a1164039630396203961039600495f0495b0495a0495708956049530394f0394e0394b0394a039470394603943039420493704936049350492f0692e0492d09d7c08d749648c09c6c0a95c0495810954049500894c049482194404940 18 262143 7 127 11 2047 20 1048575
def cc_65_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdfac7515bce0cb0bd9bec86e036b30a2b136a0d726baf93ce634368039defa2752d99bf257fe14ba84cac912c03f0b4ddbd2d544a128252647c3119aac4f2f08f5c1d8c05e30002f 0x13c5f08c5d09c5b13c5708c5509c5303b5f03b5d05b5b05b5903b5703b5504b5304b5103b4f0db4b03b4709b4304a5304a5104a4f04a4b04a4704a4304a3f04a3e03a3b03a3704a330da320495f0495d0395b03959049570495504953039510594f0794b05947079430593f0393b039370492f0492b049270492304e7d04d6f04d6d04d6b04d6708d6504d6303c6f03c6d04c6b0bc6903c6703c6504c6304c6103c5f0dc5b03c5709c5304b7104b5f04b5b04b5704b5304b4f04b4e03b4b03b4704b430db4204a6f04a6d04a6b07a6904a6705a6504a6304a6105a5f07a5b05a5707a5305a4f05a4d03a4b03a4a03a4703a4605a4504a3f04a3b04a3704a330797dcb17c0496f0496e0496d0496c0496b0496a0796907968049670496607965de164049630496204961049600795f0795b0795a0795708956079530594f0594e0594d0493f0493e0493b0493a049370493604933049320392f0392e0392d03c5f0dc5b03c5709c5304b6d04b5f06b5b04b5706b5304b4f0db4e03b4b03b4706b4306b4209a5f13a5b08a5a13a5708a5609a5305a4f05a4e03a4b03a4a03a4703a4606a4305a4204a3b04a3a0595f0795b05957079530594f0394b039470593f0493b04937069330592f0592d0392b039290592705925069230392103d6f0dd6b03d6709d6304c7d04c6f06c6b04c6706c6304c5f0dc5e03c5b03c5706c5306c5204b7d06b6f06b6b06b6a06b6708b6606b6306b5f0bb5e03b5b03b5a03b5703b5606b5306b5205a6f07a6b05a6707a6305a5f05a5d03a5b03a5a03a5703a5605a5505a4f04a4b04a4706a4305a3f05a3d06a3b07a3905a3705a3506a3306a310796f0796b0796a0796708966079630595f0595e0595d0694f0694e0494b0494a049470494606943069420693f0693e0693d0693c0693b0693a0793907938069370693607935dc134069330693206931069300392f0392e0392d09c6f09c6e09c6309c6203b6f09b6305b4b05b4904a6f04a6304a4f04a4d04a4b04a4904a4704a4504a4304a4104a3f03a3b03a3704a330596f079630394b039490593f0393b039370492f0492b049270492309d7e03c7f09c730bc5903c5504b7f04b7304b6904b5504b4f03b4b03b4704b4305a7f09a7e07a7307a7207a5905a5505a4f05a4d03a4b03a4a03a4703a4605a4504a3f04a3b04a3704a330797f0997e07973079720796508964079590795807955da1540594f0594e0594d0493f0493e0493b0493a049370493604933049320392f0392e0392d06e7d08d7d04d6d03c6d0bc6903c650bc6106b7105a6d07a6905a6507a6105a4d03a4a03a4605a450797d0a97c0a96e0796d0a96c0796a07969079680f966079651f9640796207961079600795a089560594e0594d0693e0493a04936069320392e0392d08d6f03c6f13c6308c5b03c5704b6f06b6304b5d04b5704b5504b4f03b4b03b4706b4313a6f0aa6e13a630aa6207a5b04a5a04a5704a5605a4f05a4e03a4b03a4a03a4703a4606a4305a4204a3b04a3a04a3704a3606a330596f079630795b059570594f0394b039470593f0493b04937069330592f0592d0392b039290592705925069230392108e7f03d7f13d7308d6b03d6704c7f06c7304c6d04c6704c6504c5f03c5b03c5706c5306b7fd837e06b7306b7204b6704b6604b6506b5f0bb5e03b5b03b5a03b5703b5606b5306b5205a7f13a7e07a7307a7207a6b05a6705a5f05a5d03a5b03a5a03a5703a5605a5505a4f04a4b04a4706a4305a3f05a3d06a3b07a3905a3705a3506a3306a310797f0c97e07973079720796b0796a07967089660595f0595e0595d0694f0694e0494b0494a049470494606943069420693f0693e0693d0693c0693b0693a0793907938069370693607935d7134069330693206931069300392f0392e0392d08e7d04d7d06d6a0fc7103c5d0bc5903c550bc5104b7d07a7107a700aa5e05a5d05a5c07a5905a5507a5207a5107a5005a4d03a4a03a4605a4507971079700796a089660a95e0795d0a95c0795a07959079580f956079551d9540795207951079500594e0594d0493e0493a04936049320392e0392d08d6f0bc6f0bc6306c5b08c5704b6f04b6304b5b03b4b04b4704b4305a6f0da6e07a6307a6207a5b05a5705a4f05a4d07a4b07a4a05a470ba4605a4504a4304a3f04a3b04a3704a330796f0c96e07963079620795d0795b0795a0795708956079550594f0594d0494b0494a04947049460494504944049430493f0493b0493a0493704936049330392f0392e0392d13d6f0ad6e13d630ad6208c6f06c5f06c5d07c5706c5503b6f13b6303b5f03b5d04b5b04b5903b5703b5505b5305b5108b4b03b4704a6f04a6304a5b04a5904a5704a5304a5104a4b04a3f03a3b03a3704a330596f1396e07963079620495f0495d0495b03959049570495503953039510794b059470593f0393b039370492f0492b049270492304e7f04e7e04e73d567208d7f04d6f04d6e06d6d03c7f13c7303c6f04c6e03c6d03c6c04c6b04c6903c6703c6504c6304c620bc61d446008c5b03c5704b7f04b7304b5b04b5904b5104b4f03b4b03b4704b4305a7f13a7e07a7307a7204a6f04a6e05a6d05a6c04a6b04a6904a6704a6504a6304a6207a6107a6007a5b05a5705a4f05a4d03a4b03a4a03a4703a4605a4504a3f04a3b04a3704a330797f0c97e07973079720496f0496e0796dd316c0496b0496a049690496804967049660496504964049630496207961079600795d0795b0795a079570895607955089540594f0594e0594d0493f0493e0493b0493a049370493604933049320392f0392e0392d03c6f09c6304b6f06b6304b5504b4f03b4b03b4706b4309a6f09a6e09a6309a6205a4f05a4e06a3f06a3e04a3b04a3a04a3704a3606a3306a320596f079630594f0394b039470593f0493b04937069330392b0392903d7f09d7304c7f06c7304c6504c5f03c5b03c5706c5309b7e0bb5e03b5606b4e05a7f09a7e07a7307a7205a5f05a5d03a5b03a5a03a5703a5605a5505a4f04a4b04a4706a4307a3907a3805a3505a340797f0997e07973079720595f0595e0595d0694f0694e0494b0494a04947049460694306942079390793807935d11340392f0392e0392d0de7f0de7303d7f03d7303d6f03d6b03d6703d6304c7f0dc7e04c7304c7204c6f04c6b04c6a04c6708c6604c6303c5f03c5e04c5d04b7f04b7e04b730db7204b6f04b6b04b6704b6303b5b03b5a03b5903b5703b5603b5304b5103b4703b4603b4505a7f0da7e07a7307a7205a6f07a6b05a6707a6303a5f05a5d03a5b03a5a03a5703a5603a5504a4f04a4d04a4b04a4a07a4907a4804a4704a4605a4505a4404a4304a4104a3f04a3b04a3704a330797f0d97e07973079720796f0796b0796a0796708966079630395f0395e0595d0494f0494e0494d0494c0494b0494a069490694804947049460594505944049430494204941049400493f0493e0793d0693c0493b0493a0493704936049350493404933049320392f0392e0392d0de7f0de7303d7f03d7e03d730bd7203d6f03d6e03d6b03d6703d630bd6204c7f0dc7e06c7306c7204c6f06c6b04c6706c6303c5f04c5d03c5b03c5a03c5703c5603c5503c5406b7f0db7e06b7306b7206b6f06b6b06b6a06b6708b6606b6303b5f03b5e04b5d03b4f03b4e03b4d05a7f0da7e07a7307a7205a6f07a6b05a6707a6303a5f05a5d03a5b03a5a03a5703a5603a5503a5405a4f04a4b04a4706a4305a3f05a3d06a3b06a3a07a3907a3805a3706a3605a3505a3406a3306a310797f0d97e07973079720796f0796b0796a0796708966079630395f0395e0595d0694f0694e0694d0694c0494b0494a0494704946079450494406943069420593f0593e0593d0593c0493b0493a049390493806937049360593504934069330693206931069300392f0392e0392d05d6d05c5f05c5b05c5705c5303b5f03b5d03b5703b5505b5303b4f0db4b03b4709b4305a5f05a5b05a5705a5309a4f13a4b13a4709a430da3f03a3b03a370da330595705956079550794f0794b07947079430593f0593e0593d0792f0792b07927079230ad6f09d6b0ad6709d6303c6303c5f03c5b03c5703c5303b6309b5f0ab5b0ab5709b530aa6f0aa6b0aa670aa6309a5f0ca5b0ca5709a5303a4f03a4b03a4703a430aa3f04a3d0aa3b0aa3704a350aa33039630595f0795b05957079530394f0394b039470393f0793b0793a07939059370a9360592f0792b059270792304d6f04d6d04d6b04d6a04d6707d6604d6506d6404d630ac6f09c6b0ac6709c6304c5f04c5b04c5704c5305b6303b5f04b5b0bb5903b5704b5304b5103b4f0cb4b03b4709b4304a6f04a6b0aa6a04a6904a6704a6604a6304a6104a4f04a4b04a4704a4304a3f04a3e03a3b03a3704a330da32039630495f0495b079590495704953049510594f0794b05947079430593f0393b039370492f0492b049270492307d6d0ac5f08c5d09c5b0cc5708c5509c53cc36105b5305b5103b4f0cb4b03b4709b43cb26d0aa5f04a5d0da5b06a590da5704a550aa5306a5109a4f0ca4b0ca4709a430da3f03a3b03a370da330796103953039510594f0794b05947079430593f0393b039370592f0792b0592707923e556fe256303c6fe146303c5fe045b03c57df453dd36fdb363d935fd635bd2357d0353cf34f03b4b03b47ce34305a6fcd26e07a6307a6205a5f07a5b05a5707a5305a4f05a4d03a4b03a4a03a4703a4605a4505a3f07a3b05a3707a330796fca16e07963079620795f0795b0795a0795708956079530594f0594e0594d0793f0693e0793b0493a079370493607933069320392f0392e0392d08c6f03c6d08c6b09c6908c6703c6508c6308c6108c5b08c5908c5709c5104b6f04b6d06b6b06b6904b6704b6506b6306b6106b5b04b5704b4f06b4b04b4706b4305a6f08a6e05a6d08a6c05a6b05a6a05a6905a6805a6708a6605a6509a6405a6305a6205a6105a6005a5b05a5a05a5708a5605a4fad24e05a4b03a4a05a4703a4605a4305a4205a3f06a3e05a3d0596f0596d0596b05969059670596505963059610595b059570594f0594b05947059430493b0493a059390493704936059330593104927049260492504b5d04b5504b4d06b4904b4506b410ba5e05a5d0ba5c03a5a03a5605a5503a5405a520ba4e05a4d0ba4c05a4a05a4905a480fa4605a450fa4405a4205a4105a4006a3e05a3d0595d059550594d0594905945059410493a059390493605931049260492514b4f03b4d14b4b0bb4914b4703b4514b430bb4106a4b06a4904a3f06a3b04a3706a3304947049450593f0593b05937059330492b0492a04927049260592304b4f06b4b04b4706b4305a4fac24e05a4b03a4a05a4703a4605a4305a4205a3f06a3e05a3d0594f0594b05947059430493b0493a05939049370493605933059310492704926049251184f0e84b118470e8430683f0483b04837068330582f0582d0582b0e829058271182505823058210581f0581b0581705813ba469c745903c5506b5906b5804b5504b5404b4f06b4b04b4706b4305a5905a5805a55c625405a4fab24e05a4b03a4a05a4703a4605a4305a4205a3f06a3e05a3d05959059550594f0594b05947059430493b0493a0593904937049360593305931049270492604925c50580dc5f08c5d09c5b0dc5708c5509c5303b5303b5103b4f03b4b03b4703b4303a5f03a5d06a5b06a5903a5703a5503a5303a5104a4f06a4b04a4706a4303a3f03a3b03a3703a330395f0395d0395b03959049570495503953039510594f0594b05947059430393f0393b03937039330492b049270592303e7d03d6f03d6d03d6b03d6708d6503d6303c7103c5f03c5b03c5703c5303b6f03b6d03b6b06b6903b6704b6503b6303b6104b5f06b5b04b5706b5303b4f03b4b03b4703b4303a6f03a6e03a6d03a6c03a6b03a6a05a6905a6803a6703a6605a65c326403a6303a6203a6103a6005a5f05a5b05a5a05a5708a5605a5303a4f03a4e03a4b03a4a03a4703a4603a4303a4205a3f06a3e05a3d0396f0396d0396b05969039670596503963039610595f0595b05957059530394f0394b03947039430493b0493a059390493704936059330593104927049260492509d7c08d74b848c09c6c0aa5c05a5810a5405a5008a4c05a4815a4405a4008c6809c6015a7c05a7808a7405a700aa4c05a4810a4405a400597c0797003c5f10c5b03c5709c5309b5f10b5b08b5a10b5708b5609b5303b4b03b4a04a5f06a5b04a5706a5304a4f03a4b03a4706a4304a3f04a3d06a3b06a3904a3704a3506a3306a310595f0595b05957059530594f0394b03947059430593f0493d0593b05939049370493505933059310492b0492705923 18 262143 7 127 11 2047 20 1048575
def cc_65_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf47362b5d24cf3c1ac90c30c30b737ebbc2a90be73e198a8a46b88b2d1fd5f780e9b25c6828d83ba5d27953434c70d20a243e88fa2b36ef4b351294708cb11e0a44ed307d7c003e 0x769e03b4e07da680e93c0949a03a4b01d2380e914074860ba3f07d1d83e8dc174660394f01ca70165340b27e0593e02c9d8164e40b2660b93202c988164bc0b2560592702c9180e1080769e03b4e01da680e93c0949a03a4b01d2480e91c0748a03a430352080e8fc0747603a3701d1980e53c0729c0594d01c9f80e4f8072760393901c9980e4c80b2620592f02c9581649c0b2460384f01c27046134230980384b01c2480e11c0708a0384301c2103a1041d0800383f01c1d80e0dc070661182f0741584609c1d0460581f02c0d81605c0b02603c717da3800f1a4118d003c597fa2c00f154078a803b6901dacbf8d60076aa03b5401da780ed380769a06a590252a80e93c0949a03a4b01d2480e91c0748a03a430352080e8fc0747603a3701d198165640f2b00595502caa00e53c0729c0594d01c9f80e4f8072760393901c9980e4c80b2620592f02c9581649c0b246fd05801c213b0100078d203c55055b280ed54076a803b4b0352c80e93c0749603a4701d2182a8fc154760aa37055198165540729e0394e01ca580e50c072840593f02c978164ac0b24e059237dab080f1b4078be03c5b01e2b80f14c076da09b5f055ad822d68196ae08b5604da980ed2c07694f726104d2f83296c194ae09a5301d2780e92c0748e03a430551f8128f42147606a390851b8128d41546606a3102cb681657c0b2b60595702ca980e53c0729c0394b01ca180e5080b27e0593d02c978164ac0b24e0592301e2f80f16c078ae03c5304daf83ed6c116b40fb57045ab026d4c0769e03b4e01da580ed280768e03b4601da180ed08094c204a5f0252d81295c094a603a4f01d2580e91c0748603a3b01d1c81657c0b2b60595702ca980e53c072960394302c9f8164f409276049390249b8124d40926604931024978124ac0924e049230273e8135bc09ada04d6b026b382359409ac603c6f01e3700f1b4078d803c6b0263500f1a5f28d003c6701e3300f194078c803c630263100f184098c003c5f01e2d823168078ae03c5601e2980edbc076da03b6b01db480ed9c076ca03b6301db080ed7c076b603b5701da980ed3c0769c03b4d0253881297c094b604a570252980e93c0749c04a4d0252600e92c0749203a4701d2280e90c0748404a410352000e8fc0747c03a3b01d1b80e8cc074640496f024b68125ac0b2d20496702cb281258c092c20595f02cad81655c0b2a60394f01ca70165340727e0393e01c9d80e4e4072660393202c988124bc09256049270249180e109d608003d6f01eb580f59c07ac609c6f0563582b19c138c603c5b025b781adac096ce06b6301daf80ed78076b603b5701da980ed480969e04b4d035a581ad280968e0ab46025a280ed0c0d4de06a6b0353381a98c074be03a5b01d2d00e95c074ac03a53025278129340749603a4a01d2380e9180748a03a4401d218165bc0b2d60596702cb180e57c072bc0395b01ca980e5480b29e0593f0249d8124dc0b2660592f02c968164ac0b24e0592502c9180f17c078b603c5701e29826d7c1f6b608b5a07dab822d58136a603b4f01da700ed2c0769403b4701da300ed0c0768404a5f0352d81295c0d4a603a4f01d2580e91c0748603a3701d1a81657c0b2b60595702ca980e53c072960394302c9f8164f40b2760593902c9b8164d40b2660593102c978124ac0924e0592301eb8bdd5c007ade03d6b046b500f59c07acc03d6301e3780f1ac078ce03c6301e2f80f178078ba04b7d025b781adac096ce06b6301daf80ed78096ba04b5c01dad80ed64076ae03b5501da980ed480d6a206b5001da780ed380769603b4701da180ed08094fa06a6f0353581a9a80d4ce08a660353180e97c074bc06a5d7b12e00e96c074b403a5901d2c00e95c074ac03a5501d2a00e94c074a406a510352800e93c0749c03a4b01d2500e91c0748c03a4301d210165bc0b2d60596702cb180e57c072bc0595d01ca780e538072960394901ca180e5080b2820593f0249d8124dc0b2660592f02c968164ac0b2520592702c9281648c0b242038527502800f1bc078c609b6f04db7026d8c136c403b4b01da50129bc094c604a5901d2780e92c0748e03a430251f8128f40747603a3901d1b80e8d40746603a3102cb781658c0729e0394b01ca18164fc0b27a0492f0249581249c0924609d7e01e3f80f1f8078e609c7201e2cbd1160078aa03c5401dbf80edcc076b203b5501da780ed380769a04a7f025398129a4094aa03a4f01d270129340949803a4b01d2480e91c0748a03a4301d210129040d48003a3f01d1d80e8dc074660597f02cb98165640b2aa0394f01ca70165340727e0393e01c9d80e4e4072660393202c988124bc09256049270249180e109d208008d6f01e3780f18c078b603c5709db782adb8276c60ab62025ad812d68076ae03b5601da780ed380769603b4a01da380ed180768603b420253781a98c094ae03a4f01d2580e91c0748603a3f01d1e80e8ec0746e03a3502cb781658c0b2b60595701ca780e52c072860593f02c9e8164ec0b2720593702c9a8164cc0b2620592f0249581249c0b24608e7f01ebf80f5f807ae60cd7201eb58235a807ad208d6801eb380f59807ac203c7f01e3980f1ac078ce03c5f01e2f00f174096fe06b73025b6812d9c096ca03b5f025ae80ed6c076b203b5701daa80ed4c0d6a203b4f01da580ed1c0768606a7f07d3f01a9cc0d4e404a6702533012994074be03a5e0352ebc8970074b603a5a01d2c80e960074ae03a5601d2a80e950074a603a520352881a9400749e03a4e01d2580e9280748e03a4601d2180e9080b2fe0597302cb581659c072be0395e02cae80e53c0729c0394b01ca480e50c072840594102c9f8124ec0926e0593302c978164b40b2560592902c938164940b2460592101c2904a14011ade03c6f01e3180f16c078ae13b6f055b704ed8c156c406b5b035ad00ed5c076ac03b4f01da700ed2c0769403b4701da300ed0c0768404a6f0253181296c094b204a5101d2780e92c0748e03a4301d1d80e8e40746e03a3301d188165bc0b2c60595b02cab80e53c0729c0394b01ca480e50c072840594102c9f8164f409276049390249b8124d40926604931024978124ac0924e049230273f8139f809ce60fe72046bf8135bc09adc06d6d01e3f80f1f8078e60cc7201e3780f1b8078da03c6c01e358131a8078d204c6801e3380f198078ca03c6401e31813188078c2f046001e2d823168078ae03c5601dbf80edcc076de03b6d01db580eda4076ce03b6501db180ed84076b603b5701da780ed380769a04a7f0253981296c094b204a5101d278129340749603a4901d2380e9140748604a4101d1f80e8ec0746e03a3302cbf8165cc092de0596d024b58125a4092ce04965024b18165840b2b60595701ca780e5380b29a0393f01c9f00e4ec072720393301c990164c40925e0492b0249381248c070841284001e3780f18c136de09b6e04db1826d880769603b4a0253781a98c0749e03a4b01d2380e90c0747e03a3d01d1d80e8e40746e03a350351981a8c40b2de0596301ca780e538072960394301ca10164fc0b27a0592f0249581249c0b24603d7f01ebf00f5cc13ae403d69046b400f1fc078e603c5f01e2f00f174096fe06b73025b280ed7c076bc04b5d025ae00ed6c076b203b5701daa80ed4c076a406b51035a800ed3c0769603b4701da18269f8074bcee25c01d2b00e9500749c03a460351f0165fc0b2e60395f01caf0165740729e0394e01ca580e524072860394202ca08164fc092760493702c998164a40b24a038527402800ed640769203b45035248129140747e03a3b01d1b80e8cc0b2920594501c9f80e4ec072660592f02c9581649c0b2460e8610742c83a1241d090128450b42200e0ec2505e0e82b0941383a08c0b03604d6d0262f813174098b604c570462a81314c076be03b5d01dad80ed64076ae03b5501da980ed440769e03b4b01da380ed0c094c204a4f0252581291c0948603a3f01d1f00e8ec0746e03a3301d1901257c092ba0495b02cac81255c0b2aa04953024a881653c0b2960594702ca180e4fc0727603933024978124ac0924e049230242f812174090b60e8590242b85a154090a60485104c2783a12c2508e0984301c1d8120bc09056048270241181606c078be03c5b01e2b80f14c096da04b5f035ad812d5c0d6a603b4f01da700ed2c0768e03b4301da10129b40d4be06a5b0352d01a95c114ac06a5301d2780e9380749603a4a01d2380e9180748603a4202caf81656c0b2ae0595301ca780e52c072860593f0249d8124dc0b2660592f02c968164ac0b2520592702c9281648c0b2420985f0742d84a15c130a60384b0341f8120ec0906e068330341781a0b40d0560e8290341385a0940d0460682102c0d8271b8076de03b6301da480ed14094de04a630252c8129140747e03a3b01d1b80e8cc0b2de0596302ca48165140727e0393b01c998124bc0925604927024918261bc130c60e8490942280e0ec0905e0482b0241381208c0b03603c6f01e31812dbc0d6c604b5501da780ed2c0768e03b4304d3700e9380748c06a3e02cb781658c0729e0394b01ca18164fc092760493702c998164a40b24a0986f04c3180e12c0d07e0483b0241b81a0cc1d0521282502c0d84b17dd88a603b5f01da980ed3c0769603b4701da1bac97dd44a6e924f0952584a91dd048603a3f01d1d80e8dc074660595f02ca981653c0b2960594702ca180e4fc072760393302c978164ac0b24e059230b42f83a14c2509e0e84b0942383a10c070761682f0741585a09c1d0460581b802b7bf158c078de03c6e01e31be9188078be03c5b0462d00f15c078ac03c5301db780ed8c076be03b5b01dab80ed4c0769e03b4e01da6be09bdea4c6f325f7892dbbc95dda4a603a4f0252680e92c0749203a4701d2280e90c0d48203a3f01d1d80e8dc074660596f02cb181657c0b2b60595702ca980e53c0729c0594d01c9f80e4f8072760393901c9980e4c80b2620592f02c9581649c0b246038427382000f1bc078da08c6b04e3480f19c078ca08c630463082316c118b203c5704e28822dbc096da08b6b035b4822d9c096ca08b63035b0822d6c116ae0db4f01da580ed1c1b68605a6f02d3681e9ac0f4d205a6702d3281e98c0f4c207a5b02d2b81693c0b49a03a4b01d2500e91c0748c05a4502d1f81e8ec0b46e07a3303cb78225b80f2da0896c03cb581e5a80f2d20796803cb38225980f2ca0996403cb181e5880f2c20796003cad81e5680f2ae0895602ca78165380b29a0793f0349f01e4ec09274079370249b01e4cc0d2640392f01c9700e4b41b6b205b4b02da488293c0949a20a4b0352488291c0948a20a43035208368fc0747603a3706d1980e52c072920593f02c9e80e4ec072740393701c9b0164d40b25e0792b02c9381e48c1b69e03b4b01da3836d0c0b49e05a4d01d2580e9280748e03a4602d228168fc0f47605a3703d1981653c0b29c0594d03c9f81a4f80f2760493a03c9b8124d80f2660693201c9780e4b80725a0d84f01c2580e11c1b0861183f0741d8460dc1d0660782f02c1581609c0f0460781f03c0e81e06c1d0320781708c0a81e04c0f0220dc6905e2c80f1540d6b204b5506da780ed2c0768e0db4303d2c8169540b49e05a4d01d2580e9280748e03a4602d228168fc0f47605a3703d1981e5640f2b007955720aa01653c0b29c0594d03c9f81a4f80f2760493a03c9b8124d80f2660693201c9780e4b80725ae305801ebe80f5bc07adc03d6b01eb380f58c13ac403c7d04e3782f1ac118d40bc670463302718c136de13b6b09db3826d8c076be03b5b01dac80ed5c076a60bb5105da7812d341769606b4905da3812d141768606b4102d3781e9ac0b4ce07a6301d2f816974074b603a5a01d2b80e958074aa05a4f02d2681e92c0f49407a4903d2401691c1748c05a4502d220168fc0f47605a3703d1981e5f5982f80796f03cb581e5a80f2ce0896603cb180e57c072bc0595d02ca78165380b29a0594c03c9f81a4f80f2760493a03c9b8124d80f2660693201c9780e4b80725a08e7f0473f0379c807afe03d7301eb680f59c07aca08c7f06e3f0231cc118e403c6701e3300f1941b6fe0db73045b5822d9c076be03b5b01dab80ed4c1169e04b4d045a581ad241168e04b45045a181ad040b4fe0da7e03d3981e9c80f4d605a6701d2f816974074b603a5a01d2b80e958074aa05a4f02d2681e92c0f49407a4903d2401691c1148c05a4502d2201e90c0f48205a3f03d1d8168dc0f4660797f064bf01e5cc0f2e40796d03cb581e5a80f2ce0896603cb2822590072be0395e02cae81653c0b29c0594d02ca601e51c0b28a0794303ca101e5040f2800793f0349f01e4ec09274079370249b01e4cc0d2640392f01c9700e4b413cfc03d7f01ebf00f5cc13ae403d6504e3f00f178136fe09b7301daf80ed6c076b203b5701da982ed440d69204b4502d3f8269f80f4e607a7201d2f816974074b603a5a01d2b80e958074aa03a5403d2481e9200b48a05a4402d1f81e8ec0b46e07a3303cbf8265f80f2e60797203cb2822590072be0395e02cae81e5240f2900594502ca201e4fc0d27c0793b0249d01e4dc0926c079330349900e4bc0725c0392d 18 262143 7 127 11 2047 21 2097151
def cc_65_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xefad390dcde4bf5d38cb5831ca1c06dac8f2a3fca7ba8974f6335489a660e317deb5e02f6c7759a2f5af755b21508c928343e578e2ad31ed896e22148c6c32154b837bb033580019 0x8d6f09e3782b1b8278c60ac6202e2d813168098ae04c5601db784ed8c116b603b5701da780ed340f69607b4901da380ed140d68606b410253781a98c094ae04a4f0252681291c0948a05a430251f80e8ec0746e06a3302cb781658c0b2b60595702ca780e5340b2960594901ca380e5140b2860594101c9d80e4dc0b2660592f0249581249c0b24608e7f01ebf84f5cc11ad603d6702e3f8331f80b8e605c7202e358171a80b8ce08c6602e2f81f1780b8ba04b7f035b9812db4096ce04b65025af80ed6c076ae06b53025a7812d340b69606b49025a3812d140b68605b410353fc7c9f80d4e606a7202533812998094ca06a5f05d2f00e96c074b403a5701d2b01a94c0d4a405a4f02d270169340b49805a4b02d2501a9240d49005a4702d2301a9163c48805a4302d210169040b4800597f02cbf0165cc272e40596b02cb380e56c072b40595901cab80e5580b2a60595101ca380e5180728a0593f0249d8124dc0b2660592f02c968164ac0b2520592702c9281648c0b24208e7d026be81b5a81f8e203c5d05e2c80f154178a205b7d055be016da8116cc0ab5e02dae82ad700b6b405b5902dac03ed580b6aa15b5402da9016d440b6a007b4e02da68129f40947a04a390251a8128c40b2e20f97002caf0165740b2b80595902caa82a5480b2a20795001ca50165240728c0594101c9b00e4d411ade13c6f0563704f18c158c406c5b0362d01715c0b8ac03b6f09db1822d6c076ae03b4f01da6812d2c0969203b4701da281ed0c0f68204a6f0253181296c0949604a490252381290c0948204a3f01d1d80e8dc094660596f02cb701658c272c40595b02cab80e53c0729a0494b024a481251c0728a04943024a080e4ec0b2720393702c998164c40925e0492b0249381248c09cfe04e7e02739c719c811afe04d6f026b701b5b4078fe13c7301e3780f1b4098d604c6901e3380f194098c60bc610462d80f15c0b6fe0cb7e02db9816dc8096de04b6e02db6c6cdb0096d604b6a025b4812da0096ce04b66025b2812d90096c604b6202db0816d800b6b605b5a02dab822d580b69e07b4e02da68129fc094e604a5b0252c8129440949e03a4b01d2381290c0947e04a3d0251d8128e40946e04a35025198128c40b2fe0597e02cb984e5c8092de0496e02cb68165b0092d604969024b3812594092c60496202cb081e5800b2b60595701ca580e5280b2920394701ca301650c0b2820393701c9b00e4d40925e0492b0249381248c138de09c6e04e31827188076de09b6303da581ed24094de06a63025278129340d49606a49025238129140b48605a410251f80e8ec0746e06a3302cb781658c0728e0394501c9d80e4dc0b2660592f0249581249c0b24603d7f04eb98171fc138fc05c7302e3901717c0f8bc05c5d025bf81adcc096ca04b5f01dad80ed5c0d6a604b4f025a6816d2c0d69204b47025a2816d0c0b68209a7e05d2f00e9580b49c05a4c02d234649100d47c0597f02cbf0165cc132e40395b01cad016564072ae0395602ca98165440728e0394601ca28164fc092760493702c998164a40f2500592502c920379fc1bce603d7f01eb980f5bc07ad603d6701eb18171fc1b8fc05c7302e390171bc0b8d605c6a02e338231980b8c603c5f01e2f017174096fe0db7e025b9812dc8096de04b6b025b5012d9c116cc04b6301daf80ed78096ba04b4f02da7012d340b69804b4b025a5012d240969004b4702da3012d140d68804b43025a1012d040968004a7f0253f0129cc1b4e404a6f0253581299c094c603a5b01d2d00e964074ae03a5601d298129440949e04a4d025258169280949206a48025238129180948a04a44025218129040746e03a3601d1a8165fc0b2fc0597306cb90165bc0b2d60596702cb180e56c072b40395901cab80e558072a60595101ca380e5180728a0493f0249e8124ec092740593903c9c0124dc0926c0593502c9a0124cc092620492f0249581249c092460de7f06f3980f5fc07ae603d6f01eb580f59c07ac605c7f06e3f0171cc0b8e405c6f02e358171a80b8ce08c6602e3180f17c078bc05c5d025bf836df80d6e606b72025b781adac096ce06b6301daf812d74076b603b5a01dab80ed58076aa04b4f025a6816d2c0b69406b49035a4012d1c0b68c04b45025a2016d0c0b68206a7f06d3f01a9cc0d4e406a6f0353581a9a80d4ce08a660353180e97c074bc04a5d025278129380949a04a4c02d258169280d49206a4802d238169180948a04a4402d218169080b48205a4001d1f80e8f80747a0597f02cbf0165cc1b2e40596f02cb581659c0b2c60395b01cad00e564072ae0395601ca98165440728e0394601ca28164fc092760493702c998164bc0b25a0592b034950164a40f2500592702c930164940b2480592302c9080f17c1b8b603c5704e29816d7c0b6b605b5702da9816d3c0f69c05b4d04d2f84e96c274ae09a5306d2780e92c0748e0da4302d1f8168ec0b46e05a3302cb681e57c0f2b60795703ca980e52c072940394701ca301e50c0b26e0593603c9a81e4bc0f2560792703c91cbd5be56ac603c6f9523180f17e528b603c5794229816dbe4c6dc05b6302db1016d7c0b6b605b5a02dab822d580b6a605b4f03da7016d36484df222639012fc7496e344af182538b92780e92c0748f1624302d1f8128f40b47606a3902d1b8128d40b46605a3102cb78165b80b2c71516202caf81656c0b2ae0595301ca580e5280b2920394701ca301650c0b2820393701c9b00e4d40b25e0592b02c9381648c078de03c6d01e3580f1a4078ce03c6501e3180f184078b603c5901e2b80f144116de04b6d045b581ada4116ce04b65045b181ad84116b608b5701da780ed2c0768e03b4302d378169b40f4d607a6902d338169940f4c607a6103d2d81695c0749e03a4e02d2680e91c0748a03a4301d210168fc0f47605a3703d1980e5bc112dc0396d044b600e5ac072d40396901cb400e59c112cc0396504cb200e58c072c40396101cb000e574072b60395a01cab822558072aa0895401ca380e5180728a0393f0349f00e4ec07274039370249b00e4cc072640392f03c9700e4b40768e03b4507d278129341f49606a4907d238129141f48606a4101d1f80e8ec0746e03a3303ca581e5240727e0593d01c9b80e4d4072660592f03c9581649c0f24603b4f01da580ed1c0768603a4f01d270169340748e03a4501d2180e9080b47e07a3b02d1b81e8cc0728e0394601ca280e4fc0d27c0393b01c9d00e4dc0926c0393301c9900e4bc0f25c0392d01c2780e12c0708e0384308c1f83a0ec2306e0e83303c178160ac0b04e0782301c0f80e074070360e81901c0b846054070260381101e3480f164078aa06b59025aa80ed3c0769603b4701da181e9640f4b005a5502d2a00e93c0749c05a4d01d2380e9140748603a4202d1f81e8ec0b46e07a3301cb2822590072b20395801caac485500728e0394601ca280e4fc0d27c0393b01c9d00e4dc0926c0393301c9900e4bc0f25c0392d8882c03f17c118ba09c5b07e2b823154138a603b5f01dae80ed6c076b203b5701daa80ed4c076a203b4f01da580ed1c0768603a5301d2881293c0949604a470252180e8fc0747603a3701d1981257c092ba0795b03cac81255c092aa04953024a881653c0f2960594703ca180e4fc0726e03933024978124ac0924e049230273e8135bc09ada04d6b026b382359409ac603c6f01e3680f1ac078d203c6701e3280f18c078c203c5f01e2d80f15c078a604b71025af812d6c096ae04b5301da780ed380769603b4701da180ed08094de04a6d0253581e9a4094ce05a65025318129840b4be07a5b02d2b81e94c0749e03a4e02d2680e91c0748a03a4301d210128fc0947604a370251980e5bc092dc0396d024b600e5ac072d40396901cb400e59c092cc03965878b200e58c072c40396101cb000e57c072b60395a01cab822558072a60394701ca300e5140727e0493e01c9e81a4f0072760393a01c9b8124d80726a0493401c9980e4c80725e0792e01c9680f17c078b603c5701e29812d7c0d6b604b57035a980ed3c0769603b4701da182697c1f4b608a5a07d2b822958134a603a4f01d2700e92c0749403a4701d2300e90c0748403a3b01d1d01657c0f2b60595703ca980e53c0728e0394302c9f8124ec0926e0693302c978164b40f2560792902c938164940d2460692101eb780f5ac07ace03d630263e8131bc0d8d604c670363180f17c078bc03c5b01e2b80f14c078a404b7d035b781adac0d6d406b67045b301ad8c076be03b5e01dad80ed68076ae03b5601da980ed480b4de07a6b02d3381e98c074be03a5e02d2e80e95c074aa03a5301d2901693c0949604a47035218168fc0b47a06a3b03d1c8168dc0b46a06a330351880e5bc072d60396a01cb3822598072c60395701cab00e5540729e0694e01ca681a530072960394a01ca38125180728a0494401ca180e5080727e0693e01c9e81a4f0072760393a01c9c80e4e00726e0693601c9ac344d0072660393201c9880e4c00725e0792e01c968271bc138dc09c6304e3100edbc076c603b4701da28129bc094c603a4f01d2680e92c0749204a470252280e90c0748203a3f01d1d80e8dc074660596f03cb181e52c0f2920393f01c9b80e4cc0925e0492b0249381248c13afc03c7f01e3980f164078aa04b7f025b9812da4096aa03b4f01da580ed1c0768605a7f03d3981e9640b4aa03a4f01d270169340748e03a4501d2180e9080947e04a3b0251b8128cc072fe0997e01cb980e5c8072b20395801caac2c5500728e0394601ca280e4fc0927c0393b01c9d00e4dc0926c0393301c9900e4bc0f25c0392d046b780f1bc078c603c5b01e2b812dbc0d6c604b5701da780ed2c0768e03b4309d3782a9b8274c60aa6201d2d80e968094ae04a5601d2780e9380749603a4a01d2380e9180748603a4201d1d80e8e80746e03a3601d198165bc0f2c60795b02cab80e53c0728e0394302c9f8124ec0926e0693302c978164b40f2560792902c938164940d246069210473f80f5fc07ae603d6b01eb38131fc0d8e604c6d02633813194078be03c5b01e2b80f14c0d6fe0fb7e035b981adc8096ce04b66025b280ed7c076bc03b5b01dad00ed5c076ac03b5301da90169fc0f4e607a6b02d3380e97c074bc05a5d01d2b80e954074a603a5202d2781292c0948e06a4302d1f8168f40d47607a3902d1b8168d40d46606a3101cbf8325f8072e60397201cb580e5a8072ce0896601cab80e558072aa0394f034a700e5340d2980394b01ca500e51c0928c03945024a200e50c072840393f0349f00e4f40d2780393b01c9d00e4e407270039370349b00e4d6122680393301c9900e4c4072600392f03c9700e4b411ade0dc6f05e3181b16c078ae04b6f025b1812d6c0769603b4701da18169bc0f4c607a5b02d2b81693c0b49a04a4b02d238169140f48604a3f0251d8128dc094660396f064b700e58c072c40395b01cad00e55c112ac0394709ca300e5140727e0393b01c9d00e4dc0926c0393301c9781e4b80725a13d6f056b704f58c15ac408c6f0362f81b174078ae03c5501db780ed8c076be03b5d01dad80ed64076ae03b5501da980ed440769603b470253781298c074b603a5901d2b80e94c074a204a4b01d1f80e8ec0746e03a3302cb781e58c092be0495d024ad812564092ae0495503ca981e5440f2960594701c9f80e4f80726e0393301c990124bc0925604927024918139fc09cfc04e7307f390235fc09ade04d6e036b680f1fc078e603c6f01e3700f1b4078d803c6b01e3480f19c078ca03c630263100f1860e8c003c5b01e2b812dfc096e604b5b025ac812d440769e03b4b01da380ed0c0b4fe07a73025378169b4094d604a6902533812994094c607a6103d2d81695c0749e03a4e02d2680e91c0748a03a4301d210128fc0947604a370251980e5fc192fc0397301cb900e5bc092dc0396d830b600e5ac072d40396901cb400e59c092cc03965024b200e58c072c40396101cb000e56c072b403957044ab00e51c0728c0394501c9f8124f80727a0693c01c9d80e4e80726e0493601c9a8124d0072660393201c9781e4b80725a03c6f01e31812dbc0d6c603b4f01da580ed1c0768609a6f04d3702698c134c403a4701d2301a8fc0d47c03a3b01d1d00e8dc0746c03a3301d190165bc0f2c60394f01ca700e51c072860394202c9f8124ec0926e0693303c9581e4a407afe03d730263f81b1cc098ca03c5f01e2d80f15c078a609b7e01daf00ed580d69c05a7f03d3980e97c074bc05a5d01d2b80e954074a603a5202d2781292c0948e06a4303d1c8168d4072fe0997e01cb980e5c8072ae0395601caa80e53c0d29c0394b01ca500e51c0928c0394301ca100e4e407270039358209a00e4bc0f25c0392d01eb682b17c118ba09c5b0662b823154138a603b6d01daf80ed740769e03b4b01da380ed0c154be04a5d0852d81a964214ae04a550552981a9441349e0ca4b0652382690c0747e03a3b01d1b80e8cc0f2c20795303ca881653c0f2960594703ca180e4fc0727c0393701c9980e4c80b25e0792b02c9381e48e26adf1056301e3780f18c078be03c5b01e2b80f14e1c6df0c363851afc20d6e0a6af0335301da780ed2c0768e03b4302d3781e98c0b4be07a5b02d2b81e94c0749e03a4e02d2680e91c0748a03a4301d210168fc0f47605a3703d1980e5be042dc0396301cb100e57c072b60395a01cab822558072a60394701ca300e5140727e0693e01c9d80e4e80726e0493601c9980e4c80725e0792e01c9680f1bc078dc03c6d01e3600f1ac118d403c6904e3400f19c078cc03c6501e3200f18c118c403c610463000f16c118b403c590462c00f15c078ac03c5101db780edb4076d603b6901db380ed94076c603b6101dad80ed64076ae03b5101da780ed380769a08a6f025368229ac0d4d208a670253282298c0d4c208a5b0452b80e93c0949a03a4b01d2480e91c0748a03a430352080e8fc0747603a3701d198165bc0b2da0596b02cb481659c0b2ca0596302cb081656c0b2ae0394f01ca70165340727e0393e01c9d80e4e4072660393202c988164bc0b2560592702c9180e1082508003b4b01da500e93c0749603a4701d2183e8fc0947a0fa3b0351c83e8dc0946a0fa330351880e53c072960394302c9f8164f40b25e0592b02c9381648c1f0640e830 18 262143 7 127 11 2047 21 2097151
def cc_65_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8ae707b6b519ebbb1aac8690369fa8e65b29508e4322898ea15227e8d9e62876665b15169069971a5fac5692b5073d125f3d6e4ddb031eb0af3120b646a310f7642d2104cd00026 0x11ade0bc6f05e3181f16c118ae04b6f06db701ad8c0d6c406b5b025ab812d3c0969a06b4b035a5012d1c1768c04b4502da181a9bc194dc06a630353101a9740d4b606a5a0352b8229580d4aa04a4f0252681692c0b49405a4702d230129140948805a4301d1f80e8f80747a0596f02cb181656c072960594702ca18164fc092760493702c998164bc0b25a0592b02c938164940b24608d6f09e3782b1b8278c60ac6203e2d81f1680d8ae06c5601db784ed8c116b603b5701da780ed340b69604b4901da380ed140968604b410253784e9b80d4c606a620352d81295c0949e04a4d02d2580e9240948e04a4501d2180e9040947e03a3b01d1b8165bc0b2c60595b02ca58165240b28e0594302ca08164fc072760393702c998164bc092560492702c918179fc0bcfc05e739fb390235fc0bade05d6e03eb680f1fc278e603c6f02e3700f1b4078d805c6b02e3480f19c078ca05c6302e3102f1867c8c008c5b01e2b812dfc276fc06b73035b9012dbc0b6dc04b6d025b6016dac0b6d204b67025b2816d8c0b6c406b61035b001ad6c096ae04b4f025a680ed2c0769403b4701da3012d140d4fe0ca7e0353981a9c80b4de05a6e03536cf49b00b4d605a6a02d348169a00b4ce05a6602d328169900b4c605a620353081a9800d4ba06a5b0352d01a95c114ac06a550452a01293c0949c04a4d01d1f80e8f80747a0597f02cb981656c0b2b20595102ca780e52c0728e0594302c9f8124ec0926e0593302c978164b40b2560592902c938164940b2460592102eb78175b80bac7575620463781717c0b8bc07c5daa9b7d48d8c0b6be03b5d02dad816d640b6ae03b5502da9d34d441169608b47a5937d2098c0b4be04a5d02d2d8169640b4ae04a5502d2981a9441149608a47a291fd088ee8046f3c23302cb781658c0b2960594902ca08164fc0b2760593702c998164bc0b2560592702c9180f1bc138c609b6f04db7026d8c136c406b4f035a70129bc094c603a4b01d2381290c0746e03a3502cb781e58c0b29e0394b01ca381e50c0927e0493d03c9d81e4e40926e04935024998124c40925e0492b0249381248c07afe09d730263f8271f8098e604c720262f81b178098ba04b7f025bf012dcc136e403b5b01dad012d64076ae03b56025a9812d440768e03b4601da28169fc0f4e605a6502d2f80e96c074ae07a53025278129340949607a49025238169140948604a410251f8128ec0946e04a3304cbf02e578072ac0494e024a601251a742880493e0349e0124d8092680792e01e3780f18c096de06b6301da780ed380768e03b4301da10269bc134dc09a6304d3100e91c0748c06a3f0351f0165bc0f2c60394f01ca580e51c072860593f0249d8124dc0d2660392f01c9681e4ac0f2520392701c9280e48c0724203d7f01eb98131fc0d8e603c5f01e2f013174078ae03c5501e2980f148076fe09b7e01db980edc8076ae03b5601daa80ed3c0d69c03b4d02d3f81e9cc0b4ca03a5f01d2d80e95c074a605a4f0252581291c0d48603a3f01d1e80e8ec0f47203a3702d1a80e8cc074620997e01caf00e5580d29c0494601c9f00e4f00726d3813403c970271bc138dc09c6304e3100edbc076c603b4f01da68129bc094c604a4f0252680e8fc0747c03a3b01d1980e8c80b2de0796301ca780e534072960394901ca380e5140f2860794101c9f80e4ec0726e03933024978124ac0924e0492301e3780f18c096de04b6301da780ed2c0768605a6f03d318169540749e03a4b01d2380e90c0947e04a3b0251b8128cc132dc0394e01ca30124f80926c0792e04c3782618c070960483b03c178160ac0b04e078230740c84a05407afe03d7e01eb98275c807ad208d6801e3f80f1cc078be03c5e01e2e812dfc096e603b5f01daf012d740769e03b4e01da580ed240768603b42025a08169fc0f4e605a6501d2f80e9780b4ba05a5c01d2d80e964074ae03a5501d2980e9480f4a207a5001d2780e92c0748e03a430251f8128ec0946e04a3304cbf00e57a6c2b80395601caa00e5380728c0493e0249b01e4b8070a53505001e3782718c096de06b63025a780ed2c0768e09a6f04d3702698c134c404a4f0252700e8fc0747c0596f03cb18165540b29e0394b01ca381e50c0b27e0493b0249b81a4cc0b25e0592d03c9581e4a40b24e059250349181a48407afe09d730263f8271f80d8e606c720262f813174078b603c5a01e2b80f158098aa06b7f04dbf01adcc0d6e404b5f025af012d740769e03b4e01da68169fc0f4e605a6502d2f80e96c074ae07a5302d2781292c0948e06a4302d1f8168f40d47607a3902d1b8168d40d46606a3104cbf02e578072ac0694e034a6012518092880693e0349e01a4da662680792e01e3782718c136de09b6e04db1826d88134de09a6305d2780e92c0748e0ba4305d1f8128f42b47606a390ad1b8128d41746606a3102cb781e58c0b29e0394b03ca480e51c0f2860794102c9f80e4f40f2760793901c9b80e4d40f2660793102c9781e4ac0b24e0792304e3782718c136de09b639c9a7cdcd2e6868f3234302d3781e98c0b4aa05a4f03d2581691c0f48605a3f03d1d8168dc0f4660996e988a700e5180d27c0493603c9700f1bc078da08c6b04e3480f19c078ca08c630463082316c118b203c5704e28816dbc116dc05b6d045b6016dac0b6d405b6902db4016d9c116cc05b6504db2016d8c0b6c405b6102db0016d6c0b6b405b57045ab016d3c0f69c05b4d045378129b4114d606a6904533812994114c606a610452d82295c1b49e03a4b01d2383690c0b47e04a3d02d1d81a8e40b46e04a3502d198168c40b2de0596d02cb58165a40b2ce0596502cb18165840b2b60595701ca580e5280b2920394701ca301650c0b2820393701c9b00e4d40b25e0592b02c9381648c0b69605b4a02d278129340b49605a470252281690c1747e0ba3b05d1b82e8cc0728e0394601ca28164ec172740593902c9b8164d80b2660593102c978164ac0b24e0592306dac81ed2c0f69215a4f0252685692c0d49215a470252285690c0d4820da3f01d1d80e8dc1b4660394701ca280e4ec072740393701c9b0164cc0b25e0592b02c9381648c0b69e07b4e02da683693c0749603a4706d218168fc0947a05a3b0351c8168dc0946a05a3302d1880e52c072940594901ca380e5180b2860594101c9b80e4d80726a0592f02c9581649c0b2460d84f01c2580e11c1b0860583f02c1e8160ec1d0720583708c1a8160cc0b0621182f0741584609c1d0460581f02c0d81605c0b0260dc6905e2ccb9160078aa03c5402dac816d600b6ab2d35402da781ed380b69a06a590252a83693c0749603a4706d218168fc0947a05a3b0351c8168dc0946a05a3302d188165640b2aa0394b01ca50165240728e0394602ca18165040726e0393601c9a8164bc0b2560592702c91cb016007afa03d6f01eb580f59c07ac605c7d93a3e0171bc0b8d605c6a02e338231980b8c603c5f01e2f017174076fa09b6f05db5822da8176ce08b6604db1816d2c0b69407b4903da40269bc274d613a6704d3180e97c074b603a5701d2981693c0949a05a4b0352481691c0948a05a4302d2082e8fc0947a0ba3b0351c82e8dc0946a0ba33035188165bc0b2d60596702cb180e56c072b40395901cab80e558072a60595101ca380e5180728a0593b05c9d0164e40f2700593702c9b0164d40b2680593302c988164bc0b2560592702c918239fc11cfc0de7201ebf80f5cc07ada03d6701eb28171fc198fc05c7302e390171b40b8d605c6a02e338231980b8ca08c6401e2f80f1780b8ba08b7f06dbf022dcc116e403b6701db300ed940b69605b4a03da481ed200b68e05b4602da1816d080b68205b4006d3f8369cc114d608a6701d2f80e96c074ae03a5302d278129340b49606a4902d238129140b48605a410451f8128f41147606a390451b8128d41146606a3102cbf8165f80b2e60d97202cb581659c072b60395a01cac80e55c072ac0395302ca880e51c0728c0394502c9f8164f40b2760893a02c9c81e4e00b26e0593602c9a8164d00b2660593102c978164ac0b24e0592304f3f00f5fc07ae603d6502e3f8271f80b8e605c7202e32823190078be03c5e02e2e826df8076bc05b4e02da6016d180f68809a7f04d3980e97c074b603a5701d2981693c0949a05a4b0352481691c0948a05a4302d2081a8e40946a0597f02cbf0165cc132e40395b01cad00e564072ae0395601ca98165440728e0394601ca28164e40f2700593502c9a0164bc0b2560592702c9182b5bc13ad60ad6704eb180f18c078be03c5b01e2b80f14c076c609b5f055ad82ad5c136a60aa6f0553582a99c154c609a5f0652d83295c134a603a4f01d2580e91c074860aa3f0551d82a8dc154660396f02caf81656c0b2ae0595301ca580e51c072860593b0549d0164dc0b26c0593501c998164bc0b2560592702c918175b4158be08c5d04e2d83315c118aa09c53939b081ed4c0f6a203b4f065a580ed1c136860aa5f0252e83696c0d4b20da570252a82a94c0d4a209a4f0652583291c134860da3f01d1d80e8dc1b4660596d01caf80e5740b29e0594b02ca381650c072760393702c998164bc0b2560592702c9184f1bc118da09c6b09e33823194138c603b6f01db681edac0f6d203b6701db2812d8c096c203b4f06da580ed1c1368604a630253081293c0949604a47025218128fc0947c03a3b01d1b8128cc1b4640496f01cb68125ac092d20396701cb281258c092c20594f02ca581651c0b2860393b01c9b8164cc0925e0492b0249381248c09cfa04d6f026b68135ac09ace08d65026b180f1bc078da04c6b05e3480f19c078ca04c630263080f17c1b8b603c5704e29812dbc096dc04b6d025b6012dac096d405b6902db4012d9c096cc05b65929b2012d8c096c404b61025b0016d7c0b6b605b5a02dab822d580b6a605b4f03da7016d34094e204a5f0252d81295c094a604a4f0252700e92c0748e04a4306d210128fc0947a04a3b0251c8128dc0946a04a33025188125bc092da0496b02cb481259c0b2ca04963024b081657c0b2b60595702ca980e52c072940594901ca380e5180b2860594101c9b80e4d80726a0492f0249581249c0924609c5f09e2d823168278ae08c5604e2980ed7c1b6b603b5704da980ed3c0769a07b4b03da480ed1c0768a06b43035a081297c0d4b604a570352981293c0949a04a3f06d1f00e8ec0746e06a330351901657c0b2b60595702ca981653c0729a0594b02ca480e51c0728a0594302ca080e4ec0726e0593302c978124ac0924e0592301eb78375ac07ace09d6302e378171ac0b8d405c670463301718c0b8be07c5e02e2e812df4096de06b6b025b381ad8c096be0db5e01dad80ed5c0d6a606b52025a7812d340b69606b49025a3812d140b68605b410253e81a9bc0d4d606a6a035338229980d4c606a5f05d2f00e96c074b403a5701d2b01a94c0d4a405a4f02d270169340b49805a4b02d2501a9240d49005a4702d2301a9164648805a4302d210169040b4800596f02cb581659c0b2c60395b01cad016564072ae0395602ca98165440728e0394601ca28164fc092760493702c998164bc0b25a0592b02c9481649c0b24a0592302c908275bc13adc09d6304eb100edbc136c607b5b03dac8129bc094c604a5f0252e81296c094b204a570252a81294c094a204a3f01d1d80e8dc094660596f02cb180e55c072aa0393b01c9b8164cc0925e0492b0249381248c13afc03c7f04e3982f164078aa05b7f04dbf016dcc0b6e405b5902dac016d56426a805b4f03da7016d34094fe04a73025348129540949e03a4b01d2381290c0947e04a3d0251d8128e40946e04a35025198128c40b2fe0597e02cb98265c80b2b20595501ca580e5280b2920394701ca301650c0b2820393701c9b00e4d40925e0492b0249381248c0dcfa08d7d026b680f1b4178d203c6505e3082adb80b6da0ab6c02db5016da40b6d00fb6602db2856d900b6c405b6102db0016d68116ac07b4e02da681a9c40947a06a390251a8168c40b2da0596902cb2816584072940594901ca30165040726c03935 18 262143 7 127 11 2047 21 2097151
def cc_65_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd46a33ea6ca8a71628bf0d2e3b1b4e82bfa8ab49685509a2e656a48af5a19a48189df1a9776a1c1b86b89d855259eed54a64a361112f3d4e0c5602bab493b618b8845ba05f70002f 0x1f9f411afa05d6d01e3682f1a4078ca0bc61025b681ada4096ca06b61025a680ed280768c04b450353e82a9f0154dc06a6d0553601a9a80d4d206a6807d3301a9942b4c806a620353081a9800d4b408a56025270129340747c03a3d03cb88164b40f252059250349081f5b4118da05c5f02e2e82ad7c076ba0fb5bb01ac83ed5c076aa0ab53ad9a8822d2c1168e0aa5f0252e8a296c0d4b228a570252a82a94c0d4a208a4b04523d7c8fc1f4760fa37af11981e5840b28e0593f03c9d8164dc0f2660592f03c9581649c0f2460ad6d0462f823174118ae08c55055b081ed4c0f6a208b4b01da382a97c094ba0aa5b0352c82a95c094aa0aa530352882292c1148e0ba3f01d1d80e8dc174660395f01cae81e56c0f2b20595701caa81e54c0f2a20594702c9f80e4ec0726e0793302c9781e4ac0b24e079230462d80f15c156da05b5b02dad022d5c0b6ac0ab4f05da702ad34114b608a5705d2780e92c0748e0ba430551f8128f41547606a390551b8128d41546606a3102cab81653c072960394703ca18164fc0b27a0793b03c9d0164dc1526c0593502c9781e4ac0b24e07923046b780f1bc178c608c5b0462d00f15c118ac0db6fae1b702ed8eb66c405b5b02dad022d5c0b6ac07b4f03da701ed34274de13a630452d82295c1749e03a4b01d2382e90c1747e04a3d09d1d81a8e42746e04a3505d1981a8c40b2de0796302cab81653c072960794901ca381e50c0f2820593f01c9e81e4ec0726e0393502c9781e4ac0b24e07923046b7dbd1beda8c608c5b0462bdacdbed26c608b5b045abd9cd3eca69763347b09a18169bc0f4c605a5d02d2b8169540b49e07a4b02d2381e90c0b47e07a3b02d1b81e8cc0f2df5d16e03cb181e5880b2ae0595602caa81e53eb429c0794b01ca501e51c0728c0794303ca101e4fc0d27c0793b0249d01e4dc0926c079330349902316c078ae08b57045ab02ad3c1569c0ab4d0452d82295c1749e03a4b01d2382e90c1747e04a3d05d1d81a8e41746e04a3505d1981a8c40b2b60594f01ca580e51c0b2860593702c9a8164bc0b2560592702c918235b40b8da07c5b03e2d550d84116b608b57055a780ed341f6975834907da380ed14156874e341a513082296c114ae0aa4f0252689e92c0d49227a470252282a90c0d4834723f07d1d83e8de7e4660596d02cad8164fc0b2760593702c998164bc0b2560592702c9181f16c0f8b403c5701e2b00ed84076b603b5701da580ed24114b608a57065278129341949606a49065238129141948606a4101d1f80e8ec0746e03a3302cad80e52c072920394701ca180e5040727e0393b01c9b80e4cc0b25e0592b02c9381648c07cfa03d6f01eb700f5b407ad803d6b01eb50175a6acad003d6701eb30175940bac803d6301eb100f58407ac003c6f01e3680f19c118ca05c5f02e2f01f174076e203b5f01daf00ed74076b803b5b01dac80ed5c076aa03b5302da900ed46a26a003b4b01da380e9bc074da03a6b0353480e99c094ca03a6301d3081697c094ba05a5b02d2c81695c094aa05a530352882292c1148e03a3f01d1d80e8dc074660396f01cb680e5ac0b2d20396702cb280e58c072c20594b02ca48165040727e0393b01c9b80e4cc0b25e0592b02c9381648c0fad608c6b01e3380f17c078ba0ac5b0562d00f15c158ac03c5502e29822dac116d408b67045b300ed7c076ba05b5b02dad016d5c0b6ac03b5501daa016d4c114d608a670552f82a96c154ae0aa5307d2780e92c0748e0fa430551f82a8ec0d4720aa370551981a8c40b2d60594f01ca580e51c0b2860593f02c9e8164ec152740593702c9b0164d40b2660592f02c9581649c0b24607c5b03e2d02315c0f8ac08b5b01dab80ed1c0768a08a5b0452b83293c0949a0ca4b0352483291c0948a0ca43035208428fc0747603a370851981656c0b2960594902ca381650c0b2820593f01c9d80e4dc0b2660592f02c9581649c0b24605e71aa3380175bc0badc07d6d01e3e80f1bc0b8dc03c6d01e360171ac0b8d203c6701e3281718c0b8c40bc61a823002316c078ae03b7d02db7816db8196db5336c02db5816da80b6d205b6802db3816d980b6ca05b6402db1816d88156c34e360045ad822d68116ae08b5602d378129b40b4d605a6902d338129940b4c606a610452d82295c2749e03a4b01d2384e90c1947e04a3d0651d81a8e41946e04a350651981a8c40b2b60595902ca881653c072960394702ca18164fc0b27a0593b0649d0164e40f2700593702c9b0164d40b2680593302c988164bc0b2560592702c9180f5b4078be03c5d01e2b823154076ae03b5606daa81ed2c0768e03a5f01d2d81a964074ae03a5301d2882292c1148e0ba3f06d1d8368dc174660395f01cae80e56c072ae0595501ca981652c072760393701c998164bc0b2560592702c9180f1b4118b608c5a0462b823158176da07b5b045ab816d3c0b69a08a5b0452b82e93c1749606a4905d2382e90c0d4820ba3f05d1d82e8dc174660595b02ca78165340b2960b94a02ca38165180b28a0594402ca180e4ec0b26e0593302c978164ac0b24e05923056b682317c118ba08c570462a82ad840b6a605b51045a580ed1c154be04a5d0552d81a964154ae04a550552981a9441149608a4705d1f80e8ec0746e0ba3302caf8165740b2b60395902cab816554072a60395102ca58164fc072760393702c998164bc0b2560592702c9182316c078ae0ab6d03dad81ed68116ae07b56055a782ed381569a08a5b0452b82e93c0749603a4705d2182a8fc0947a0aa3b0351c82a8dc0946a0aa330351881656c0b29e0394b01ca381650c0b2760a93a02c9c8164dc0b26c0593302c988164bc0b2560592702c918235bc078df5146e05e31d41188118b608c5a01e2b8231581b6df4f36e05db1d38d880f6b607b5a045ab81ed580b69e05b4e02da684e9bc274c608a5b0452b82e93c074974424901d2382e90e7c4820ba3f0251e84e8ec0d47213a370251a82e8cc0d4620596f02cb181656c0b29e0594d01ca580e51c0b28a0594301c9d80e4e40b26e0593301c988164bc0b2560592702c9181f16c0f8b404c570262b022d6c116ae0cb4f01da6832d2c176920cb4701da2832d0c1768204a610252d81295c0949604a490251f8128f80947604a370251984e8c80b2b60494b024a481251c092860494102c9f8164ec0b26e05933024978124ac0924e049230273e8135bc09adc04d6d026b60135ac09ad405d69a62b401359c09acc05d6502eb201358c09ac404d61026b00131bc098da04c670463281717c0b8bc07c5d025b780edb4096d613b69025b380ed94096c604b6102daf80ed740b6b605b5902dab80ed540b6a613b51045a5822d1c094e204a5f0252f012974094b804a5b0252c81295c094aa04a5302d290129440d4a004a4b025238128fc0947c04a3b0251b8128cc274640496f024b68125ac0b2d20496702cb281258c092c20594b02ca48165040b27e0593b02c9b8164cc0925e0492b0249381248c0fad608c6b0463382b17c158b60ac570562981adac096ce04b5f025ae81ad6c0d6b404b57055ab012d540b6a604b4f07da701ad2c0968e06b43035a101a9ac0d4d406a670453301297c094ba05a5b02d2d01695c0b4ac04a550252a01694c0d49e0fa4e0352581a91c0d48606a4202cb581653c0b2960594702ca18164fc092760493702c998164bc0b25a0592b0349501649c0b24c0592502c9181f16c0f8b406c570362b022d6c116ae0cb4f01da6832d2c176920cb4701da2832d0c1768206a5b0252b81291c0948a04a3f09d1f01a8ec0946e06a330351901656c0b2960594902ca381650c0b2820593f02c9d8164dc0b2660592f0249581249c0b24605e71a53380175bc0badc07d6d02e3780f1b40b8d605c6902e3380f1940b8c613c610462d82315c096fa04b6f02db7012db4096d805b6b02db4812d9c096ca05b6302db101ad840d6c006b5b025ab812d3c2769c06b4b025a381ad0c0d68404a7d02d378169b80d4db4926c02d358169a80b4d205a6802d338169980b4ca05a6402d318169880d4c206a600352d81a9680d4ae08a560352784e9380d49603a4a0352380e9180d48606a4202cad8165640b2a20594f02ca581651c0b2860593f0249d8124dc0b2660592f02c968164ac0d2540592903c9401649c0b24c0592502c9201648c0b24208e7d02ebe81f5a81f8e203c5d05e2c80f154178a204b7d055be012da8116cc0ab5e025ae82ad70096b404b59025ac03ed58096aa1bb54025a9012d44096a006b4e025a68129c41f4e004a5e0252e812970094b204a55055290129440d4a003a4a0252480e9180948203a3601d1a8165f40927a0593902c9a8124c411ade13c6f0563704f18c158c407c5b03e2d01315c098ac03b6f09db1822d6c076ae03b4f01da6816d2c0b69203b4701da281ad0c0d68204a6f0253701298c274c404a5b0252b80e93c0749a04a4b0252481291c0748a04a430252080e8ec0947203a37025198128c40b2de0596302cad81252c0929204947024a18125040b27e0393b01c9b8164cc0925e0492b0249381248c0bcfe05e7e02f39d1d9c811afe05d6f02eb701f5b4078fe13c7301e3780f1b40b8d605c6901e3380f1940b8c60bc610462d80f15c096fe0cb7e025b9812dc8096de05b6e025b6d18db0096d604b6a025b4812da0096ce05b66025b2816d90096c604b62025b0812d80096b604b5a025ab822d580969e06b4e025a68129fc094fc04a7309d390129bc094dc04a6d025360129ac094d204a670253281298c0b4c404a610353001296c094ae03a4b01d250129240748e03a46025218129040746e03a3601d1a8165fc0b2e60595b02cac8165440b29e0394b01ca381650c0927e0493d0249d8164e40926e05935024998124c40925e0492b0249381248c11ade0dc6f05e3181f16c078ae04b6f035b181ad6c096ae04b4f025a6816d2c0968e04b45035a180e9bc194dc03a6301d3100e96c074b403a570452b00e91c2748c03a4501d1f81a8f80747a0596f02cb181656c072960394701ca18164fc092760493702c9980e4bc0725a0392b01c938164940724608d6f09e3782b1b8278c60ac6203e2d81f168078ae03c5601db780ed8c076b603b5701da780ed340769603b4901da380ed140768603b410253781a98c0d4b604a57025278129340b49605a49025238129140d48606a4101d1f80e8f80746e03a3301d190165bc0b2c60595b01ca580e5240728e0394301ca080e4fc072760393701c998164bc092560492702c918179fc0bcfc05e7307f390235fc0bade05d6e03eb680f1fc078e603c6f01e3700f1b4078d803c6b01e3480f19c078ca03c6302e3100f186888c003c5b01e2b812dfc0d6e604b6f025b6816dac0b6d204b67025b2816d8c0d6c206b5b025ab80ed3c0769c04b4d01da380ed140768603b4201d3f8329f8074e603a7201d378169b8074db4326c01d3580e9a8074d203a6801d33816998074ca05a6401d3180e988074c203a6001d2d80e968074ae08a5601d2380e9180748a03a3f0351f00e8f40b2fe0597302cad8165640b2a20394f01ca580e51c072860593f0249d8124dc0b2660392f01c9680e4ac072540592903c9400e49c0724c0592502c9200e48c0724208d6f01e3780f18c078b603c5709db782adb8276c60ab6203dad81ed68076ae03b5601da780ed380769603b4a01da380ed180768603b420253781298c094b604a5701d2780e9380749603a4901d2180e9080948204a3f0251e8128ec0947204a370251a8128cc094620596f02cb181656c0b2b20595101ca780e52c0728e0394301c9d80e4e40726e0393301c988124bc0925604927024918179fc0bcfc05e7307f390235fc0bade05d6e03eb680f1fc078fc03c730663900f1bc078dc03c6d01e3600f1ac0b8d403c6902e3400f19c078cc03c6501e3200f18c0b8c403c61a0a3000f16c118b403c5701e2b00edfc076e603b6f01db680edac076d203b6701db280ed8c076c203b5b01dab80ed3c0769c03b4d0253f8129cc094de04a6d025358129a4094ce04a6502531812984094b604a5701d2780e9380949a03a3f01d1f00e8ec0747203a3301d190128c40b2fe0597302cad8165640b2a20394f02ca680e52c072920394701ca280e50c0b2820393f01c9d80e4dc072660492f0249581249c0924603842094200239f40bafa07d6a07e3880f174178b203c5505e2881adc40d6e00ab5e025ae812d700d6b204b55035a901ad440d6a004b4d01da500ed180968a06a710353801a9a8114cc0aa5e0352e82a9700d4b406a590352c03e9580d4aa15a540352901a9440d4a004a4e0252680e8f80747a0597d02c968164a40b24a05921 18 262143 7 127 11 2047 21 2097151
def cc_65_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcee7f24aec2ecaf7a8b9c86cd34af286a3b2a4a8a81a2996e255218e8da2d9986e91f5cc78e91bbd06a69182ce5c29147d24b6d0ffdc396d0b6de272d06d5f148d8245c04c880026 0x78be03c5e0462e80ed7c076bc0fb5d045a581ed1c074be03a5b01d2b80e94c1149608a4705d1f83e8ec1f46e0ba3301caf80e56c072b20395701ca981e5440f2960594701c9b8164bc0f2560592703c9180f17c178b77f45a01e2bdf9158138a609b5f05dad822d681f6ae08b5604da981ed3c0f69c07b4d04d2f84e96c274ae09a5305d2780e92c0748e0ba4305d1f8128f41f47606a3907d1b8128d41746606a3102caf81e56c0b2ae0795301ca581e5240728e0794303ca080e4dc0726a0592f03c9581649c0f24609c5fc922de3d15c138a609b5fc69ade28d5c136a78834fc31a5e08d1f0068605a6d02d2f81e96c0b4ae07a5302d27c549380f49605a4703d2181e9080b47e07a3b02d1b81e8cc0b2da0795f03cad81e5680f2ae0895603ca981e53efa29c0794b01ca501e51c0728c0794303ca101e4fc0d27c0793b0249d01e4dc0926c079330349900f1bc138c609b6f04db7026d8c136c409a6f04d3182e93c0749603a4705d2182e8fc0947a17a3b0351c85e8dc0946a0ba33035188165bc0b2c60594f02ca680e52c0728e0594502ca18164fc0b27a0393b01c9c8164dc0b26a0593301c988164bc0b2560592702c918275bc13adc09d6304eb100edbc136c606b5b035ac8129bc094c603a5701d2a80e8ec0746e04a3302cb781658c092be0495d024ad8125640b2ae05955024a98125440b27e0393b01c9b8164cc0925e0492b0249381248c13afc03c7f04e3982f164078aa04b7f04dbf012dcc096e404b59025ac012d56f46a804b4f035a7012d34094fe04a7e025398269c8094b204a5501d2580e9280949203a4701d2301290c0948203a3701d1b00e8d40b2fe0597302cb48165540b29e0394b01ca381650c0927e0493d0249d8164e40926e05935024998124c40925e0492b0249381248c13ade09d6e04eb1827588076de03b6301dab80ed54094de06a630352d81a9640747e03a3701d198165bc0b2c60395f01cae80e56c072b20595702caa80e54c072a20393f01c9d80e4dc072660592f0249581249c0b24609d7e01e3f80f1cc078b203c55025bf81adcc0d6b204b5501da780ed380969a03b4701da280ed0c0768403a7f04d3f00e9cc074e403a5901d2c00e956f04a803a4701d2300e9140747e06a3e01d1e8165fc0b2e60596902caa80e53c072960394701ca18164fc092760493702c9980e4bc0725a0392b02c9480e49c0b24a0392301c9080f1bc078c609b6f04db7026d8c136c403b4b01da50129bc094c603a4f01d2580e90c0947e04a3d02cb781658c0b2b20394f01ca580e51c072860593f02c9e80e4ec072720393701c9a80e4cc072620492f0249581249c0924609c6e01db780ed8c0769203b450253781298c0949204a4501d1f80e8ec074660596f02cb18165640b28a0393f01c9d80e4dc072660492f0249581249c092460986f04c3183a1242508a0383b0241581607c0b0360581702c098275f8078fe03c7e01e398271c8078b37645801e2a80f150076fe03b7301dac80ed540769e03b4e01da68129fc094e604a590252a80e93c0749c04a4d01d1f80e8f80747603a3901d1980e8c8094620597f02cb98165a40b2aa0394f01ca70165340b2980394b01ca480e51c0728a0394301ca10165040f2800393f01c9d80e4dc072660492f0249581249c0924603842ba8200275bc13adc09d6304eb100edbc136c604b5b025ac8129bc0d4c603a5b01d2c8128fc0747603a3702cb781658c0b2be0595d02cad8165640b2ae0595502ca98165440b27e0393b01c9b8164cc0b25e0492b0249381648c13afc03c7f04e3982f164078aa04b7f04dbf01adcc0d6e406b59025aa812d3c0969a03b4b01da500ed1c0768c04b450353f8269f80d4e606a72035328229900d4b206a580352adcc9500949e04a4e0252680e8fc0747c03a3d02cbf8165cc0b2d20595502ca780e52c0728e0594302c9f8124ec0926e0593302c978164b40b2560592902c938164940b2460592104e37026dbc136c77b34901da28269bc134c606a4902522de48feee47774237b91198165bc0b2c60595902ca28164fc0b2760593702c998164bc0b2560592702c9180f17c078ba05c5702e2a80ed4c076a203b4b01da383297c094ba0ca5b0352c83295c094aa0ca530352882292c1148e03a3f01d1d80e8dc074660395f01cae80e55c072aa0395302ca380e4fc072760393701c998164bc0f2560592703c9180f9f407ade03d6d01eb3823594078e203c5b01e2b80edbc076da03b6b035b480ed9c096ca03b6301db0822d6c116ae03b4f01da580ed1c0768603a6f01d3680e9ac0f4d203a6702d3280e98c074c205a5d02d2b8169540749e03a4b01d2380e90c0b47e07a3b02d1b81e8cc072de0396e01cb680e5b0072d60396a03cb481e5a0072ce0396603cb2dc0590072c60396201cb080e5800b2ae0595602caa80e53c0729c0394b01ca500e51c0728c0394301ca101e4fc0d27c0793b0249d01e4dc0926c079330349902316c078ae08b5b02dad016d5c0b6ac03b4b01da502296c114ae10a4f01d2580e91c214860ca3f0251e8328ec0d4720ca370251a8328cc0d4620595702ca780e52c0728e0794302c9f8164f40b26e0593503c998164bc0f2560592703c9180f5f411ad603d6701e3e8231ac118d408c6704633022dac116ce13b5f01dad80ed5c276a60cb4f025a6832d2c0d6920cb47025a2832d0c0d68205a6d02d338169940b4be03a5b01d2b81e94c0b49e05a4d03d2581e9280f49207a4802d238329180b48a05a4403d2181e9040b47e07a3b02d1b81e8cc0b2ce0596602cb281e57c172bc0395b01cad00e55c072ac0795303ca901e53c1529c0794dad8a601e52c0f2940794903ca401e51c1928c07945b70a201e50c0f2840794103ca001e4fc0d27c0793b0249d01e4dc0926c079330349901317c098ba05c5702e2a832d7c076ba0cb5b05dac832d5c076aa0cb5305da8822d2c1168e04a530252881292c0948e04a3f0251d8128dc094660495f024ae81255c092aa0495302ca38164fc0f2760593703c998124bc0925604927024918139f409ade04d6d026b3823594098de03c6d0263584f1a4098ce03c6502631813184118b608c57025b8812d6c096ae04b4f025a7012d2c0968e04b4309da10129bc094da04a6b03d3481299c0b4ca04a63025308169740b4ae05a5502d2781e92c0b48e07a430251f8128ec0946e04a33024b78125b8092da0496c024b58125a80f2d207968024b38125980f2cb6c164024b1812588092c20496002cab8165580b2aa0794f09ca701e52c072940794701ca301e50c0f2840493f0249f0124ec09274049370249b0124cc0926408c5b0462b81ad6c096ae04b4f035a5812d1c0d68606a5b02d2d01695c0b4ac0ca4f05d2703292c074940ca4701d2303290c1748404a3b0251d01655c0b29e0794b02ca381e50c0b27e0493b0249b81a4cc0b25e0592d02c938164940d24608d6b046b38131f40d8d604c670262f84f1780d8b604c570362981b148096fa06b6b035b501ad9c116cc06b5f09daf01ad6c076b406b5701dab01ad4c0d6a405a6d02d338169940b4be07a5b02d2b81e94c0b49e04a4b0252381a90c0b47e05a3d0351d81a8e80f47207a3802d1b81a8d80b46a05a340351981a8c40b2ce0596602cb281e57c272bc0795b01cad01e55c072ac0795303ca901a53c0d29c0494b024a501251c0928c06943034a101a4fc0d27c0693d0349e01a4ec0d2740793903c9c01a4dc0d26c07935b509a01a4cc0d26406931034980235bc078de13c630462d80f15c276de0ab6e09db182ad88096b604b5a02dab816d580d69e06b4e01da580ed280768e03b4603da181ad08094de04a630252d81295c0749603a47025218128fc0747a04a3b0251c80e8dc0746a04a33025188165bc0f2c60595702ca780e52c0728e079430249f8124f40926e04935024998124bc0925604927024918239fc07afe13d73046b580f59c098fe0cc7e026398131c8098d604c6a02633823198098be06c5e0262e812dfc096fc04b7309db9012dac096ce03b5b01dad012d64076ae03b56025a9812d440768e03b4601da28169fc0f4e605a6d02d338169940b4be03a5b01d2b81e94c0949e04a4d0252581e9240948e05a45025218129040947e04a3b0251b8128cc0f2ff5f17e03cb981e5c80b2ce0596602cb281e57c172bc0395b01cad00e55c072ac0795303ca901253c0929c0494d024a601252c092940794903ca401251c0928c07945b40a201250c0928404941024a00124fc0927c0493b0249d0124dc0926c04933024990235bc078de03c6301e2d80f15c096de06b63035ad812d5c0769e03b4701da184e9bc154dc13a630553100e96c074b405a5702d2b00e93c0749c03a4b01d2500e91c0748c03a4301d2101a8fc0d47c04a3b0251d0128dc0946c06a33035190165bc0f2c60595701ca780e52c0728e0394302c9f8124ec0926e0693301c9780e4b40724e0392501c918239fc07afe03d7301eb580f59c098fe06c730363581319c078be03c5e0262e80f15c078aa03c5301e2900edfc196fc03b7301db900edac076d403b67045b300ed5c076ac03b5501da781ad380769a05a7f03d398169b40b4ce05a6501d2f80e96c074ae03a5302d2781292c0948e06a4301d1f80e8f40747603a3a03d1c81e8e00746e03a3602d1a8168d00746603a3103cbf83e5f80f2e60797202cb38165980b2ca0395f01caf00e56c072b40395701cab00e54c072a40694f034a701252c0929404947024a301a50c0d2840393f01c9f00e4f4072780393b01c9d01e4e40f2700393701c9b01e4d6cc2680393301c9900e4c40726008d6f09e3782b1b8278c60ac6202e2d817168078ae03c5601db780ed8c076b603b5701da780ed340769603b4901da380ed140768603b410253781298c094b604a57025278129340949604a49025238129140948604a4101d1f80e8ec074660596f03cb181655c0729e0394d01ca580e51c0728a0393f01c9d80e4dc072660492f0249581249c0924608e7f01ebf80f5f807ae60cd7201eb58235a807ad208d6801eb380f59807ac203c7f01e3980f1ac078ce03c5f01e2f00f174096fe04b73025b5812d9c076be03b5e025ae80ed3c0769c03b4b01da480ed0c0768404b4102d3f81e9cc0b4da05a6702d3280e97c0b4ba03a5b01d2c80e95c074aa03a5303d2880e93c0749603a4701d218128fc0947604a370251981e5fc1f2fc0797303cb901659c0b2cc0596501caf80e5780f2bb6415c01cad80e568072b20395801cab80e558072aa0395401ca980e5480f2a20795001ca780e538072960394a01ca380e51807286039420249f8124f8092760493a0249b8124d8092660493201c2904a14011ade03c6f09e3182316c078ae04b6f035b181ad6c096ae04b4f01da580ed1c274de0aa6e09d3182a9880d4b605a5a02d2b8169580949e04a4e01d2580e9280748e03a4603d218129080747e03a3e0251d8128e80946e04a360351980e8c80b2de0796302cae81655c0b2aa0594f01ca580e51c0f2860593f0249d8124dc0d2660592f02c9681649c0b24a069230473f80f5fc27ae608d6b01eb38131fc278fc06c730363901b1ac098ce04c5f0262e80f16c078b403c5701e2b0131540d6fe0cb7e035b981adc80d6d606b6a035b3822d98096be04b5e025ae80ed3c0769c03b4d02d3f81e9cc0b4da05a6702d3281697c074b603a5703d2981693c0949604a47035218168fc0b47a06a3b03d1c8168dc0b46a06a330351881e5febc2fc0797303cb901659c0b2cc0596503caf82e578072b60395a01cab80e5580f2a607952034a781a538092960494a024a38125180d286069420349f81a4f80d27a0693c0349d81a4e80f272079380349b81a4d80f26b621340349981a4c80d262069300462d80f15c116ae08b56055a782ad381569a08a5b0452b82e93c0749603a4705d2182e8fc0947a0ba3b0351c82e8dc0946a0ba330351881655c0b29e0594d01ca580e51c0b28a0794303c9d81e4e40b25e0792b02c9381e48c0fcfa08d7d02eb680f1b4178d203c6505e3082adb8096da0ab6c025b5012da4096d00fb66025b286ed90096c404b61025b0012d68116ac06b4e025a68129b4094d204a650253080e9280949203a460252080e8d80746a079710249e81e4e40b26a04931 18 262143 7 127 11 2047 21 2097151
def cc_65_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdcc7cad9eccbf84dddb2c34b43c6f7efbc0b8cc6b5dba72ca89a69834a423d8c09204587c891c9526aeed98a65b361543149f65102f38774c0c22a4bc87c315d843e32047640023 0x4f1bc118da09c6b09e33823194138c603b6f01db681adac0d6d203b6701db2816d8c0b6c203b4f06da580ed1c1368604a6f01d368129ac094d203a6701d3281298c094c204a4f0252581291c0948603a3b01d1b8128cc092c60496102ca781652c0b28e0594302c9f8164f8072760393702c998364c80925e0492b0249381248c0bcfa05d6f02eb68175ac0bace08d6502eb180f1bc078da05c6b05e3480f19c078ca05c6302e3080f17c1b8b603c5704e29812dbc0b6dc04b6d02db6012dac096d404b69025b4012d9c0b6cc04b65cf1b2012d8c096c404b61025b0012d7c096b604b5a025ab822d58096a604b4f035a7012d34094de04a6d025358129a4094ce04a6502531812984094be04a5b0252b81294c0749603a4a0252480e91c0748c04a430252080e8dc0746c03a3502cb881657c0b2b60595702ca981653c0b29c0394b01ca381650c1b2840493f0249e8124ec0b2720493702c9a8124cc092620492f0249581249c092460fc6f046368271ac1f8ce08c6504e3180edbc076da03b6b01db480ed9c076ca03b6301db080ed3c0769603b4701da18129bc094da06a6b0353481299c094ca05a6302d3081293c0d49604a470352180e8fc0746e03a3301cb180e5840b29e0594b02ca381650c0727e0393b01c9b80e4cc0b25e0492b0249381648c0bcfa05d6f02eb68175ac0bace08d6502eb180f1bc078da03c6b01e3480f19c078ca03c6301e3080f17c078b603c5701e29812dbc096da05b6b035b4812d9c096ca05b6302db0812d7c0d6b604b57035a980ed3c0769c04b4d01da380ed140768603b4201d378169b8074da05a6c01d3580e9a8074d203a6801d33816998074cb9c26401d3180e988074c203a6001d2f80e96c074b403a570452b00e94c0748e03a4601d2280e8fc0d47c03a3d02cb881657c0b2b60595702ca980e53c0729c0394b01ca380e50c072840593f0249d8124dc0b2660392f01c9680e4ac072540592903c9400e49c0724c0592502c9200e48c0724203c5f01e2d80f15c078a609b5f07dad822d681f6ae08b5604da980ed3c0769c03b4b01da500ed1c0768c03b4301da101297c094b604a570252980e93c0749603a430251f8128f40947604a390251b8128d40946604a3102cb081657c0b2b60595702ca980e53c072960394701ca180e4ec072720492f0249581249c0924605d6d02e2f8171740b8b605c570462a81714c076be03b5d01dad80ed64076ae03b5501da980ed440769e03b4b01da380ed0c094be04a5d0252d812964094ae04a55025298129440949e04a4b0252381290c0747e03a3b01d198165840b29e0594b02ca381650c0727e0393e01c9d80e4dc0726603932024978124ac0924e0492302c2f8161740b0b60e85902c2b85a1540b0a60585104c2783a12c2508e0984301c1d8120ac0b03e0581b02c0b81604c0bcfa05d6f02eb68175ac0bace08d6502eb180f1bc078dc03c6d01e3600f1ac0b8d403c69cd23400f19c078cc03c6501e3200f18c0b8c403c6102e3000f17c078b608c5a01e2b80f158078a603b6f01db680edac076d203b6701db280ed8c076c203b5f01dad80ed5c076a603b4f01da700ed34094de04a6d025358129a4094ce04a6502531812984094be04a5b0252b81294c0749e03a4e0252680e8fc0747c03a3b01d1c80e8cc0746404a3102cb881657c0b2b60595702ca980e53c0729c0594d02ca600e52c072920394701ca280e50c072840594103ca000e4fc0727c0393b01c9b80e4cc072640492f0249581249c0924603842cc8200175bc0bada05d6b02eb501759c0bacc06d65036b201758c0b8de05c6b02e3381718c158be09c5b0562b82714c076de05b6b05db480ed9c0b6c605b61025a980ed3c1969603b4704da18129bc0b4d606a690253381698c0b4c203a530252781a92c0948e06a430251f80e8ec0746e0595f02cad82a5680b2b20595702cab01654c0b2a20594f02ca581651c0b2860593f02c9f00e4ec0726e0593306c990164bc092560492702c9184f1bc118da09c6b09e33823194138c603b6f01db6812dac096d203b6701db2816d8c096c203b4f06da580ed1c1368604a6f0253680e9ac074d204a670253281698c074c204a4f0352581291c0d48604a3f01d1d80e8dc0b2c60596102ca781652c0b28e0594302c9f8164f8072760393702c998364c80b25e0492b0249381648c0bcfa05d6f02eb68175ac0bace08d6502eb180f1bc078da05c6b05e3480f19c078ca05c6302e3080f17c1b8b603c5704e29812dbc096da05b6b035b4812d9c096ca05b6302db0812d7c0d6b604b57035a9812d3c0969a03b4b01da500ed1c0768c04b450353ee5c9f00b4de05a6e02d368169b00b4d605a6a0353481a9a00b4ce05a6603532e589900b4c605a6202d308169800d4be06a5b0352d01a95c114ac06a53025278129380949a03a3f01d1f00e8f40b2e20595f02cad81655c0b2a60594f02ca700e52c0728e0594306ca10164fc092760493702c998164bc0b25a0592b02c9481649c0b24a0592302c908175b40b8be05c5d02e2d81715c118aa05c5302daf80ed740b6b7a735902dab80ed540b6a605b5104da7e94d2f4668e09b4302d2f8129740b4b606a5902d2b8129540b4a605a5104d27e8492f3e48e09a43ce91fe6c8ef3046f9523302cb081653c0b2960594702ca18164fc0b27c0593b02c9b8164cd9a2640592f02c9581649c0b24603c5703dad80ed68076ae03b5601da580ed280768e03b4603da182296c114ae0da4f01d2580e91c1b4860ca3f0251e8328ec0d4720ca370251a8328cc0d4620795b02cab81653c1b29c0394b01ca381e50c0f2840593f02c9e8164bc0f2560592703c9180f5b407ace03d6501e3380f198078ca08b6b045b3836d7c076b603b5706da9822d3c0969a08b4b035a4822d1c0968a08b43035a08169f40f4d605a6702d2f836978074b603a5703d2981e9480b49e05a4d03d2581e9240b48e05a4503d2181e9040b47e07a3b02d1b81e8cc0b2fa0796b03cb501e59c112cc0795f05caf01e576fe2b80395b01cad00e55c072ac0795501caa01e54c0f2a40794f044a701e534112980794b03ca501e5240f29007947044a301e517262880794303ca101e5040f2800793f0349f01e4ec09274079370249b01e4cc0d26408d6b01e3580f1a4078c208b6b045b382ad7c156b60ab57055a980ed3c0769603b4701da181e9ac0b4ce05a5f02d2e81e96c0f4b405a570552b016954074a603a4f01d2700e92c0748e03a4301d210168fc0f47605a3703d1981e5ac0f2d407967044b301657c0b2ba0395b01cad00e55c072ac0395501caa00e54c0729e0794d01ca580e5280728e0394601ca280e50c0f27e0693e03c9d81e4dc0f266069320462f8231740f8ae07c5501dad80ed64076ae03b5301da880ed2c194be04a5d0652d81a964194ae04a550652981a9441149608a4701d1f80e8ec0746e03a3301cab80e5540f2960594701c9f80e4ec0726e0393302c9781e4ac0b24e0792301f38e459c007ade03d6e046b680f16c078b203c5101db7812db4076d603b6901db380ed94076c606b61045ad822d5c0769e03b4b01da380ed0c0b4fa03a6f01d370169b40b4d803a6b01d3480e99c074ca03a6301d3101e9840f4c007a5b02d2b80e93c0749c03a4b01d2380e90c0748405a3f03d1d8168dc0f4660597d01cb780e5b80f2db9016c01cb580e5a8072d20396801cb380e598072ca0396401cb180e5880f2c20796003cad81e5680f2ae0895601ca780e5380f29b7e14c01ca580e5280728e0394601ca280e510072860394203c9f81a4f80f2760493a03c9b8124d80f266069320462d82315c096ae04b4f035a5812d1c0d68607a5b0252d01295c094ac0ca4f05d2703292c074940ca4701d2303290c1748404a3b0251d0128dc0946c06a3303cad81655c0b29e0794b02ca381e50c0b27e0493b0249b81a4cc0b25e0592d046b582359c098da04c670263281317c0d8b604c5703629812d9c096cc04b65035af84ed780d6b603b5a035ab80ed580d6a606b5202d3e81e9ac0b4ce05a5f09d2f01e96c0b4ae07a5303d2901693c0949604a47035218168fc0b47a06a3b03d1c8168dc0b46a06a33035188165f40f2d60796a03cb38225980f2be1395e03cad80e5680f2ae0395603ca981e5480d29e0694e034a681a530092960494a024a38125180f28a04944034a181a5080d27e0693e0349e81a4f00d2760693a03c9c81e4e00d26e0693603c9ae384d00d266069320349881a4c00dad608c6b0463382b17c158b60ac5705629812dac0969e04b4b025a3812d0c0f4d605a6702d2f8169740f4b607a5a02d2b82a9580b4aa04a5302d2783e9380f49605a4703d2181e9080947e04a3b0251b8128cc0f2d60796a03cb38225980b2be0595d024ad812568092ae04956024aa812550092a60794f07ca701e52c0f28e0794303ca10124fc0f27a0493b0249d0124dc0926c049350249981b17c0d8ba07c570362a832d7c076ba0cb5b05dac832d5c076aa0cb5305da8822d2c1168e04a5b0252c81295c094a604a51025258128fc0947604a370251981255c092aa0794b02ca38164fc2727c0793b02c9b81e4cc0f2640492f0249581249c0924604e71c63380135bc09adc06d6d0263780f1b4098d604c690263380f194098c613c610462d82315c096b604b59025a8812d3c0969604b47025a18169f4094de04a6e02d368169b0094d604a6902533812994094c604a6203d3081e9800f4b605a5702d2784e9380f49605a4703d2181e9080947e04a3b0251b8128cc0b2fa0496f024b701e5b7162d80496b024b50125a4092d004967024b3012594092c804963024b101e5840f2c00795b03cad01e55c112ac0794f09ca701e52c072940794701ca301e50c0f2840493f0249f01e4f40d2780493b0249d0124dc0926c049350249a0124cc0926403c5f06e2d80f15c138a609b5f09dad822d68276ae08b5604da981ad3c0d69c03b4b01da500ed1c0768c07b43035a101297c094b604a570252980e92c0748e04a430251f80e8f40947604a3901d1b80e8d40946604a3102caf81e56c0b2ae0795302ca7836538072960394703ca181e5080927e0493d024978124ac0924e0492301eb78375ac07ace09d63026378131ac098d404c670463301318c098be06c5e0262e812dbc096d604b67025b180ed6c076b404b5901dab80ed58096a604b5101da380ed180768a05a7d02d3781e9ac0b4ce07a6302d2f836978074b603a5703d2981e9480949e04a4d0252581e9240948e05a45025218129040947e04a3b0251b8128cc0b2fa0796f03cb581e5a80f2ce0896603cb181e57c172bc0395b01cad00e55c072ac0795303ca901253c0929c0494d024a601252c092940794903ca401251c0928c07945c48a201250c0928404941024a00124fc0927c0493b0249d0124dc0926c049330249900f17c078b603c5701e29812d7c0d6b604b57035a980ed3c0768e03b4304d2f83e96c114b40fa570452b02694c0749e03a4e01d2580e9280748e03a4601d2180e9080d47e06a3e0251d8128e80946e04a360351981a8c80b2be0795b02cab81e54c0729e0394b01ca380e50c0b27e0493b0249b81a4cc0725e0392d01eb780f5ac07ace03d630263781b1ac098ce06c6301e2f80f178098ba03c5701e2a80f14c078a403b6f01db580eda8076ce08b6601db180ed5c076ac03b5501da781ad380769a05a7d02d3781e9ac0b4ce07a6301d2f80e978074b603a5701d2980e9480b49e04a4b0252381a90c0747e03a3d01d1d80e8e80f47207a3801d1b80e8d80b46a05a3401d1980e8c40b2fa0796f03cb581e5a80f2ce0896603cb180e57c072bc0395b01cad00e55c072ac0395301ca901a53c0d29c0494b024a501251c0928c06943034a100e4fc0727c0393d01c9e00e4ec072740793903c9c00e4dc0726c07935c389a00e4cc072640393101c9800f5bc07ad603d6701eb18271bc158d60ac6704e3180f16c096de04b6b025b3812d8c076be03b5e01dad80ed4c076a404b4f02d3781e9ac0b4ce07a6301d2f80e978074b603a5701d2980e9480b49e05a4d03d2581e9280b48e0aa4602d2280e90c0947e04a3b0251b8128cc0f2de0796b03cb381e58c072be0395b01cad00e55c072ac0395302ca7816534072960394a01ca380e5180728a0394401ca18124fc092760493a0249b8124d80926609c5f07e2d8231681f8ae08c5604e2980ed7c076b603b5701da980ed3c0769a03b4b01da480ed1c0768a03b4301da081297c094b604a570252981293c0949a04a4b0252481291c0948a04a430252080e8fc0747603a3302caf81e56c0b2ae0795301ca380e5140727e0393b01c9b80e4cc0925e0492b0249381248c078be03c5b01e2b80f14c096be04b5b025ab812d4c0769e03b4b01da18169b40b4be07a5b02d2b81e94c0749e03a4e01d2580e91c0748603a420251f8128ec0946e04a3302cb681e57c0f2b60795a03cab8225580f2a60394f01ca700e52c072940394701ca300e50c072840493f0249f0124ec09274049370249b0124cc092640985f0742d84a15c130a60384b0241d81e0bc0b0560582703c1181e07c0f03a0781b0740c81e05c2d02a0781303c0880f5c70aae003d6f01eb58235a807ace03d6601eb180f1bc078d603c6701e3180f17c078bc03c5d025b7812dac096ce04b6301daf80ed78096ba03b4f01da700ed2c0769203b4301da1012d040b4fa05a6f03d3581699c0f4c603a5f01d2f0169740b4b803a5b01d2c80e95c074aa03a5301d2901e9440f4a003a4f01d2700e92c0748e03a4301d210128fc0947604a37025198165f40f2de0796b03cb501e59c112cc0796301caf80e5780f2bb8415c01cad80e568072b20395801cab80e558072aa0395401ca980e5480f2a20795001ca780e538072960394a01ca380e51807286039420249f8124f8092760493a0249b8124d8092660493201c2960c140078be0dc5b01e2b82714c096be06b5b025ab81ad4c0969e03b4b01da382697c274b608a5a09d2b822958134a604a4f0252700e92c0749403a4701d2301e90c0948403a3f01d1f0128ec0947404a370251b01a8cc074640596d02caf81e56c0b2ae0795302ca7836538072960394703ca181e5080b27e0493b0249b81a4cc0b25e0592d01eb78375ac07ace09d630263781b1ac098ce06c630262f813174078b603c5a01e2b80f158098aa06b6f035b581ada80d6ce08b66035b1812d7c096bc04b5d01da780ed380769a05a7d02d3781e9ac0b4ce07a6302d2f836978074b603a5703d2981e9480b49e04a4b0252381a90c0b47e05a3d0351d81e8e40b46e05a350351981a8c40b2fa0796f03cb581e5a80f2ce0896603cb181e57c172bc0395b01cad00e55c072ac0795303ca901a53c0d29c0494b024a501251c0928c06943034a101a4fc0d27c0693d0349e01a4ec0d2740793903c9c01a4dc0d26c07935c089a01a4cc0d26406931034980271740f8b608c570462a80ed5c076ac03b5503da581ed280f68e07b4603da182296c114ae0ba4f05d2582e91c1748608a3f0451d8228dc114660795b02cab80e51c0b27e0793b03c9c8164dc0f2660793102c9781e4ac0b24e07923 18 262143 7 127 11 2047 21 2097151
def cc_65_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf6bb203bbd55ae899b6a72c035a9ace999aa06c2729e974ae3ebd85946081c7bec5db296c74d825f58cf94f284d8c91fad404f4eb2c36098b14e27a9475d218e903cce0a49c0052 0x3d6d0562f823174138b60cc570462a82714c076da03b5f01dae80ed3c0769603b4701da181a9840d4a606a510252781a92c0948e06a4301d1f80e8f80746e03a3301d1902a57c0b2ba1095b03cac84255c0b2aa0a95303ca882653c192960c94704ca180e4fc072760393701c9981a4bc092560492703491f095bf7eac603c6f01e3180f17c078b603c5701e29812dbc0d6c604b5f035ad812d5c0d6a603b4f01da7012d340768e03b4501da180ed08074dfbe26e01d3180e988074be03a5b01d2d00e95c114ac03a5301d2380e9180748a03a3f0351f00e8f7362df86163bb8afd9456e842af3715301ca780e52c0728e039430349f8124ec0926e0693301c9780e4b4072560792901c93816494072460392101e3780f1b8078da03c6c01e358231a8078d209c6801e3380f198078ca03c6401e31823188078c208c6001e2d823168078b208c5801e2b80f158078a203b6f01db680edac076d203b6701db280ed8c076c203b5b01dac80ed5c076a203b4f01da700ed34094de04a6d025358129a4094ce04a6502531812984094b604a5701d2780e9380949a03a3f01d1f00e8ec0747203a3301d190128c4112de0596d044b581e5a4112ce05965044b181e584112b60895701ca7816534072960394901ca380e514072860794101c9f80e4ec0726e03933024978124ac0924e0492301c2104a1000769603b4a01d2780e92c0748604a3f0251e80e53c072960394701ca183e4fc0b27a0f93b03c9c83e4dc0b26a0f93303c988124bc09256049270249183e0c81d06003b4f01da703ed340749e03a4e025268128fc0947c04a3b0251c8128cc1746404a3101ca7816534072960394701ca280e50c1727e0f93b07c9b82e4cc0925e0492b0249381248c0708403b4f01da700ed340749e03a4e0252680e8fc0747c03a3b01d1c80e8cc0746404a3101ca7816534072960394901ca380e514072860794101c9f80e4ec0726e03933024978124ac0924e0492301c2780e1382309a1184c01c2580e1240708e0384501c2180e1081d0820e84001c1f80e0ec0706e03833024178120ac0904e0482308c0f83a06c2302e0e81301e38edd1c0078d208c6801e2ceed160078aa03c5401db480ed67746b003b5501daa00ed3c0769c03b4d0252c81a960094aa04a5401d2780e9380949a03a3f01d1f00e8ec0747203a3301d190128c40f2b20595501ca7816534072960394901ca380e514072860794101c9f80e4ec0726e03933024978124ac0924e04923dc82c00e10b6a08003c6901e2a82ad94076aa03b5401da58129540749e03a4e01d2580e90c0748404a3f03cac80e53c072960394701ca182a4fc152760a937054998124bc092560492702491edd584078da03c5f01e2d80f15c078a603b6d04daf82ad6c116b40cb57045ab026d4c0769603b4a0253681297c094b604a570252980e93c0749c03a4b01d2180e9080947e04a3dc28b082657c192b60c95704ca980e53c072960394701ca182a4fc0b27a1093b03c9c8424dc0b26a0a93303c988124bc09256049270249180ed640769203b45025248129140747e03a3b01d1981e5240b28a0393f01c9d80e4dc072660492f0249581249c092460e8610742c83a1241d090128450b42200e0ec090561281f0740d84a05c1d02612c5fdaa2980ed7c076a603b4f01da580ed1c0768604a5f0252981293c0949604a470252180e8fc0747603a33cc8afe0c54eea29e1294b094a3cd450c0727e0393b01c9b80e4cc0925e0492b0249381248c2d0be0e8530942783a12c2508e0e84301c1d8120ac2d03e0e81b0b40b83a04f78adfb856301e3780f1b8078c7b646201e2f80f16c118b403c5701e2b00f14c076de03b6301daf80ed6c076ae03b5301da780ed380769a04a6f0253181297c094b604a570252980e93c0749c04a4d01d1f80e8f80747603a3901d1980e8c8094639816fc10b1dd057ec62b7401579a0a980e53c0b29a0394b01ca480e51c0728a0394303ca080e4fc072760393701c998124bc09256049270249180e10b6808003c6f01e368231ac138d203c6701e3282318c118c208c5b0462c80f15c138a204b6f025b681adac0d6d204b67025b281ad8c0d6c206b5b025ab812d3c0969a03b4b01da500ed1c0768c04b45035378229b80d4da08a6c0353581a9a80d4d206a68035338229980d4ca09a640353181a9880d4c206a600352d81a9680d4ae08a56025278129380949a03a3f01d1f00e8f4112de0596d044b581e5a4112ce05965044b181e584112b60895706ca780e52c0728e0d9430349f8124ec0926e06933034978164b40d25607929034938164940d2460692106dac812d2c0969203a4b01d248128fc0947a03a3b01d1d00e8dc0746c04a350aca78165342b296079490aca38165142b2860794106c9f80e4ec0726e0d933034978124ac0924e06923025a7812d340769603b4a01da380ed180968a04a4f025270129340747e03a3e01d1e83653c072960394706ca181a4fc09276049370349981a4bc0b25a0692b03c9481a49c0b24a069230349083613c070960384706c2181a0fc09076048370341981a0bc0d05a0682b0741481a09c2304a068230341084607c1d03611817074098371a4178b203c55035ac812d540969e04b4d01da580ed280768e03b46025a281a9640d4b006a55d892a01293c0949c04a4d01d1f80e8f80747a0795902caa83653c072960394706ca181a4fc09276049370349981a4bc0b25a0692b03c9481a49c0b24a0692303490ec016007afa03d6f01eb700f5ac07ace03d6304eb100f1f4138de0bc6b0463502f19c118cc09c63025b781adac096ce06b6301daf812d74076b603b5a01dab80ed58076aa04b4f025a681ad2c0d69406b49035a4012d1c1768c04b45025a201a9f7544f806a6f0353581a9a80d4ce08a660353180e97c074bc04a5d025278129380949a04a4c01d1f80e8f80747a0996f09cb584e59c132c60395f01cad80e564072ae0395305ca882e53c0b29a0b94b03ca482e51c0b28a0b94303ca081a4fc09276049370349981a4bc0b25a0692b03c9481a49c0b24a06923034908239fc11cfc0de7201ebf80f5cc07ada03d6701eb28231fc1b8fc08c730463900f19c078cc03c65025bf836df80d6e606b72035b5812d9c076be04b5d01dad80ed68076ae03b5601daa812d3c0969a06b4b035a501ad240d69004b47045a3012d140968806b43035a081a9fc194fc06a730353901a9b40d4d606a6a035338229980d4ca08a6401d2f80e978094ba04a4f025270129340949806a470252281a90c0d48406a410352000e8fc0747c03a3d06cbf8365cc112d60896701caf80e56c072ae03953044a78165341129607949044a381651411286079410349f8124ec0926e06933034978164b40d25607929034938164940d2460692104f3f00f5fc07afc03d7304eb900f594138fc03c5e025bf826df80d6e606b7201daf812d74076b603b5a01dab80ed58076aa03b54035a481ad200968a04b440353f8269f80d4e606a7203532822990074be03a5e0252e81a9240d49004a450252200e8fc0747c03a3d04cbf8265cc072be0395b01cac80e55c072a60b95103ca48165140d27e0493b0249b81a4cc0d25e0592d0349581e4a40d24e059250349181a48409ada04c5f0262d81315c098a603b5f01dae80ed5c076aa04b5301da7836d2c0768e09b430252b8129580d4aa06a4f0352581a91c0d48604a3f0251f0128f4092be0495b024ab81254c1329e1394b09ca382650c1b27e0393b01c9b8364cc0d25e0692b0349381a48c15ade09d6b056b382758c078c603c5f01e2d80f15c078a603b6304daf82ad6c156ae09b5301d3181297c0d4b604a570352980e93c0749603a4701d1f81a8ec0d47406a390251b82a8d8152de0a96b054b382a58c132be0c95b064ab82654c0729e0394b01ca380e50c1527e0593d0549d82a4dc0b26a0a933034978124ac0924e06923036b682b17c118ba09c5b0662b823154138a7aa361025a9812d440769e0cb4b01da3826d0c0d4c203a5301d2881293c0d49604a47035218128fc0747603a37cb8b682a57c0b2ba0d95b03cac83655c0b2aa0a95303ca882653c192960c94704ca18364fc072760393706c9981a4bc092560492703491ec95bf5eac603c6fd723180f17f5a8b603c57d6229812dbf566dc06b63035b1012d7c0d6b604b57035a9812d3c0969a03b4b01da500ed1c0768c04b4503537ea49b80d4c606a620352f81a96c0d4b406a570452b01a94c0949e04a4e0252680e8fc0747c03a3dca8b7e0058ee42bf6115b9e0abcc854e2c29e0394b01ca3b3850c0d27e0493b0249b81a4cc0d25e0592d0349581e4a40d24e059250349181a484078be0bc5b01e2b82714c136be0bb5b045ad03ed5c116ac09b5302da7816d380b69a09a5f09d2d84e95c134a60ba4f01d2580e91c174860ba3f0251e83e8ec0d4720fa370251a82e8cc0d4620595f02cad81655c0b2a60594f02ca680e52c0728e0594501c9d80e4e40b25e0592b02c9381648c0b8de03c6d01e3380f194076de03b6d01db380ed940b6c603b47065378129b4194d606a6906533812994194c606a610452582291c1b47e03a3b01d1b8368cc0b2c60596102ca581651c0b27e0593e01c9d80e4dc0b2660d93202c978164ac0b24e0592302f3e8175bc0bada05d67046b280f1bc078da05c6b05e3480f19c078ca05c6302e3080f174078ae03c5502db7816db80b6da05b6c02db5816da8116d208b6802db3816d98116cba636402db1816d880b6c205b6001dab80ed58076aa05a6f025368169ac0d4d205a670253281698c0b4c208a5b0452b83693c0749603a4706d218228fc0947a08a3b0351c8228dc0946a08a33035188165c40b2b60595702ca7816538072960394702ca18365080b27e0593d02c9d8164e40b26e0593502c998164c40b25e0592b02c9381648c118b608c5a02e2b817158076b603b4b01da480ed1c0768603b410452d82295c1949e04a4d0652581a9241948e04a450652181a9040747e03a3b01d1b80e8cc0b2c20595b02cab80e52c072920393f01c9d80e4dc072660592f02c9581649c0b24605e7d01eb780f5b807ada03d6c01eb58175a807ad3a456801eb380f59807aca03d6401eb181758807ac205d6002e378171b40b8ce08c6501e2f80f178118ba03b6f01db680edac076d203b6701db280ed8c076c203b4b01da480ed040b4de04a6d02d3581a9a40b4ce04a6502d31816984074be04a5d01d2d80e964074ae03a5501d2981a9441149608a4701d1f80e8ec0746e03a3302cb880e57c072bc0595d02cae00e56c072b20395701caa80e54c072a40595103ca801652c0b28e0393f01c9f00e4ec0726e0393301c990164bc0b2560592702c918171bc098da04c6702632832dbc076da0cb6b05db4832d9c076ca0cb6305db0822d2c1168e04a6f0253681299c094ca05a63025238128fc0d47604a370351981658c0b2c20594b02ca38164fc0b2760593702c998164bc092560492702c918179f40bade05d6d02eb38235940b8de03c6d02e3584f1a40b8ce03c6502e31817184118b608c57025b7812db40b6d606b69025b3812d940b6c605b61025ae812d5c096aa04b4f035a5812d1c0d68605a6f02d370169b40b4d805a6b02d3501a9a40d4d005a6702d3301a997444c805a6302d310169840b4c004a570252b0129540d49e13a4e0352580e9280d48e03a460352181a9080b2e20595b02cab81653c0b29c0594b02ca381650c272840593f0249d8124dc0b2660592f02c968164ac0b2520592702c9281648c0b24206c5b0362d01715c0b8ac08b5b045ab832d3c0769a0cb4b05da4832d1c0768a0cb4305da081296c0949604a490252381290c0948204a3f0251d8128dc094660596102cad81655c092960494902c9f8164f80b2760593702c9984e4c80925e0492b0249381248c0bcfa04d6f026b70135b409ad804d6b02eb50135a740ad004d67026b301359409ac804d6302eb10135840bac005c6f02e3681719c118ca04c5f0262f01b1740b6de03b6d02db584eda40b6ce03b6502db1816d84096be03b5d025ad812d64096ae03b55025a984ed441169608b47025378129b4094d604a6902533812994094c604a61025258129240948204a3f0251d8128dc0946605971024af8125780b2ba0595c024ad812564092ae04955024a98125480b2a20795002ca581651c0b27e0593e02c9d8164dc0b26613932024978124ac0924e04923 18 262143 7 127 11 2047 21 2097151
def cc_65_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc14c6f520b84a2cea5a9b428a399e0924d568ec9227a784ca5ff2878ce1cab16daa1aa1960745749a59e694f314e6ad124f38b7cc6392b8c0982c210a065bd0ef502f1905ac4002d 0x235bfcc8dfe44630462d82315c096de06b63025ae812d5c096aa04b4f035a5812d1c0d68606a6ff113701a98c0d4c404a570252b0129540d49fdf24e0352580e9280d48e03a460352181a90b422df8d163044ad82255e3a29f0814b788a3b5850c0d27e0493b0249b81a4cc0d25e0592d0349581e4a40d24e059250349181a484118b603c57045ab822d581569e0ab4e055a681296c0949e03a4b01d2381290c0946e04a35044ad82255c1729e0394b01ca382e50c1727e0593d05c9d81e4e41726e0593505c9981e4c40925e0492b0249381248c11ada04c6d0362d81b16bb26c208b5b045ab82ad3c0769a0fb4bee9a483ed1c0768a0ab43e99a08129b4094b604a3f0251d8128dc094678c161044ad82255c1529e0594d0eca581e5243b28e05945054a181e5063827e0f93b07c9bb544cc0925e0492b0249381248c0d8b606c5a01e2b80f158076c203b5b01dab80ed2c0769204a5b01d2580e9240748e03a4301d2080e8fc0747603a3701d1982256c112ae0c94f02ca683252c0f2920c94702ca283250c0f2820393f01c9d80e4dc072660492f0249581249c0924603e7d01eb780f5b807ada03d6c01eb580f5a809ad3db56801eb380f59809aca04d6401eb180f58807ac203d6001e3780f1b4078ce08c650262f8131780d8ba03b7101daf80ed78076ba03b5c01dad80ed64076ae03b5501da9812d48076a3d635001da580ed1c074de03a6d01d358129a4074ce04a6501d3180e9840949604a490252080e8fc0747603a3701d1980e5bc072da0396b03cb480e59c0b2ca0396301cb081257c0b2ba0495b024ac81255c092aa0495303ca882252c1128e0393f01c9d80e4dc072660492f0249581249c0924606d6b0463580f19c078be03c5d0562d82b168078ae0ac5601e2a81314c116d608b6a045b3822d98076be03b5d025ad812d68096ae04b5601daa80ed50096a604a6b0252780e92c0748e04a430251f8128f4094760aa3a0251b8128d80946a04a33044b582259c152be0a95b054ab82a54c1f29e0394b01ca383e50c1527e0a93b03c9c82a4dc1526607931024978124ac0924e049230362d81b168118ae06c56045ad80ed5c0768e03b450252d81292c0949204a47025218129040947e03a3b01d1b8128cc112b608957064a78165341929607949064a381651419286079410849f80e4ec0726e10933024978124ac0924e0492302738f659c009ade04d6e036b680f1f4078de04c6e01e3680f1b0098d604c6901e3380f194098c604c6205e30f55180118b603c5701dbe812dbc096dc0cb6dec1b6012dac096d404b69025b4012d9c096cc04b65025b2012d8c096c40ab61e99b0022d6c116b408b57045ab01296c094b204a510252780e92c0748e04a430251f8128f4094760ca3a0251c81a8e00946e04a360251a8128d00946604a31024b78165b4092d604969024b3812594092c607961044ad82255c2729e0394b01ca384e50c1927e0593d0649d81e4e41926e059350649981e4c40925e0492b0249381248c07ada03c5f01e2e80f15c118aa03b5701dab036d540d69603b4701d2f80e974074b603a570252a80e94c0949603a3b01d1b80e8cc072be0395b03cac80e55c072a603951044a582251c1727e0d93b06c9b82e4cc0925e0492b0249381248c078da08c5b0462d02315c118ac0bb6d035ad822d5c0969e04b4d0252d81293c0949a04a4b05d2501291c0948c04a450252201290c0747604a370251982256c112ae0b94f05ca581e5241728e0b94303ca082e4fc172760b93705c998124bc09256049270249182b5b4118be08c5d0462b823154156c204b53025a8822d2c0768e04a5f0252e81296c074b204a570252a80e94c074a204a4b0251f80e8ec0746e04a33054af816574152b607959054ab816554152a607951044a582251c1727e0393b01c9b82e4cc0925e0492b0249381248c118b603c57055b681ad6c0d6b408b57035ab02ad3c1769c0ab4d0252d81293c0749603a47025218128ec1547404a390251b8128d80946604a31044ad82255c1729e0394b01ca382e50c1527e0593d0549d81e4e41526e059350549981e4c40925e0492b0249381248c11ade03c6feb23702f18faa8c408c5b0462d00f15c118ac0db6fea1b702ed8fa66c406b5b035ad022d5c0d6ac04b4f025a7012d34094de04a630252d81293c0949a03a4b01d238129140948603a3b01d1c8128dc0946603a3109cb784e58c112b60895705ca780e52e0e2920394705ca1b505041727e0593d09c9d81e4e42726e0593505c9981e4c40925e0492b0249381248c09ade04d6e026b1f71588118de04c5f0262f01b177b46dfd7363025af80ed74096b604b59025ab80ed54096a7d2351045a5822d1c094de04a63025258129240948204a3f0251d8128dc094679f16fc50b181257c0b2ba0495b024ac81255c092aa0495303ca882252c1128f1a13f8289dbbc4dda42660492f0249581249c0924603c6f04e31826dbc136dc09b6304db10129bc0d4c604a4f01d2581a9240748e06a43035208128fc0747a06a3b0351c80e8dc0746a06a33035188265bc132c60b94f01ca580e51c172860b93f02c9e85e4ec0f2721793702c9a82e4cc0f2620692f0249581249c0d24609c6f04e31812dbc0d6c604b55025a781ad2c0968e06b4304d377409380748c06a3e04cb782658e3029f0314b768a3b4050c0d27e0493b0249b81a4cc0f2520592501e3780f1b4118d609c6901e3380f194118c608c610462d823164078ae09c51025b7822db8096da08b6c025b5812da8096d204b68025b3822d98096ca09b64025b1812d88096c204b60025ad812d68096ae08b56025a781ad380969a04a6f025368129ac094d204a670253281298c094c204a5b0252b80e92c0749404a4901d2380e9180948604a4101d1b80e8d80746a0896f02cb68225ac0f2d20896702cb282258c0f2c20895b044ab83653c072960394706ca18124fc0927a0493b03c9c8124dc0b26a04933024988124bc092560492702491812d2c0969403a4701d2300e914094760ba3a0251c8128dc0946c04a330251881253c0929a0494b024a3816514092860b93f05c9d82e4dc172660492f0249581249c092460db59035a581ad240748e03a4501d1d80e8e80746e03a360251986a53c0b29a1a94b03ca486a51c0b28a1a94303ca08364fc072760393706c998124bc092560492702491812d3c0d69c04b4d01d2580e9280949203a4701d2301290c0948203a3701d1b00e8d41b29e0394b01ca383650c0927e0493d0249d81e4e40926e05935024998124c40925e0492b0249381248c1b09e0384b01c2383610c0907e0483d0241d83a0e40906e11835024198120c40905e0482b0241381208c2303e0e81b08c0b83a04c1b8d20bc59e6a2c00f154078a804b59025ac012d57986a804b4f035a7012d34094b204a5501d2580e9280949203a4701d2301290c0948203a3701d1b00e8d40f2b20595506ca780e52c0728e0d9430249f8124f409276079390249b8164d40926604931024978124ac0924e04923e582c00f5f407ade03d6b01eb380f58c098fbc647c026378131ac098d404c670463301318c078be03c5e0262e80edf4136de0bb6b045b502ed9c116cc09b63025a5812d280d69206b48025378129ac094ce04a6301d2d80e968074b203a5701d2b00e94c094a203a4701d2300e914094760ba3a0251c81a8e00946e04a360251a8128d00946604a3104cb784e5ac272ce0996301caf80e56c072ae03953024a78125340929607949024a3816514092860494105c9f8164f4172760793905c9b8164d41726607931024978124ac0924e049230473f8239f81bce403d7f01eb980f5b407ace03d650263f8331f8098e604c72026368131ac098d404c6704633013194118c803c5f01e2f013174116fe0db7e045b9822dc8076ce03b6601db2812d2c0969406b49035a4012d1c0968c04b43025a1012d040968004a7f0253f0129cc1b4e404a6b0253380e96c074b403a5901d2b80e958074a604a5101d2380e9180748a04a3f0251e8128ec1147404a390351c0128dc0946c04a350251a0128cc094620d97f06cb98225ac112ce0395f01cad80e55c072a60494f024a681252c0f2920494702ca281250c092820893f02c9e8224ec0f2720893702c9a8224cc0f2620492f0249581249c0924609e7e01ebf80f5cc07aca04c7f04e3f0131cc098e404c650463200f17c078bc04c5d04dbf00ed780969c04b4c025a301ad10094fe04a7e025398269c8074b603a5a01d2c80e95c074ac03a530252880e91c0748c03a450251c81a8e00946a04a3404cbf8265cc072be0395b01cab80e54c0929e0494d024a581e5240928e05945024a18125040f27205935024978124ac0924e04923056b78275ac15ace09d6301e3180f17c078b603c5701e2980ed8c136be0ab5b055ab826d4c074de04a5f0252d81295c094a603a4b01d2380e90c094760aa3a0251b8128d80946a03a33054b782a5ac152ce0a96304caf83256c192ae0995301ca780e52c0728e039430549f82a4ec1526e0a933024978124ac0924e04923026b682b17c118ba09c5b0662b823154138a7c6361035a981ad440769e0cb4b01da3826d0c094da03a5f01d2e81293c0949604a470252180e8ec0746e04a33054af8165741b2b60795906cab816554152a60795104ca783252c1928e0994306c9f80e4ec0726e0d933024978124ac0924e0492301e2f83716c078ae09c53025af812d6c096ae04b53025a781ad380969a04a6d0352f81a96c0d4ae06a5301d2580e9280748e03a46035218128dc0946c06a3504caf84e56c272ae0995306ca780e52c0728e0d9430249f8124ec0926e049330349781a4ac0d24e06923e72b7f2958c078dfc946301e2ff2116c078afc7453025b7f14db8096c604b62025af812d6c096b404b57045ab012d4c0969e06b4e025a68129bc094dc04a63e213101297c094b604a570252980e92c0749404a4901d2380e9180948604a4101d1b80e8d80746b9d16fc40b1de457ece2b7451579c8a9c5c53c0729603947678a18124fc0927a0493b03c9c8124dc0b26a04933024988124bc09256049270249180f1bc078da03c6b01e3480f19c078ca03c6301e3080f16c078b203c5701e28812dbc096da06b6b035b4812d9c096ca06b63035b081ad6c096ae03b4f01da7012d340768e03b4501da180ed08074de08a6e01d368229b0074d603a6a01d3480e9a0074ce08a6601d32826990074c603a6201d3080e980074ba03a5b01d2d00e95c114ac03a550452a00e91c0748c03a4501d1f81a8f80747a0896f02cb68225ac0f2d20896702cb282258c0f2c20895b044ab80e53c072960394701ca181a4fc09276049370349980e4bc0725a0392b03c9480e49c0b24a0392301c9080ed1c0768a06a4b0352480e8fc0947a03a3701d1a80e8cc1f29e0594d07ca581e5241f28e0594507ca181e5040727e0393b01c9b80e4cc0d25e0492b0249381a48c0769e03b4e025a680ed1c0768a03b4301da100e91c0748c03a4501d1f81a8f80747a0394f01ca580e51c072860693f0249d8124dc0d2660392f01c9680e4ac0f2520392702c9280e48c072420384f01c2580e11c070860683f0241d8120dc0d0660382f01c1680e0ac1d0520382708c1280e08c070421181f0740d84605c1d02603c6901e2c80f1540d6b206b58025aa812d500769e03b4e025a680ed1c0768a03b4301da100e994114c803a5901d2c00e957824a803a4701d2300e9140747e06a3e01d1e81e5640b2aa0394f01ca580e51c072860693f0249d8124dc0d2660392f01c9680e4ac0f2520392702c9280e48c07243c0058 18 262143 7 127 11 2047 21 2097151
def cc_65_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb89edb26b06ceacaaa50c6871a9c4b25e268dd3a24a57ef49e2b273e99a6d2620f576245296138a34a47d122e3e4c8e52836264c6a4283308ea419b4055a210a982e29068a00034 0x3d6f00f15c09b5d022d5c08b56022d5408b5402a9bc0aa6b02a99c0aa6302296c08a5700e93c03a4b00e91c03a4302a8fc0aa3b02a8dc0aa3302a5bc0a96b02a59c0a96302256c0895700e53c0394b00e51c0394302a4fc0a93b02a4dc0a9332e04bc9612b1c849c331230235b408c6d00f17c03c5d7f8d8403b4702a97c04a5d03696c06a5903695c04a5502a94c06a5102292c08a470368fc03a3b00e8dc0da3302a57c0595d03656c0795903655c0595502a54c0795102252c089470364fc0393b00e4dc0d9332dc4bc9512b1c449c321230235bc08d6e80158803c6f7fd18c03c5d00f15c03c55022dbdfd36e022d8c08b6200ed5c03b5600ed55f626f7c498c08a5b02295dc824f00e92c03a476b490c08a3f0128f408a3b01a8e408a370128d408a3301a8c5a516f64858c0895b02255d2914f00e52c0394738050c0893f0164f40893b01e4e4089370164d40893301e4c4b512f24c4ac6f1270c048c08d6d00f1b408c5b02316803b6d00ed6c03b5900ed45f026102296c08a5702a93c04a4d04292c06a4904291c04a4502a90c06a4100e8fc03a3b00e8dc03a336445840895b02255c0a94f0165341094b01e524109470165140a94301e5040393f00e4ec0393700e4ccb412f2484ac6e1270bc48c03d6f00f5b803d637ed58808c6f00f17c03c5e02317403b6f00ed8c03b4b00ed2403b417d09bdee26300e97c04a5d00e96c03a5900e95c03a5500e94c06a5102292c08a4700e8fc03a3b00e8dc03a3368c5bd8f16300e57c0595d00e56c0395900e55c0395500e54c0795102252c0894700e4fc0393b00e4dc039332c84bc9012b1b049c2d1230275b803c6f02718c03c55026db808b4e0269bc09a6371c93c03a4b00e91dac24301a8e404a350265bc099634a053c0394b00e51cdf14301e4e4059352c04bc8e12b1a849c2b12300f17c0bc5b00f15c09c53026d7c0bb5b022d680fb57022d5809b53012d3c04b4e012d3404a5f01296c04a5701294c04a4f01293403a4b00e91c04a4500e8ec03a3902657c1395b04e55c0995302e53c0394b00e51c0b94302e4fc0593d03e4ec0793903e4dc0593502e4cc079310124bc0492b01249c049230131bc03c6d00f19c03c6500edbc03b6d00ed9c03b65012d8c03b4701298c04a6101292c04a470128fc04a3e00e8ec03a370128cc0da320325bc0596d0325ac0796903259c0596503258c0796102252c089470364fc0393b00e4dc0d9330124bc0492b01249c049230139f404d6f0135b404d6702359403c6f00f1b404c6b02f1a403c6700f19404c6301318403c5d00f15c03c55012dbc04b6e012db404b6c012dac04b6a022da408b68012d9c04b66022d95f7364012d8c04b62012d8404b6000ed5c03b5600ed5404a7101296c04a5701293c04a4e00e92c03a4701290c0da420128fc04a3d0128ec04a390128dc04a350128cc04a310125bc0496d0125ac0796901259c0596501258c0496102256c0895703653c0394b00e51c0d9430224fc0593d0224ec079390224dc059350224cc079310124bc0492b01249c0492302316c08c5a01315c04c5600ed6c03b4b00ed2403b4700ed0c03b4101298404a5b01295c03a4b00e92403a3f00e8ec03a3700e8cc0895b02255c0c94f0165340c94b01e5240c9470165140c94301e5040393f00e4ec0393700e4cc0492f0124ac0492701248c04e7d00f5bc03d6e00f5b403d6c00f5ac04d6a00f5a5f556800f59c03d6600f59403d6400f58c04d6200f58404d600131bc04c6d01319c08c6500f17c03c5e02317403b6f00edb403b6b00eda403b6700ed9403b6300ed8403b4b00ed2403b410129c403a5f00e97804a5d01297003a5b00e96403a5700e95403a5300e94804a5101a94004a4b01291c03a3f00e8f803a3b00e8dc03a3300e8c80496f0125b40496b01e5a404967016594049630125840395f0165740395b00e5640395700e5540395301e5440894b02251c0393f00e4ec0393700e4cc0492f0124ac0492701248c04d6d01317c04c5d01316c04c5702315404c53012d7c03b5d012d6df8359012d5c03b55012d4c04b51026d3df634b7d0d1c09b4301298404a4f01292c04a4701290c04a3f0128f804a3b0128dc04a336ac8c80495f0125740495b01e56404957016554049530125440994f5ac52d4b14702650d2413f4384ecf81373744cc0492f0124ac0492701248c03c5701ad6c03b5a00ed5c03b5600ed2c03b4a00ed1c03b4601ad0c06a5b01295c04a4f03693803a4b00e91c06a4301a90804a3f0128f40895b02255c0d94f00e52c0394703650c0c93f0164f40c93b01e4e40c9370164d40c93301e4c40692f0124ac0492701a48c03d6d00f59c03d6500f19c03c6600f19404b7d01adac04b67012d7c0db5e00ed6c03b5701ad4c06b52012d3c04b4d01ad2c06b49012d1c04b4501ad0c06b410129f406a6b01a9a806a6702299806a5f02e97806a5d7b497003a5b00e96803a5700e95806a5500e95006a5301a94806a4f02293806a4d02293006a4b01a92806a4901a92006a4702291806a457c891006a4301a90806a4101a9000896b02259c0d95f00e56c0395703654c0894f0165340894b01e524089470165140894301e5040693f0124ec0493701a4cc0692f0164b40692b01e4a4069270164940692301a48408d6b00f1ac03c6900f18406b6b012d9c04b5f012d7406b5b01ad6804b5702ad5804b5500ed4c03b4f00ed3803b4b00ed1c03b4300ed0806a6b01a9a806a6702299804a5f01297403a5b00e96803a5700e95803a5500e95003a5300e93c06a4d00e92c03a4a00e91c03a4600e91403a430225ac0896702a57c0a95b02a55c0a95300e53c0394b00e51c0394301a4fc0493b0124dc0693301a4bc0692b01e4a40692701a48c0692102317c08c5d01b15c06c5500ed6c03b5900ed5c03b5300ed4403b4b00e95c03a5501a92c04a4700e8fc03a3b00e8dc03a3303257c0595d03256c0795903255c0595503254c0795102252c0894700e4fc0393b00e4dc0393301a4bc0492b01249c0692300f9c5f067000f5bc03d6e0235b403c5b00f16403c51012df403b6f00edb804b6d012db003b6b00eda403b6700ed9403b6300ed8806b6101ad8006b5b012d5c03b4f00ed3803b4b00ed1c03b4300ed0804a7d00e9bc03a6e01a9b5ef26c00e9ac03a6a00e9a403a6800e99c03a6600e99403a6400e98c03a6201a98406a6001a96c06a5a01a95c08a5600e93c03a4e01a935ec24c00e92c03a4a00e91c03a4600e91403a4400e90c03a4200e5bc0596d00e5ac0396900e59c0396500e58c0796102256c0895700e53c0394b00e51c0394301a4fc0493b0124dc0693301a4bc0592d01a4ac0792901a49c0592501a48c0692102717406c5b02315c08c5500ed5c03b5600ed5406b4b01ad2806b4701ad1806b4301a96c04a5700e91c04a3f01a8ec06a390128dc06a3301a8c40895b02255c0b94f02e52c0b94702e50c0893f0224ec089370224cc0692f0124ac0492701a48c03c5f00f17808c5d00ed7c03b5e03ed7408b4b01ad1c03a5f00e96c03a5900e95c03a5301a94406a4b01291c03a3700e57c0395b00e55c0395302252c0894702e4fc0f93b03e4dc0b93301a4bc0492b01249c0692300f17c0bc5b7b516803c577b115809c53026d7c0bb5b022d680fb57022d5809b5301ad3c06b4e01ad3404a5f01a96c04a5701a94c03a4b01a92403a4701a90c06a4100e8dc03a3502657c1395b04e55c0995302e53c0394b00e51c0b94302e4fc0593d03e4ec0793903e4dc0593502e4cc0793101a4bc0492b01249c0692302717df145b7b915c09c53012db404b5f01ad6c04b5701ad4c04b4f710d3806b4b012d1c06b4301ad0804a6d01a97c06a5b01a96806a5702295806a5301a93deb24e01a92c03a4a01a91c03a4601a90c06a4202657d6915b52055c0995348853d0c14b3d451cdb14301a4fc0493b0124dc0693301a4bc0592d01a4ac0792901a49c0592501a48c0692100f1bc09c63026dbc09b6e026d8c09b620129bc04a6301293c04a4d00e92c03a4701291404a430128fc04a3d00e8ec03a390128dc04a350128cc03a310265bc0996302e53c0394b00e51c0b94302e4fc0593d0564ec079390564dc0593502e4cc079310124bc0492b01249c049230271b809b6f026d8de934900ed1404a6f01298c04a5901291404a3f0128ec04a370128cc0996f02658c079490165152013f4284ecf31373644cc0492f0124ac0492701248c03c5f00f17404c5701315403b5300ed4403b4b00ed1c03a5f00e97403a5700e95403a5301291c03a3f00e8ec03a3700e8cc0c95f0165740c95b01e5640c9570165540c95301e5440894b02251c0393f00e4ec0393700e4cc0692f0124ac0492701a48c03e7d00f5bc03d6d00f59c08d6500f1c403c5b00f15c03b6f00edb403b6b01ada403b67012d9403b6300ed8404b5d012d5c04b5500ed3c03b4b00ed1c03b4300e9bc03a6e00e9b403a6c00e9ac03a6a01a9a406a6800e99c03a6601a995e726400e98c03a6200e98403a6001295c04a5601295403a4f00e93803a4b00e92803a4700e91803a4300e9080396f00e5b40396b01e5a4039670165940396300e5840895b02255c0394f00e52c0394700e50c0693f0124ec0493701a4cc0692f0164b40692b01e4a4069270164940692301a48408c5b00f15c08b5b012d6804b57012d5803b4b00ed2804a5701293c03a4b00e91c06a430128fc04a3d0128dc04a3501a8cc0895b02255c1094f00e52c0394704250c0c93f0164f40c93b01e4e40c9370164d40c93301e4c40692f0124ac0492701a48c03d7d0235ac03d6700f1f408c6b0231a808c6702319804b6d012d9c04b65012d7c03b5b00ed5c06b53012d3c04b4d01ad2c06b4a01ad2406b48012d1c0cb46012d1404b4401ad0c06b4101299c04a6601299406a5f02e97803a5b00e96803a5700e95806a5301a94806a4f02a93806a4d78093006a4b01a92806a4901a92006a4703291806a4579491006a4301a90806a4101a9000896b02259c1395f00e56c0395704e54c0c94f0165340c94b01e5240c9470165140c94301e5040693f0124ec0493701a4cc0692f0164b40692b01e4a4069270164940692301a48408c5b00f15c08b57022d580ab4f02ad380ab4d01295c04a4f01293403a4b00e91c04a4501a90c06a3b01a8e40895b02255c0b94f00e52c0394702e50c0b93f0164f40b93b01e4e40b9370164d40b93301e4c40692f0124ac0492701a48c06d6d0231b404c5f0131740ab5f00ed740fb5b78cd640fb5700ed540ab53780d4408b4b022d1c06a6101291c04a3f01a8ec04a3701a8cc0a95f0165741f95b01e5641f9570165540a95301e5440894b02251d1f13f03e4ec0f9373604cc0692f0124ac0492701a48c0ad6d02317c08c5d02315c08c5502ad8406b5301ad4408b4b00ed1c03a5f00e97406a5b01a96404a5700e95406a5301a94404a470128fc03a3b00e8dc06a3302a57c0595d02a56c0795902a55c0595502a54c0795102252c0894702e4fc0393b00e4dc0b93301a4bc0492b01249c0692302316c03c5702adb404b5b012d6808b57012d580ab4f02ed380ab4d01295c04a4f00e92c03a4701a90c04a3f0128f406a3b01a8e804a3702a8d804a3502256c0895702e53c0394b00e51c0b94302a4fc0593d02a4ec0793902a4dc0593502a4cc0793101a4bc0492b01249c069230235bc03c6f02f18c08c5b02316803c570231580db6f784db80bb63780d8804b5b012d6808b57012d5806b4f01ad3806b4d0129bc06a6301295c04a4f00e92c06a4900e91c06a4301a90404a3f00e8f406a3b00e8dc03a3504e5bc1396302256c0895702e53c0394b00e51c0b94302e4fc0593d04e4ec0793904e4dc0593502e4cc0793101a4bc0492b01249c06923 18 262143 7 127 11 2047 22 4194303
def cc_65_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb30c2ab42a30fa79a594b3a3f2786139f14e79859d2a76fe9998ce61895781c54539439b4c09d094e40440f31c33138c4102da6cab962609c85261793846300de742a9a07e58003f 0xf5b403c5f00f17403c5b00f15c08c5500f14c03b6100ed3c03b4b00ed1c03b4300e97c03a5d00e96c06a5900e95c04a5500e94c03a5102693de624b76891c09a4300e8fc03a3b00e8dc03a3300e57c0395d00e56c0795900e55c0595500e54c0395102653d6f14b55451c0994300e4fc0393b00e4dc039333084bca012b1f849c3e12300f5f403d6700f1f409c6d0271b008c6702319808c6502319008b7d7f8df008b67022d9808b65022d7c09b5e022d7409b5c0229ac08a6702e97c03a5b00e95c0ba5302a93c0aa4d02a92c1ea4902a91c21a4502a90c0aa410228fc04a3d0228ec06a390228dc04a350228cc06a310225ac0896702e57c0395b00e55c0b95302a53c0a94d02a52c2194902a51c2194502a50c0a9410224fc0593d0224ec079390224dc059350224cc079313044bc9f12b1f449c3d1230235bc08d6e0235b403c7d02316c08c5902714403b7d022d6c08b5a022d6408b58026d4409b500229bc04a6d0229ac06a6902299c04a6502298c06a6102296c08a5702e93c03a4b00e91c0ba4302a8fc0ca3d0328ec10a390328dc10a3502a8cc0ca310225bc0596d0225ac0796902259c0596502258c0796102256c0895702e53c0394b00e51c0b94302a4fc0c93d0324ec109390324dc1093502a4cc0c9313004bc9e12b1ec49c3b12302b1b409c5f02f16c0bc5702714c03b6d026d7c0ab5b02ad5c09b5301297c04a5b01295c04a5300e92c04a3b02a8e804a370128d804a350128d00995f03256c0c95702654c0b94f02e52c0b94702e50c0a93f02a4ec0a93702a4cc0492f0124ac0492701248c03d7d00f5bc0bd6b00f59c09d6300f1f409c6f0271b80ac6b02b1a80ac6703319809c6302718804b7d718df004b6f012dac04b6a012d9c08b66012d8c04b5f02ed7804b5d86cd7004b4f01ad3804b4d01ad3004a6f0129ac04a6701298c03a5b00e95c04a5301292c0aa4a0129261924801291c04a4601291404a4401290c04a410128dc04a360128d40996f0325ac0c96702658c0b95f00e56c0395702e54c0a94f02a5340a94b0525240a94782c5140a94302a5040493f0124f40493b01e4e4049370164d4049330124c40492f0124ac0492701248c03c5f02f16c03c5702714c04b6d012d7c04b5b012d6804b57022d5804b53012d3c0bb4e012d3406a5f01a96c06a5701a94c03a470128dc04a3601a8d61623402657c0c95b03255c0995302e53c0394b00e51c0b9430124fc0493b0124dc0493301a4bc0692b01a49c0692300f5f403d6f02f5ac03d6702758c03c7d0271bc09c6e02b1ac1ec6a03319c10c6602718c09c62012dbc06b6b01ada804b67032d9806b63012d7c0bb5e00ed5c06b5301ad4804b4f02ad3804b4d864d3004b47012d1406b4301ad0806b4101ad0006a6f01a9ac06a6a01a99c08a6601a98c03a5700e95804a4701291804a4501291006a3f01a8f806a3d0265bc0c96b03259c0996302e57c0395b00e55c0b95302a53c2394d04252c1094904251c1094502a50e0814101a4fc0493b0124dc0693301a4bc0592d01a4ac0792901a49c0592501a48c0692100f5f403d6f02f5ac03d6702758c04c6f0131ac08c6a01319c04c6601318c03c5b00f16803b7d026dbc09b6e02adac21b6a032d9c10b66026d8c09b62012d3c04b4e01ad3406b4c0129bc04a6b0329a804a6701299804a6301297c04a5e00e96c04a5302e94804a4f01293804a4d0128fc04a3e0128f404a3c0128ec04a390128cc0aa320128c6152300265bc0c96b03259c0996302e57c0395b00e55c0b95301253c0594d01252c0494901251c0494501250c0794102a4fe1113d0424ec109390424dc1093502a4cc149310124bc0492b01249c0492300ed3c0bb4b00ed1c09b4302693c0ca4b03291c09a4300e8ec06a3302653c0c94b03251c0994302e4fc0393b00e4dc0b93308e4bc1592b08e49c1592300f17c0bc5b00f15c09c53012d7c04b5b012d5c04b5300ed2c06a6d01a97c06a5b01a96806a5702295806a5301a93c0ba4e01a93404a3f0128f806a3d8588f00995f03256c0c95702654c0b94f00e52c0394702e50c0493f0124ec049370124cc0692f01a4ac0692701a48c0ac6d02717c0bc5b02f15c09c5300edb409b5f02ad6c0ab5a02ad5c0cb56026d4c04a5f01a96c04a5701a94c03a4701a8ec06a3a01a8e404a3702a8d80995f03256c0c95702654c0b94f02e52c0b94702e50c0a93f02a4ec0a93702a4cc0692f0124ac0492701a48c03d7d00f5bc0bd6b00f59c09d6300f1f409c6f0271b80ac6b02b1a80ac6703319809c6302718804b6f01adac04b6701ad8c04b5f00ed6c03b57012d3c04b4d01ad2c06b4a01ad2406b48012d1c0ab46012d161534401a9f5aa27c01a9bc06a6b01a9a806a6702299806a6301a97c0ba5e01a9761425c01293c04a4e01293404a4c01a8fc06a3e01a8f40996f0325ac0c96702658c0b95f00e56c0395702e54c0a94f02a5340a94b83c5240a94708e5140a94302a5040693f0124ec0493701a4cc0692f0164b40692b01e4a4069270164940692301a4840ac6d02717c0bc5b02f15c09c5300edb409b5f02ad6c0ab57026d4c09a5f03296c0ca5702694c0ba4f02e92c0ba4702e90c0aa3f02a8ec0aa3702a8cc0595f01656c0595701654c0394b0164ec0a93a0164dc059360164d4059340164bc0592b01649c0592300f5f408c6a01319803c5a016df405b6a022d980bb5e016d7404b4e016d360934c0329a804a660129780ba5201293804a4d0128f404a390128d404a3101653404949012514059410164d80593500f5f403d6f02f5ac03d6702758c03c7d0271bc09c6e02b1ac0ac6a02b19c0cc6602718c09c62016df52737c016dbc05b6b016da805b67022d9805b63016d7c0bb5e016d761235c016d3c07b4e016d3407b4c0269bc0ca6b03299c09a6302e97c03a5b00e95c0ba5302a93c0aa4d02a92c23a4902a91e1124502a90c0aa410168fc04a3d0168ec06a390168dc04a350168cc05a310165bc0596b01659c0596300e56c0395701654c0594b02a52805949838520059470165180594501651005943016504059370164d8059350164bc0592b01649c0592301adf406b6a022d980bb5e01ad7406b4e01ad3407a6a0329980ba5e01e94805a3d01e8e405a3501a8c40796a0225980395601a5380494a0125180694201a4d8079358304d00792e01e4b403c5f02f16c03c5702714c05b6d016d7c05b5b016d6805b57022d5805b53016d3c0bb4e016d3409a5f03296c0ca5702694c0ba4f00e92c03a4702e90c05a3f0168ec05a370168cc0795f01e56c0795701e54c039470164dc0593601e4d60713401e4bc0792b01e49c0792300f5f403d6f02f5ac03d6702758c03c7d0271bc09c6e02b1ac21c6a03319c10c6602718c09c62026dbc0cb6b032d9c09b6302ed7c03b5b00ed5c0bb5302ad3c14b4d042d2c10b49042d1c10b4502ad0e0f3410169bc07a6b01e9a805a6703299807a6301697c0ba5e00e95c07a5301e94805a4f02a93805a4d83893005a4701691407a4301e90807a4101e90005a3f01e8ec05a3701e8cc0796f01e5ac0796a01e59c0896601e58c0395700e55805947016518059450165100793f01a4f80793b0124e8079370124d80793301a4c80792f01e4b80792d02296808a5600e9280ba420128f804a3a0128d804a32032568059560165380b9420164b4049290124940492100f5f408c6a01719803c5a012df404b6a022d980bb5e012d7405b4e012d360c34c01293404a4901291404a410128d804a350325a8059660165780b9520165380594d0124f4059390164d40493100f5f403d6f02f5ac03d6702758c05c6f0171ac08c6a01719c05c6601718c03c5b00f16803b7d026dbc09b6e02adac21b6a032d9c10b66026d8c09b62016d3c05b4e01ed3407b4c0269bc0ca6b03299c09a6302e97c03a5b00e95c0ba5301693c04a4d01692c05a4901691c04a4501690c06a4102a8fe0b23d0428ec10a390428dc10a3502a8cc23a310165bc0596b0325a8059670165980596301657c0595e00e56c0595302e5480594f0165380594d0164fc0593e0164f40593c0164ec059390164cc0a9320164c6061300164bc0592b01649c0592301ad680cb5602ed3806b4202296808a5602e93803a460168f804a3a0128d805a320164b4049290164940492101b1a80cc6602f17806c5201ada808b6600ed5806b4e01ad3405a3d01e8e405a3501a8c40797d01e5a80896602e5780795d01a5380494a0125180694201a4d8079358244d00792e01e4b403b4f02ed2c03b47026d0c09a4f03292c0ca4702690c03a3b01e8cc0994f03252c0c94702650c0b93f00e4ec0393702e4cc1592f08e4ac1592708e48c03c5f02f16c03c5702714c05b5f016d6c05b57016d4c03b4b02697c0ca5b03295c09a5302e93c03a4b00e91c0ba430168fc05a3b0168dc05a3301e5b40795f01e56c0795a01e55c0895601e54c0794f02e5380794d0164fc0593e01e4f60713c01e4bc0792b01e49c0792302b1b409c5f02f16c0bc5702714c03b6d026d7c0ab5b02ad680ab57032d5809b5302697c0ca5b03295c09a5302e93c0ba4b02e91c0ba4302a8fc0aa3b02a8dc0aa3301657c0795b01655c0795300e51c0793b01e4e8079390164dc0a9360164bc0792b01649c0792300f5f403d6f02f5ac03d6702758c03c7d0271bc09c6e02b1ac0ac6a02b19c0cc6602718c09c62026dbc0cb6b032d9c09b6302ed7c03b5b00ed5c0bb5302ad3c0ab4d02ad2e0834902ad1c14b4502ad0c0ab410169bc07a6b01699c07a6301697c03a5b00e95c05a4f01693407a4b01e92807a4901e92005a4702a91805a4581891005a3f01e8ec05a3701e8cc0797d3305f00796f01e5ac0796a01e59c0896601e58c0795f02e5780795d8145700594f0165380594d0165300793f01a4f80793b0124e8079370124d80793301a4c80792f01e4b80792d00f1b403c5f7fd16c03c5702714c03b6d026d7e1d35b022d6a1c357022d5809b5302697de425b75c95c09a5372493c03a4b00e91dae2438688fc04a3d8608ec06a3985c8dc04a3584c8cc06a3102657d6d15b54855c099534a853c0394b00e51ce11438404fc0593d8344ec079398284dc059358104cc079312f84bc9c12b1e449c3912300ed7c03b5302697c09a5300e8fc03a3b00e8dc03a3302657c0995300e4fc0393b00e4dc039332f04bc9a12b1dc49c3712302617c0985300e0ec1182f03a0ac1182703a08c1181f03a06c1181703a04c09c6e00edbc03b6300ed6403b450269bc09a6301a92404a4500e8fc03a3b00e8dc03a330265bc0996301e5240594500e4fc0393b00e4dc039332ec4bc9912b1d849c3612380812003c55022d540da4f00e92c03a4703690c08a3f0228ec08a370228cc0d94f00e52c0394703650c0893f0224ec089370224ccba12f2604ac741270d448c03d7d00f5b403d6700f59408c7d7f91f003c6700f19803c6500edf409b6d022d9c08b66022d9408b640229ac08a6700e97c03a5b00e95c03a5302293c04a4d02292c06a4902291c04a4502290c06a4102e8fc04a3d02e8ec06a3902e8dc04a3502e8cc06a310225ac0896700e57c0395b00e55c0395302253c0594d02252c0794902251c0594502250c0794102e4fc0593d02e4ec0793902e4dc0593502e4cc079312e44bc9712b1cc49c34123 18 262143 7 127 11 2047 22 4194303
def cc_65_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9962c80a30014 0x23af807d7408eb604f59023ab807d5408ea604751023a5811d2408e8e04f410232f80997408cb6036590232b80995408ca6036510232581191dce47ee123b6f11bb648cc08abe02d5d022ad80f56408aae02d55022a980f54408a96045474bc9fa264ed0026e729333209794c4ac8424e2792302f27b9a93403c9601e476e92281790c0bc7e0263d03f1d80d8e40fc6e0263502f1980d8c40ba9e9714d00ea580751cfe28a05d4302e9f80b4f40fa7603d3903e9b80b4d40ba6603d3131c9794a4ac8324e2712372d1fb808edb946ed82334b09fa224ecfd26e71933314979464ac8124e209230461f81d0ec1186e074330461781d0ac1184e074230460f81d06c1182e07413801acc42d2403e8a0364901322b948fdbf476dc2376bd1980f52405a8a9593f4409d9f84dce22666212f2889590049c4024710048 13 8191 6 63 10 1023 21 2097151
def cur_65 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_65_17 (Nat.sub p 544)) (cc_65_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_65_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_65_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_65_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_65_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_65_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_65_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_65_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_65_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_65_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_65_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_65_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_65_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_65_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_65_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_65_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_65_0 p) (Nat.blt p 32)
def f_65 : Nat → Nat × Nat := unpackForestF 0x317e206931004800629802d7e046b70235786dae4088fe196990223b8111bc2c8f2146890a25c81119c22d721148b0213f839a0c1c932042770634c82d1ec084de0926902b4981c9e40a912052b902133005a9c041200169efed627f631bfcd85fd6dc00b4b7eeb1002d1c01686fa3597ddb23e8d2df5ad0fa3470052fbe4911eb8b6f7e707bd363d715dec8b4f64567ad2700294de969200a4f79d323bf1bde5488efc6378dacbbe9b9e06dcf036277d2700292ddd692e956276eb43a4dbdd8ce0ec36c749b1ba71b9d38c4e9b6e74db13a4d440148ee824e00521b895bdcb8b0e5b5472c2c38958dc48c6e245b71229b8cd85c46dce22620051fb7d5bdc04a8e00586fab1b7c9b801476da56f6e62c372d61b90b0da5636deb0b69189b58a6da0400051bb535bdb04a8d80586a6b1b5318da98b6d4c536a5b7354d85a94dc00a33655acb4cd9195696d2568655a3b4499195496d056865523b3cd919547ece2646551db331a199080caa376593e32c991954660095f64ca22fb16d90ce0c816c5f62bb1c4d17d6b6c5e7062cb62fad5d89288beb4f61c9a2fad2d83ae0c195c60c282fad1d81268beb435fa2d2fd1597d29c009535c9a4af4d517247ebc2545c91daeb16175080b92375cd2a2e48cc0129eb816456a37adc5115a8c6b6164569b7ad44d15a6c6b4144569a7acc4d15a696b215c569a3ac44d15a686af3595791fabc8cd5a2dcadb6e56db12b453801296ac3494f2b12ad5a13c6dea9e7054db6278d8d4e8dca7462539b729cd893c6a2a65684f137a939c1494d89e26351b3928cdb13c47ea1c6050d362788ed418c09e2374f73927b1813d4d89e233004a3a745113169e9c1344c5a5a6a571350a098b474cc9a262d0d3129c00943456b7a591612c6a896058456b1a2b18d158b68ac5349db0a2adb9256c88aa6f48d2222a98d216a88aa5f4793f23c911154b68de7246db622a95d194888aa5345527a2a90d152c40093f40ab7a22551110b08156343cb2204dbd0d2688136342caa204d7d092688135b41a3020c5b1026ae82134409a9a045b80127673d6f3f62c1fad60fd0b073d633eeb09cf188f98d073a6f3dab81ec970e74c67a45839d2f9e4970e74b67846039d2b9dc970e74a6744533a12f9d094ce849e7424339c200024dccaade7195438c2c19558cca8c66545b32a299bc590ca6de6e134329b19b4550ca6be6bb7e35c9a194d6cd3ce469c6034cb6194d5cd126865353329a7994d0cca4dc65b6132d369945b8012665456f3162c98a950c50b05456330d321511bcbf8d65fc672fd2215118cbc4a85e0582a22f96d9c8b6ae65c4712da3f16c910a88b659e722cd3615115cb1488544532bdac9509b8a9ade560582a6b1952db8a96c45424e0049790d5bca38b25195428c2c10d58ca12c84346f2763593b19c9d28843463268aa134160868be4a672252b992d1c4948fc4a14421a2d9239c8912d84345723ca210d14c8d6b24316e21eb791416087ac643b6e21db110c5380125628d6f2062c902d60810b028d631fdb40a31bc7a8d63e3701ea338f4d20518c63bb581dc2c0a317c756d0386721c2b98e51c4708fc383481462d8db9c86d6c028c571ada40a314c67ac233c6119d270a2d885dade32058176b18bb1b85d8c42ec5e176290ba9b85d4c428b42169a48b4110528a62935f149a98ac1105269e293431481f8a40dc510600092700ab78831644369e2645c10da58941404368e23b4c11c20089150446f82203810da1882550410b0015630fcb20051bc3a8d61e17c0ea33874510028c61b9540dc2c00517c31ce418d730ce388631f8312880145b0bb3905c5b0028ae1614400a2981917c1e6921023f0811d84a5002508010237085360424a02105010233078a203c1200c8a60635f065ad834980196ae06353058a202c1200c69e08d6204631824d84116dc0634b03ab101c9400c68e063430091a012db4096b20116e00eb780c16003ac601b6e00db1004538012460003f 10 11
set_option maxHeartbeats 0 in
theorem rc_65 : dagCheckRootsV4 fullMask g_65 ep_65 547 bds_65 (dagTraceF fullMask rootStock 11 f_65) (cur_65 0) rootStock 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_65_17 : treeBlockF 544 547 (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) = true := by decide +kernel
theorem nj_65_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_65_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_65_1 h1 h2)
theorem nj_65_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_1 (fun _ h1 h2 => treeBlockF_at nb_65_2 h1 h2)
theorem nj_65_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_2 (fun _ h1 h2 => treeBlockF_at nb_65_3 h1 h2)
theorem nj_65_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_3 (fun _ h1 h2 => treeBlockF_at nb_65_4 h1 h2)
theorem nj_65_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_4 (fun _ h1 h2 => treeBlockF_at nb_65_5 h1 h2)
theorem nj_65_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_5 (fun _ h1 h2 => treeBlockF_at nb_65_6 h1 h2)
theorem nj_65_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_6 (fun _ h1 h2 => treeBlockF_at nb_65_7 h1 h2)
theorem nj_65_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_7 (fun _ h1 h2 => treeBlockF_at nb_65_8 h1 h2)
theorem nj_65_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_8 (fun _ h1 h2 => treeBlockF_at nb_65_9 h1 h2)
theorem nj_65_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_9 (fun _ h1 h2 => treeBlockF_at nb_65_10 h1 h2)
theorem nj_65_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_10 (fun _ h1 h2 => treeBlockF_at nb_65_11 h1 h2)
theorem nj_65_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_11 (fun _ h1 h2 => treeBlockF_at nb_65_12 h1 h2)
theorem nj_65_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_12 (fun _ h1 h2 => treeBlockF_at nb_65_13 h1 h2)
theorem nj_65_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_13 (fun _ h1 h2 => treeBlockF_at nb_65_14 h1 h2)
theorem nj_65_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_14 (fun _ h1 h2 => treeBlockF_at nb_65_15 h1 h2)
theorem nj_65_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_15 (fun _ h1 h2 => treeBlockF_at nb_65_16 h1 h2)
theorem nj_65_17 : ∀ i, 0 ≤ i → i < 547 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := block_join nj_65_16 (fun _ h1 h2 => treeBlockF_at nb_65_17 h1 h2)
theorem nc_65 : ∀ i, 0 ≤ i → i < 547 → (dagCheckNodeV4 fullMask g_65 ep_65 bds_65 547 (dagTraceF fullMask rootStock 11 f_65) cur_65) i = true := nj_65_17
theorem lb_65 : LowerBin fullMask rootStock g_65 12 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_65 kn_65 sub_65 gl_65 rc_65 nc_65

def wg : List Gate := [⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [7, 6]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [12, 17]⟩]
theorem wfits : Monotone2 ⟨wg, 18⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 18⟩ (List.ofFn x) = Nat.testBit (4277071584 * 2 ^ 32 + 4276676768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4277071584 * 2 ^ 32 + 4276676768)) (13 - 1) := by
  rw [show canon fullMask (4277071584 * 2 ^ 32 + 4276676768) = g_65 by decide]
  exact lb_65

end PEqualNP.Outside.L_meta_90931

theorem PEqualNP.Outside.L_meta_90931 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277071584 * 2 ^ 32 + 4276676768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277071584 * 2 ^ 32 + 4276676768) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_90931.table2_from_lowerBin (4277071584 * 2 ^ 32 + 4276676768) 13 PEqualNP.Outside.L_meta_90931.root_lb PEqualNP.Outside.L_meta_90931.wg 18 rfl PEqualNP.Outside.L_meta_90931.wfits PEqualNP.Outside.L_meta_90931.weval

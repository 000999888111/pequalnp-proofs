import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102132__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xff00ff00ff000000ff00000000000000ff00ff00ff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffaaff00ff000000ff00000000000000ffaaff00ff000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccffccff000000ff00000000000000ffccffccff000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0ff00fff00000ff00000000000000fff0ff00fff00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeffccff000000ff00000000000000ffeeffccff000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcffccfff00000ff00000000000000fffcffccfff00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaff00fff00000ff00000000000000fffaff00fff00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffeffccfff00000ff00000000000000fffeffccfff00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (72, 88), (72, 104), (80, 88), (96, 104), (112, 120)]
def r1sG : List Nat := [24, 24, 40, 40, 48, 72, 72, 80, 96, 112]
def r2sG : List Nat := [56, 88, 56, 104, 56, 88, 104, 88, 104, 120]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44084759124024]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc72931bfe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd76b7fffea
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (25, 57), (25, 89), (40, 56), (40, 104), (41, 57), (41, 105), (48, 56), (49, 57), (49, 113), (72, 88), (72, 104), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (96, 104), (97, 105), (97, 113), (112, 113), (112, 120)]
def r1sG : List Nat := [24, 24, 25, 25, 40, 40, 41, 41, 48, 49, 49, 72, 72, 73, 73, 80, 81, 81, 96, 97, 97, 112, 112]
def r2sG : List Nat := [56, 88, 57, 89, 56, 104, 57, 105, 56, 57, 113, 88, 104, 89, 105, 88, 89, 113, 104, 105, 113, 113, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [45188582496312, 54053798242360, 53984810326072, 89168645535832, 80440867698792, 44084775967032, 80372417706072, 89271320459377, 123627030198328, 80476437047352, 106829551057000, 106761368459320]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 33
  | 6 => 14
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5953a
  | 4, 0 => 0x7e36faba5c7a83133c3055982cb624a9237da5fe23266013159c37de0e42d30a0b3d7db204ba461a0340e799027dd069
  | 5, 0 => 0xb2865ff0ad2d32d18d2f0175805f60747ee1c8087e36faba7aa9aa215b25381056ddf0c85067afec49a63ba148788e3346ba550045c27d022f22141f2ec90423254ec5cd2466f6bd2438a28a21cd39ef1c17839c19c0c09418b5d781186cb2da183c2d810e562f1a0d7b7fd30cc7e4220b1ce2e80ad4a33c0a366b2f0445030701830c74
  | 6, 0 => 0xd5ba44c8805f60747aa9aa216966c9c1590656825267755a480ab6a645c27d023b0c626d2d7be4721579c2810f7b08620d96fa97040e0671
  | 7, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc080c000c080c000000000000000003030303000000000303030300000000c0c00000c0c00000c0000000c000002020202020202020202020202020202c000c000c000c000000000000000003030000030300000303000003030000c000c00000000000c000c0000000003020302030003000000000000000000
  | 0, 1 => 0xc080c080c080c080000000000000003030303000000000000000000000000c0000000c0000000c0000000c0000030300000303000000000000000000000040004000400040c0c0c0c0c0c0c0f030000000000000303000000000000c0c0c0c0c0c00000000000000000003000300030003000300030003000300
  | 0, 2 => 0x80808080000000008080808000000030203020302030203020302030203020000000000000000c0c0c0c0c0c0c0f020302000000000302030200000000c000c000c000c000c0000000c000003020302030003000302030203000300c0c0c0c0c0c0c0c0000000000000000030003000300030003000300030003
  | 0, 3 => 0xc0c0c0c0c000c0000000000000000000003030000030300000303000003038080808080808080000000000000003030303030300000303030303030000c0c0c000c0c0c000c0c0c000c0c0c0101010101010101010101010101010180808080c0c0c0c080808080c0c0c0c000000030303030000000003030303
  | 0, 4 => 0xc0c0c0c0c0c0c0c0808080808080808020002000200020002000200020002c0808080c0808080c0808080c08080a0202020202020203030303030303030040004000400040004000400040005010000010100000101000001010000c000c000c000c000c000c0000000002020000020200000202000002020000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x60883d0054250840025083d0019310c4002481450018240f428810e3146344303500b182210028810940060881d001851034
  | 5, 0, 0 => 0x60888d150060888915015182588501518211050060a11115006220791500608811f500621e45d500609a411501c28811150066cd111500608844f501518221a5002219611518221744c600609620f5
  | 5, 0, 1 => 0x620d8115006090991500609621150060a5211500018220f40060844115024182211500608810f500811e61150060881095006092211508a20444e60022046115182044443618834444c60060964115
  | 5, 0, 2 => 0x609045d5
  | 6, 0, 0 => 0x60881115006096211500608441150060886915182588111670608811161822044116002204611519b088111618220444e61822271116182204443600608845d55460881116
  | 7, 0, 0 => 0x60881115
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 34
  | 5 => 40
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6f001f01fc31c0079b66cc00f0018e1c3c00078187800
  | 0, 1 => 0x36f001f0000000007e38000c90fff801c03fc0000078ff
  | 0, 2 => 0x300d806dfbfc003ff9806f000f01e61fbffffc007f8700
  | 0, 3 => 0xf8f00071e3c0db0007f87ffc7ffff9264ccdff6783f80f
  | 0, 4 => 0xfffd986c1800db3679b67ffc9020182040c03c7803060c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff955f95fd79d7afbb66cc9bf155cebd7e629fafffcaa
  | 0, 1 => 0xfff955f952820d5aff3ac0a0006abc81d57ffe554dfbff
  | 0, 2 => 0x748d89fffffc001aafe57f59bf7ffffffffffe55320400
  | 0, 3 => 0xfff954314281db2447fffffffffff1264cddf76701a80a
  | 0, 4 => 0xfffddcc81003df7efbb67dd00000102244e6fdffb3264c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 11
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe83f9c1ce24f9a29d5ba44c8cc921e8daae6fcc66966c9c150308b7346794ab429fa3bf02439a03d0d96fa97
  | 6, 0 => 0xef4e0f66420dbfcf22f9c7f4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 33 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 33 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 14 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 8 := S_121.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 98), (72, 88), (72, 104), (74, 90), (74, 106), (80, 88), (82, 90), (82, 114), (96, 98), (96, 104), (112, 114), (112, 120)]
def r1sG : List Nat := [24, 24, 26, 26, 34, 40, 40, 42, 42, 48, 50, 50, 66, 72, 72, 74, 74, 80, 82, 82, 96, 96, 112, 112]
def r2sG : List Nat := [56, 88, 58, 90, 98, 56, 104, 58, 106, 56, 58, 114, 98, 88, 104, 90, 106, 88, 90, 114, 98, 104, 114, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46292405868600, 55088632715320, 81476240685144, 123326536235112, 44084791763512, 81544691071074]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3b77ec77
  | 4, 0 => 0x683be5b237ce6122
  | 5, 0 => 0xd1f9a0ff94313c408d77a5d889219d1864925a5d24ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000b41400001414000014140000141400028002800280028002800280028002805040504050405040504050405040504a0a0a0a0a0a0a0a000000000000000141414140000000014141414000000028000000280000002800000028000005040504050405040000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0b4141414000000000000000000000000000282800002828000028280000282c040404040404040404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2650424134
  | 5, 0, 0 => 0x2518350b2658526583a6025893502645350268735
  | 6, 0, 0 => 0x265835
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe1e10ce0e0f01e1ef0dfdfffff000f00ff000000f0df000
  | 0, 1 => 0xffff0000031f1f00d9d9c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x581810ceaeafa7e7effffffffff95af95ff586a6affff95a
  | 0, 1 => 0x6a5f959503151505d9d9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc2a576ec53eefe4331759021
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_123 : Lower dom_123 roots_123 goal_123 9 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 96, 98)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 88), (82, 86), (82, 90), (82, 114), (96, 98), (96, 104), (100, 102), (100, 108), (100, 116), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 82, 82, 82, 96, 96, 100, 100, 100, 112, 112, 112]
def r2sG : List Nat := [84, 86, 56, 88, 58, 90, 60, 92, 62, 94, 98, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 84, 88, 86, 90, 114, 98, 104, 102, 108, 116, 114, 116, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [50707699357752, 110149643679848, 90289713985624, 85994344036450, 85994613389396, 90496645485656, 59503859095608, 59572880954424, 85959984298088, 85891534174296, 85959984560226, 48500084990520, 46292472845368]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 33
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc031953a
  | 5, 0 => 0xd804597fc89778d3bbe6b6e8af27ed4859587bb955834cfc4292de8716960bd00c02ebe0
  | 6, 0 => 0xe275b629e1c87bdcdf4ff5ebc0e5ddb8b6213bcdb48b8505b07a5041a1086b1d9354fe3a8091dd52728df8827220ee19721a0e6b653b719e5de930955204903b51f1313447d0e34d46c0ecab3fbeb21a37c11af0355bd1d2321fc6b131349e7b2f228575248f6585233de51b18aac52b16aba0df0bd32a630b71c0cb09762d570114de3f
  | 7, 0 => 0xfb022fcedd5a9d66c4b9451aa6db65159f0900429eb586be91edaff877c76deb6b3ea211635d6ed14900c2cb407e18383e6da2db34e3af232cdfff61
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab41414141414141414141414141414142aaa80002aaa80002aaa80002aaa800055505550555055505550555055505550aaa00000aaa00000aaa00000aaa0000155115510000000015511551000000002a802a802a802a802a802a802a802a8055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00440045555555540044004555555556aaa2aaa282828282aaa2aaa2828282855550000000000005555000000000000aaaaaaaaaaaa000000000000000000011111111111111111111111111111111000000002aaaaaaa800000002aaaaaaad5000000550000005500000055000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaab414155554141555541415555414155540002aaa80002aaa80002aaa80002aaad5555555000000005555555500000000aa00aa0000000000aa00aa000000000155555555555555555555555400000002aaa80002aaa80002aaa80000000000055555555000000000000000000000000
  | 0, 3 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155115511551155115511551155115512aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000aa88aa8888888888aa88aa8888888888004400440044004400440044004400462222222222222222aaaaaaaaaaaaaaad5005500550055005500550000000000
  | 0, 4 => 0x155415541414141415541554141414142aaa80002aaa8000000000000000000055555555000000005500550000000000aaaaaaaaaaaa0000aaaaaaaaaaaa000154015401540000015401540154000002aa22aa22aa22aa2000000000000000055445544554455444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x11046290514218f0145046380514d081014c04628b50c1289014508818051c508119451020405
  | 6, 0, 0 => 0x1415d18a71805056c1180601414119a018065414118060141420460180505606280601414158a01801d414628f601414428f01801d4046295601410129501805c750504a601444118a018050158a54065054c818a01c04850462906
  | 6, 0, 1 => 0x1416604a019404818a025700506418a01808cc0462806014144781018050588628060141444ca0180505046021601414118a2d801d414404a60141411a0018051f2062806014781195018014628f240600118a54901805040c12806
  | 6, 0, 2 => 0x50811805
  | 7, 0, 0 => 0x50518a3c068d414118a01c7505046280750504818a01d415d046280750504628095d414c0462807005046289019414118a01c751f14118a01c01d414118a650504629501c0505101280649414118a01d414118a3c07
  | 8, 0, 0 => 0x5050462806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffff1c078778f0bc3e0f8007f003ff1c07ff78ffbff00000078003ff00000066ffc000007f800ff3fcffffff8000000
  | 0, 1 => 0xfff807ff00c03ffffff99003ff1c07877efffc3e000007f00000fff800000000000e666e6ccf3200ffff80003ff00000000003fc
  | 0, 2 => 0x1c07877ffffff1f07fff8fffc31f07ff80ffc00ff00007fffc0000000000ff000ffffffffffc00e0f8007f00000ff00000000000
  | 0, 3 => 0xe0fff87fff3ff00e7fee6ffffeffffff80ff3fc0007f8000000000e666e6fff32ff1801190000100e666fffffff0007f800ff000
  | 0, 4 => 0x1c078778ffbc3e0f8000000000ff000000ff000fff8007ffffff00000000ff3fc00e7fe800000000e7fee6ccf32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2b551545c2f8778f0bc3f0faab7f553ffde7fff7bffbffd07aab7b553ffaf8554efffd548a57f82bff3fcffffffd4aaeab
  | 0, 1 => 0x75a807d400c03507aab10002abffafd7fffffd7f080007f55154ffffffd4aaeab25e666e6ccf32007aab00002ab8052a82b553fc
  | 0, 2 => 0x5c2f877bf5bd75f2fd7f8fafc30f055480aac00ff8554ffffd548a05502bff154ffffffffffffff0faab7f553ffff8554d4aac00
  | 0, 3 => 0xfafffb7fff3ffaff7feefffffefffffffffffff8a57f800aa2a8afe776effff76500801100000125e666efddf768a57f82bff3fc
  | 0, 4 => 0xde2fd77bffbd7f0faab54002abff8554ffffd54fffffffffffff8a57f82bff3fcaff7fec4aaeaaaff7fee6eefba
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 6
  | 6 => 25
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x74ed3fa0
  | 5, 0 => 0xe275b629977209d66630a0064a8771cf1d75d8c51560ac0d
  | 6, 0 => 0xf0d81135d935c62eccbbaca8bde94532affe837b8eac80a87ebd19ab7cb03c9e7bebb8af7bbcf7f878a8109f72694179672c3e163ffaa2fb365b98902ded25b22cc3c19828dd5a3c1c041e2e14e06d240eb9392b0ab64e8b0794ed70055a1b150466d66f
  | 7, 0 => 0xc9dcc0d1989b57018ed503768a8e202860b05f565f44859747cb630844996c483b20f4e12faee1db2ebb9d35183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd810484300
  | 5, 0 => 0xc410100350412000035041200005404120000104842000035041200
  | 6, 0 => 0x6101000008410000000121000000041100000000610000000000010000006100000000a1010000012100000000a1010000000001000000000000000000010000041100000000e1010000006100000000e100000000000100000000010000000001000004110000000000010000012101000000e101000000e101
  | 7, 0 => 0x1000000000000000000010000000001000000000000000000010000000001000000000100000000010000000001000000000000000000010000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

def isoMv_125 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 9 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (80, 88), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (96, 98), (96, 104), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101, 112, 112, 112, 112]
def r2sG : List Nat := [84, 85, 86, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 86, 102, 87, 103, 88, 104, 89, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 88, 85, 89, 113, 86, 90, 114, 87, 91, 115, 98, 104, 99, 105, 113, 102, 108, 116, 103, 109, 117, 113, 114, 116, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [111408488535153, 91376355923032, 111253467052136, 51811522730040, 84787741745748, 58469091136568, 91496213919857, 111391375775848, 59503875938616, 111287692572785, 87063807670370, 91600468857944, 85891551017300, 91461854181475, 60607683450936, 87098436761684, 86995357809748, 90289730828632, 89185922474584, 111253466134632, 56192456087608, 60676704921656, 78302074648674, 51811891434552, 91599695788120, 78302344132692, 60607985444920, 91393539258456, 87098167408738, 86995357546584, 51811891827768, 59572897797432, 56261478208568, 51811589445688, 111408488928369, 111408488536177, 60676888876088, 60608169007160, 87064681010280, 60676402927672, 60710761685560, 60710291002424, 51811589444664]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 75
  | 7 => 426
  | 8 => 208
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9df8824c75620ab25943ecda4c40fa9739d78c38
  | 6, 0 => 0x99c510479933e23f92ea8daa8fbe2ccf8cdb9e198a195c0b8537690b7ff27e9a7fc1182778aeb1e6771b8e8876b5a1fa7009635a67b9424d5d3febd559fd5def594311d45912f1fe5730dc3757081da656e2fdaf55f22714523b97b8522f30924e359f214a722e71495d66c945a1d1594142828c3be8e3c638ec6ded3701c37132c8c4d231cc075c2f5c65a02dc277e723b66f3a236bc6941fa289221e0d7aec1dfcadcb1c740f301bcdf91b19361dce17f6bf5a177cba5e17740a6e152dae9a14ea12190f0a51260e7bbb700db140450d861cc90a2f024c09a901a90984466e09434e330848379a054f2cb90311788501c6b55201b1e652010dc949003fdc58
  | 6, 1 => 0xe8e6f122c9439cb4c7fea118c18e893ebf191d62bbdce0baba1a5619b9a4e209b96108cf9cb39c069c99097f
  | 7, 0 => 0x152a4a5f14e9bf2214cf928c14b56dd9147ae8ee146edd031295148f124f981e1194913011887d46115b7150113ef713112a82ff1129b4bb10f7812610b7049610b1f34d1092fa651058ad200fd16bd10f4dab8f0f4c529b0f00e8f20e977a600cab99ef0b9faaee0b802fe30b37ca880a2dc9cc0a16031a0a15f3e709e8b8d709cc390809a901a9092077a6090bc3260891d3ec085d631f07dca6b807b4cd8f0757ceb106e6a5af06da9beb06cb4f9005d9c2e605b0d54a05a639de0598aa6305356f3f04dec94f046a446b04311bd203d7999b03d63cb302c3a51a025b3ce8024a685701eef99d01c0a2e70187ef9600bfa29700bd33700026efe000086ca6
  | 7, 1 => 0x2de920fd2de73c532de1a7bd2d8fa4172cd3970b2b7c21eb2b57f9062adb17f52a7b08f32a77c53e2a5c92ff29e3487529af40fd29acf089299e8c2529440cf72907653629018c11282aaa3b28149a7c274f281426b6df3d26668a4326653d7e25fe02b425b64e9e2579799f246cacb8245298f52449d08223c9f221232ed8b321c1e7cd21af3d4421aef5ac212616c920dbf520206b94ad203dc7d22039438d200418631f70f68e1f4709081efb0e661ed15e401e2d3a7e1e22fe391df8bd821c71e4881beb86cd1be02c5f1ace148f1a6f990019f6988819d92b0a19574436188ddd5718197f5f1815c0da175e0d3116a5f85a163d2d17161ca6fe15e7beba
  | 7, 2 => 0x46605aa5461875a546007c0b45b5c21a45553f88435f33b6434e2aa4433ac4fe42eea78f42c38ebe42870bdb427afdc541dd505641dca50e4141bd0540d2088b406732c94061a00640293b843f6881563f66c3a93f1870c53ecc601d3ec2225c3df1af803dd8f73f3d9558c63d8a41553d0b30453c763adf3bc6ce883b635ccc3af7f12a3a7a461f3a6769953a62e81e39c4b5a939abfd68395d73d2395d477e386169bc384608913707075436683034361560093541fef9352a871634c0a980338ad150328181fc31e86e6d31db9e1631a40be0318250eb30c1874830706a92300855542f8cd8d72f6347442f09dd4f2ec3067e2ea802ca2e5488252dfeff86
  | 7, 3 => 0x667c32fc662ec62465cb6ba365b6965d632f8c2e622c7885622700646201cc4d614341505ffd99475ff310fc5f8e52905f4173ee5dd449385d1647795d0815c95be9bf4c5b7166095b65c7305b2f385c5a6ab3525a53194659b96e7759b0721d59840d7a593190ac58bae348585f81d558543d5457e3f66c569204975612523f55eca32754a6ceaa5497707f5429d84b541c01f053b74a9a539e9259532471ac515586d5512dacb8510967b85025c54b4ff0fb434da656434d745a754ca055284c1f5fb94bea8d404be803844bc4016c4b5bdbda4b04e4424a2d75e249db5121496638ed48471d1647670017472ee203471a17ac46dbfe3246b6f1a6466de167
  | 7, 4 => 0x8f5a87fa8e51afca8d93fd858b23a6058a5d4af889fc154188dc4f8288856b3a885d303a87d22e5586f6ac2e86cc72ee8698f6258687d54986491d0e8645f255857a9b80852758b6848f9194847892e482649a20820bd9fa81a401858142ead8806297bd7e89b94e7e2c17d27dd76e347d2177ed7cf9946c7c3625d37c1c114e7a33cbf279d5109f796ca7a0792a414a78a679a9786ac26e7708dc6a765d3c6c758df98c73e68f527372886072cd55e772b15712713c407e70597767703e3a6a6f6568216f61bd9c6f0d31046ef52fa96e93a4626e3e6d736cf2899a6bc7f5d66b12ba756a5d6d8d6989366f698375266947d5d36929db1067f8662166e94840
  | 7, 5 => 0xbace1b3bbaa00935ba1a5619b960f291b94cd0e8b908a40ab6c626e1b5a4d64fb54488cab50de9bfb43bbb56b4098ec8b29efa65b27587ecb203ce36b1ea7882ac9d4b7eac6da9d2ac65e7a8ab53afa1ab392a54ab2b35feaabf6592aa8645b2a9cf8fa6a92a96a3a82e5aaba7beda6da55672b6a4d55030a4c2c051a40160d4a38a464ba359989fa2c5ab50a209c314a1fd5e51a0e9411fa03a69f59e86ebbb9e4b06549e1e2fe69d8277089c8b4a339c25687f9c2486ca9bd8e9f99b86401d9b7673659abc16a09a5d01ff9a552cae994f053596c3850396a410cb95738f3a94a260ae945e34389364fb899248a43491469563913f8e65913c4cbb90f6c0a6
  | 7, 6 => 0xfc5978d2f9a1a99ef89ec72ff3667e36ed565736ed4a3ecae9d38161e668c321e55f3bdfe2a5312bdb57c61adaa84752d9ec8cf9d6cee20ad4877296d43ee6d4d2bf91f9d275bea4d140a754d0d19668d045cd86cf007eb0ce98c8f3ccb0237dcc8bc1fbcad384d9c9f7080bc9b8d592c825cba5c748471ec5464492c537b917c465a25dc24e5a2fc1878328c17e92afbff9f808bf127549bcd10156bcb84041bbeff342bba7e2a8
  | 8, 0 => 0x3f3c68383ea9d6383e921bea3e8e344a3e70b6583d32d4f43a4ff25939fd135938668499378cbbd934ee810e326090e23157935130f8a7682e33970b2e1d54c32de250752d8fa4172d5db3a82c54b4db2b6edaf12b61d0852afd883e2a23fcd82a134ad9299e18fb28e43b1e27acf03a2603f20d24b74147242898c823c8f7f1211ed87820d44a15205957a51fe0c7f31f233dd11d6cc1251ca7503e1bcad370184d87b4179e9253168f19c113e03d4013d5d67113525e141316a2a01297dbf812621fea12409c6210fb98ac10cf47f70dac57240b0609310a1fa6d609362f25090539cd07e8d25006e1b52405bab0a9039fa6b5031a46c502bdf6fc01203cb5
  | 8, 1 => 0x73effae7712eded371246430709007b36e9f6f316ddf391b6c9dac1a69f4777369a020e96810f87c66a00faf6633c4bb65a3f96a657e3cb1645a3edd632f3cb56285beb26176ff93612176f45ffebdc45fcb7c025ed814615e46c38d5e10b92b5dfdfb1f5cd9d4965ccd19515c6d87de5be9bf4c5b03cc9f5a659f5159e3bf5458d9d41758afec9556bc14ea5628883b561caa3e54acda405497707f549491a2535bbafb52936dfc5259d3f651b693ab4ef8d9b44e8f2c294d654bd94d625a1e4bb054c548812873485d335648262bfc47e83f484747e7a84495d6d844542e9c431145a441dca50e41cdcf1041bf3ebf40c24e173fce115d3fb6052e3f9e5d00
  | 8, 2 => 0xcf7e006acb64243acb510693cb4a5d35c749d4ecc50d2899c4c3a943c4852277c0b1d38bbca76cc7bbec2fc5bb73ec4eb91526ddb85770afb36f1e86b3491b5db3294770b1b9b89cacb3705eac539738aba938e9aba72f48aa913bfaaa8f5ebaa9167427a69ea38aa6132c8fa5efcd559d74f3089b2729919b25797399563c299953801d971b78fa94c2039893ef512a9315886a92251e7690f3b9b090e1f93d8e51afca8d6e6b038cf5db518cac0e9988d05816887fc31785618e778379858d813494a08096d1e3802bb5fe7e29b6107dcf008b7d4fed507caee35a7b71e4607b6994847adff66a79fcbc39799058d57922f37978684b4e7761408c775fe21d
  | 8, 3 => 0xfc5a1117e9b49d18e6c9add1e5439b84e4ee52bee3db6be9e1b418c1e02ff8c6dff6d8e6dfb16006dfae7212deea97d0d64c5e49d4289873d1bae1c4cfc39cc5
  | 9, 0 => 0xf4ea3e47d54d50f2cd3d5fe9c2f82f95b777c4cfb34acaf8904481bd7be7163e3d421e4431caa44b2a92cbe429b9032419d93785120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffafffa00000000fffafffa00000000ccccccccccccccccccccccccccccccccfffffffffff0fff00000000000000000ffff0000ffff0000ffff0000ffff0000fffafffaf0f0f0f0fffafffaf0f0f0f0ffccffcc00000000ffccffcc00000000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff000000000000fff00000fff00000fff00000fff00000ffffffff00000000ffffffff00000000fffa0000fffa0000fffa0000fffa0000ffccffccffccffccffccffccffccffccffffffff00000000ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff00000000000000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffeecccc00000000ffeecccc0000000000000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xffffffff0000ffffffffffffffff0000ffff00000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaff00ff0000000000ff00ff0000000000fff0fff0fff0fff0fff0fff0fff0fff0ffccffccccccccccffccffccccccccccffeeffee00000000ffeeffee00000000ffccffccffccffcc0000000000000000
  | 0, 4 => 0xffffffffffffffffffeeccccffeeccccffeeccccffeeccccffaa0000ffaa0000ffaa0000ffaa0000fffafffafffafffa00000000000000000011333300113333001133330011333300ff00ff00ff00ff00ff00ff00ff00ffffcc0000ffcc0000ffcc0000ffcc0000ffffffccffffffcc0000000000000000
  | 0, 5 => 0xff000000ff000000ff000000ff000000ffeecccceeeeccccffeecccceeeeccccffffffcc00000000ffffffcc00000000ffeeffeeffeeffeeffeeffeeffeeffeefffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0fff0fff000000000ff00ff0000ff00ffff00ff0000ff00ff0000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xffffffffff00ff00ff00ff00ff00ff00ffff0000ffff00000000ffff0000ffffffffffffffffffffff00ff00ff00ff00fafafafaf0f0f0f0fffffffff0f0f0f0ffffffccffffffccffffffccffffffccffee0000ffee0000ffee0000ffee0000ffeeccccffeecccceeeecccceeeeccccfafafffff0f0f0f0fafafffff0f0f0f0
  | 0, 7 => 0xffffffffffffffff00000000eeeecccceeeeccccffffccccffffcccc0005ffff0005ffff0005ffff0005fffffffeccccfffeccccfffeccccfffeccccffff0000ffff0000ff00000000000000ffeeccccffeecccc000000000000000000ff00ff00ff00ffff00ff00ff00ff00fffefffef0f0f0f0fffefffef0f0f0f0
  | 0, 8 => 0xffffff00ffff0000ff00ff000000000000330033003300330033003300330033ffff00000000ffffffff00000000ffffffffffff00000000ffff000000000000fffaf0f0f0f0f0f0fffaf0f0f0f0f0f0eeeeccccffffcccceeeeccccffffcccc00000000ffffffff00000000ffffffff0000ffffffff00000000ffffffff0000
  | 0, 9 => 0xfffa0000fffa0000aaaa0000aaaa0000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff0000000000000000000000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffff00000000fff0fff000000000fffafffaf0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 10 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffff000000ff000000ff000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaaffff00000000aaaaffff0000000000ffff0000ffff0000ffff0000ffff00
  | 0, 11 => 0xfffafffafffafffafffafffafffafffaccccccccccccccccffffffffffffffffaaaa0000aaaa0000ffff0000ffff0000ccccccccffffffffccccccccfffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffffaaaaffffaaaaffffaaaaffffaaaaffff000f0f0f000f0f0f000f0f0f000f0f0f
  | 0, 12 => 0xccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaafff0fffffff0fffffff0fffffff0ffffffaaffaaaaaaaaaaffaaffaaaaaaaaaaccccffccccccffccccccffccccccffccff00ff00ffffffffff00ff00ffffffffffffffff00000000ffffffff0000ffffffaaffaa00000000ffaaffaa00000000
  | 0, 13 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffffffffff000000ffffffffff000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffff00000000ffaaffaa00000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffff
  | 0, 14 => 0xf0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaffaaffaaffaa0000000000000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffffffeeffeeffeeffeeaaaaaaaaaaaaaaaafffaaaaafffaaaaafffaaaaafffaaaaa
  | 0, 15 => 0xffccccccffccccccffccccccffccccccffccffccffccffccffcc0000ffcc0000ffffff00ffffff00ffffff00ffffff0000ffffff00ffffff00ffffff00ffffffffffffffffffffffffff000000000000aaaaaaaaffffffffaaaaaaaaffffffff00ff00ff00ff00ff00ffffff00fffffff0f00000f0f00000ffff0000ffff0000
  | 1, 0 => 0xffaaffaaffaaffaaffffffffffffffffffeeffeeaaaaaaaaffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaafff0fff0fff0fff0ffffffffffffffffffccffccffccffccccccccccccccccccffffffffffff0000ffffffffffff0000ffaaffaaffffffffffaaffaaffffffffffffffff00000000ffffff0000000000
  | 1, 1 => 0x110011001100110011001100110011ffffffffffffffffff000000ff000000ffffffff00000000ffccffcc00000000fff0fff0fff0f0f0fff0fff0fff0f0f0000fffff000fffff000fffff000ffffffff0fff0fff0fff0fff0f0f0fff0f0f0ff00ff00ff00ff00ff000000ff000000aaaaaaaaffffffffffffffffffffffff
  | 1, 2 => 0xffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffccccccccffccffccccccccccffccffcc000f000f000f000f0000000000000000ffccffccffccffccffffffffffffffff0055005500550055005500550055005500ff00ff00ffffff00ff00ff00ffffff
  | 1, 3 => 0xffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555ffffffffff00ff00ffffffffff00ff0000333333003333330033333300333333aaaaffffffffffffaaaafffffffffffffffcfffcf0f0f0f0fffcfffcf0f0f0f0ffeeeeeeffeeeeeeffeeeeeeffeeeeee
  | 1, 4 => 0xf000f000f000f000f000f000f000fffccffccccccccccccccccccccccccccffccffccffffffffffccffccffffffffaaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaaffccffccffccffccffccccccffcccccc
  | 1, 5 => 0xffffff00ff00ff00ffff000000000000fffffff0fffffff0fffffff0fffffff0ffaa0000ffaa00000000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeeeeeeffffffffeeeeeeeeffffffff00550055ffffffff00550055ffffffff
  | 1, 6 => 0xffffffffffff0000ffffffff00000000fff0fff0fff00000fff0fff0fff0000000555555005555550055555500555555fff00000fff00000f0f00000f0f00000fffafafafffafafafffafafafffafafafafafafafafafafaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaccccccccccffccffccccccccccffccff
  | 1, 7 => 0xccccccccffffffff0000000000000000ffaa0000aaaa0000ffaa0000aaaa0000000f000f000f000f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaffffaaaaffffaaaaccccccccffffffffffffffffffffffffffaaffaa00000000aaaaaaaa0000000000ff00ffffffffff00ff00ffffffffffffff0000fff00000ffff0000fff00000
  | 1, 8 => 0xffeeffeeffeeffee0000000000000000eeeeeeeeeeeeeeeeffffffffffffffffffaaffaaffaa0000ffaaffaaffaa0000ffeeffeeffeeffeeeeeeeeeeeeeeeeeeffaaffaaaaaaaaaaaaaaaaaaaaaaaaaafffcccccfffcccccfffcccccfffcccccffccffccffccffccffccffcc00000000ffffffaaffffffaaffffffaaffffffaa
  | 1, 9 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffffccffccffccffcc0000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 1, 10 => 0xffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff00000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffcccccc00000000ffcccccc00000000ffaaffaaaaaaaaaa0000000000000000ffaaffaaffaaffaaffaaaaaaffaaaaaafff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
  | 1, 11 => 0x55000000550000005500000055000000550055005500550000000000000000ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff00ff00ff0000000000ff00ff00000000ffff0000ffff0000ffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffafffaaaaaaaaafffafffaaaaaaaaa
  | 1, 12 => 0xffffffffffffffffffff0000ffff0000ffffff00ffffff00ff00ff00ff00ff00fffafffafffafffaaaaaaaaaaaaaaaaaaaaa0000ffff0000aaaa0000ffff000000330033000000000033003300000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 1, 13 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffffaaffaaffaaffaa000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff0000000000000000000055005500550055ffffffffffffffff
  | 1, 14 => 0xffaaffaaffaaffaaffaaffaa00000000ffffffffff00ff00ffffffff00000000aaaaaaaaffffffff00000000000000000033003300330033ffffffffffffffffff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff
  | 1, 15 => 0xffffffffffffffffff00ff0000000000fff00000fff000000000000000000000ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffccccccffcccccc0000000000000000ffccccccffccccccccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 0 => 0xffff000000000000ffffffffffffffffffffff00000000000000ffaa000000000000ffaa0000000000000000000000000000ffffffffffff0000ffaaffaaffaaaaaaffaaffaaffaaaaaa0000ffff0000ffff00ffffff00ffffffff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000
  | 2, 1 => 0xffff0000ff000000ffff0000ff000000ffffffff00000000ffffffffffffffffff000000ff00000000000000000000000000000000000000ffffffff00000000ffffff00ff00ff00ffffff00ff00ff0000000000000000000000ffff0000ffff0000ffff000000000000ffff00000000ffffffffffccffccffffffffffccffcc
  | 2, 2 => 0xffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffff0000ffff0000000000000000000000000000ffffffff0000ffffffffffff0000ffffffffffffffffff00ffffffffffffff00fff0fff000000000fff0fff000000000ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1e0e010041200600034180103015400040582812085000100e0103015400040180802005
  | 6, 0, 0 => 0x68104a010300010e0d02038020600091c000d020042023003000221003024441660003442010802440c00008400c090f8798000f008400c090a3000221d008400c16600034181b0e01800c040786c040104801c00040c868021000303408190084000187000442e10030242cc00078542006048518000d0204c02100030002411008400c096
  | 6, 0, 1 => 0x34081b1a82430c001a0340801030018000d198c802100030001a0400840620060003408011801800c0d010bc200900079c000d020b802100030001a0e128040c006000b4082c0084000c001583418010300180004150040c090b3000080105018120860001052100302400c000786c020604851800190580420280030004e0d0209802106
  | 6, 0, 2 => 0xfc08010801812c000787402100305180027068f808010830004e0d0606c02066000343601030f400c00068100606110018000d020f03601003000023b08018121660003408010800074c0006810721003025800041c0641601003000081c030242c08600034181b0308800c000206402100006180004010dc20090030001a010801812366
  | 6, 0, 3 => 0x20048e10030242ce0d0206c042f04801c00040c8042046003000081b05828120060011402100302400c0006810580108081800440580420090f3000220b00840121660003408430081800c0002098021020801800040d8641601003000080108108820060000420060490000c0d02038341c04801c000f0801812220a30001a260084050006
  | 6, 0, 4 => 0xd02038040104801c000d08018125000303408010313c00087000289c10030249ac00008400c09260518004b07804200604b0002201080181216600034081b1300400c000681020060492980004248040c090430001a04009200c006
  | 7, 0, 0 => 0x9c1a042e80420067000103a01081708200700010360b00824820070003408352d818124d70003408012d018b200700034080103024b00070003402100302450147000001a04018040c0060009c1a042b8040c097068100256080181200800034aa1003024a8007000340210049185000700034162f08024500070014c22010801812167000340852008181200700034080108018a2007
  | 7, 0, 1 => 0x34ca010302450007000001e0108018121460003408030e8040c00700010205c0488882007000346a1003024504d70003408640801844007000340210318245000700010160105040120070001036620302482007001840801080181200700010c00108018820070012c1a04008400c09700034080e0e018120070009c1a04008400c59700034085f0d82c02007001781a040d80412007
  | 7, 0, 2 => 0x340401080245000700178de270681002107000341601081645000737034080b1784012008001784e0d00840122870009c1a04368040c097000103a6c008400c00700034026b030245000700010be1b008188200700010021035024820070003408690801812007000340801081a01200700034081b00824001870019c1a040084012007000342a1003024500070001002100319882007
  | 7, 0, 3 => 0x34081a0e804200070009c1a040b8400c097000340878008181200700034081b0e81844007001dcbc0d02004120070681004010802400188000344a0108018001e700034083508018ec4d7000340835008400c74700034080b3a80420007000340210030a00074700034080139818120070681004011784012008000340801080181272700034080b00840e2007000340870070040c007
  | 7, 0, 4 => 0x48a604008400c097068104a010e0400c00800034082c008400018700034081d009680c00700034080b008401214700034fa1003024f800700034081c030240008700034081a080244400700010ea010801882007000346604160042000700034f60108018121e70000420062c8a08200700034081a3200420007000340210031e85000700010580b008408200700034081003024f2007
  | 7, 0, 5 => 0x34080b0a84012007002081e0108018121470001102010801882007001bc1a040d8040c0070683c160108024001e800034081b3f8041200700034080b1a840124d70001002100491882007002000801080181200700010162f080248200700034fa7f178401200700034085a03024440070009c0801081701241700034087e00840120070009c1a0432004200670014c08170801812167
  | 7, 0, 6 => 0x34080b0084000747002081e1508018120070003402104182450007000340801030251600700034161d008405000700034088a448181200700034023b0801812007002201a04008400c0070021c1a04008400c0070014c081d008400c1670003408860580420007002141a04008400c0070003416012704012007002104e0d020040c0970003408012da0c1200700034081b058d412007
  | 7, 0, 7 => 0x34080b00840f4007002481a0400840120070009c1a04008400c917000340889080181200700034081003025200070003416100488850007000049c100302482007001bc4e0d008400c2870009c1a040d8740206700034080b008411e00700034028e08018121e70014c0810030244416700010168d008401200700034088c0a8181200700034081b00818ec00700034081c2d81812007
  | 7, 0, 8 => 0x3408983f80420007000400c09110a0820070003408010820cec007000352e01080181200700034088c00818120070009c1a960200420097000340810030252a4d70003408190580420007001dcde0d020040c007000340801082501200700010040108024820070003408010302400937001dc1a0103024500070009c1a040d81812227000740210030a082007001784e040084012417
  | 7, 0, 9 => 0x340801082781200700034081b3101812007000340801080193a00700034080b3a8bc2000700010881d008400c00700034080e0e8040c0070027038100302450007001dc4e0d0207402067000106a0a08018124d7000340801080253600706810220b008401200800034fa0b178401200700034080108019340070003408990100412007000100210030243e0070009c1a04009680c097
  | 7, 0, 10 => 0x100210030254600700034080b128042000700010581905804200070003416012d024500070003408a208018120070003408a1008400c007002081e1b0081812007000340801081a812007000108810030244400700034080e03024440070003408a04484012007001dc4e0d020181222700034080108018cc00700004144e080181200700034089f008400c00700034081b4481812007
  | 7, 0, 11 => 0x355c0e00818120070003408010801800ad700010161d0084082007002700860008400c007002b002100302556007000340832058042000700034080108019540070001002105497082007000340801080195000700034080b008254e007001bc4e0d0202c0210700034080108298120070003408a5008401200700010020a08018120070009c1a0b00840122870003408010801800a47
  | 7, 0, 12 => 0x3408b3368040c007002c8ee2706810020670003408b1008400c00700034081d0084000187001781a04080244400700034085f008194e007000101610048888200700034080b0084012207000340801082c0120070009c02100302450417000104a010801882007001781a040e8042000700034ae0103024500070001002104182482007068115e01080181200800004b406048a082007
  | 7, 0, 13 => 0x2dc0801080181216700034086d3f80412007000340801080181214700034220b008401200700034da0103024500070009c0844008400c0970009c1a04070040c09700034081b058701200700010040108024001670003408b6008181200700270080b0e04012007000340801080196a00700034081004888001870003408015a01812007001dc080103024820070003408150801812147
  | 7, 0, 14 => 0x3408150801812007068101e01080240018800034085f0d8700c0070004402100302482007068117c010e0400c008000340801030257a007000342e1003024500070003408010818c1200700034081b3a8040c0070009c1abc0200420067002ec1a04008401200700034fa75178400c0070003436010316450007000340801080197400700034081b030257200700035701b0081812007
  | 7, 0, 15 => 0x341e0e008181200700034087f080244400700010ae0103024820070009c1a040084012187000340801083110600700034080b00840b2007000340801080198600700034087f0e8042000700034085b03024440070003408c20d804120070009c080b00840124170003408c10084012007000358025008400c0070001002100490400bf700034081d0096c0c00700034088a0081812007
  | 7, 1, 0 => 0x3408ce0084012187000340810031d844007000340210030259a007001784e0d0206c0209700034080108019980070027008020084012007000100210030259616700034086d05804120070003408010832812007000359210030259000700034080b0084000c770009c1a04290040c097000000819058042000600318bc0d02004200070003408c5008400c007001bc1a040801844007
  | 7, 1, 1 => 0x3408010801800d2700034082612804200070003408d1448400c007068100206048003c0880003408d00081812007000102e1003024820070009c1a040096c0c097000340801082a4b8007001b8081c08018120070003408a000840120070009cce0d020042009700010da0103024820070003402100324450007000340801080199e00700034081b01004120070009c1a040e8400c227
  | 7, 1, 2 => 0x3408d608018120070009c1a04008400c767002081e1003024440070014c02100302450167003541ad4008400c09700034082c010042000700010c80108018820070003422010801812167002081e1d008400c0070003408d300840120070009c1a043c0040c097001dcbc270681002097000440210030240016700034081d448400c00700034082f080248c00700010361c0302400167
  | 7, 1, 3 => 0x21c4e0d02004200670003422010801812007000340860080184400700034081b058244400700034080b008412200700010141003024004d700035b40108018120070001020063d0888200700034081b128040c00700034081b00a0c1200700034081b05874020070003c0210030242c1e7003641a041a8400c09700034880108018121e70003408d80d8040c0070035c1e010801812007
  | 7, 1, 4 => 0x340210033805000700034080108019be007000102e1003024001670009d040f008400c0970003408010801800de70003402102e02450007068101e1b0580412008000101410030244400700034086d058bc120070003416dd008401200700034085f0d818440070003408016e01812007000103a01050400c00700034081b03025b600700034080b00968120070003408010802400bf7
  | 7, 1, 5 => 0x34080103394000870009c1a04300042006700034081d008408c007000100210033908200700034080b0e8bc200070009c1a040d82c02097068101c01030240016800034080108025c60070009c080108018f44170001002100338882007068045e10030242c1e80003408010802400e1700034221b00818120070014c080b008401216700034085d008400c0070003466210084012007
  | 7, 1, 6 => 0x345e1003025d8007000340206048a00008700010021003025d6ea700034081d0a8400c0070009c0801050400c0970001038100302400e970003408350084012187000340210048a00018700034081d1a8400c4d70009c1a042f86c020670003408100302444147003a01a04008400c00700035ce0b00840121e700035cc2f08018120070002c0210048a08200700034081d008400c147
  | 7, 1, 7 => 0x3cc1a04790400c0970001002107882482007000002201080181216600034081b0b818120070003408f008018120070003408be008400c007000340810030880074700034081003025deee70009c1a045880420067000343a100308850007000340801080243c187000108889080181200700034fa6d178181200706810360b00824001e800034025a03164500070003408ed008400c747
  | 7, 1, 8 => 0x340210031d850007000340801083e412007000352c04008401200700034080b1b840120070009c1a040a8400c09700034080108019f00070003408f7008400c007003d8081c080181200700034086d0e01812007001bc1a01080185000700034fa1d178400c0070001002100310400f57003d01a0400840120070009c1a0400840124670009c1a04058bc20097000340810031e844007
  | 7, 1, 9 => 0x340901080181200700034081003026000070009c1a7d178400c0970003408ff08018124d70003408010302400fe70003408010801812fd70003408fc008400c00700034081003025f600700034080108019c4007000341e010801812147001bc4e0d020400c2270009c1a1003024442870003408010802400fa70003c021003024001470009c1a04008400c7470009c1a1d008400c287
  | 7, 1, 10 => 0x3c0210030260e007000340801830400c097000340905008400c007004101a04008400c097000340903008400c00700034080108019c0007000340857320040c00700208021003024980070003409030a8400c0070003402100302604007
  | 8, 0, 0 => 0x34080f0e80420060040361604078042006048024009c02004381003024010000681002100302614008000001a040096c0c090038001a010801812288480200004008400c09111040100006810021003025b6008000340801050400c09004002100d0202c02100480200000068103a100308800e0006810360103024820080027008010801812410040001a04058042009110020000d0206c0206048a00100006810021003025d6008
  | 8, 0, 1 => 0x1b81a04008400c09004000002706810200604889c000d0206c022f03024010000003436010302450007000340801790400c090040001a041a8400c09001360000013834081d008400ce0000034080108018ec00700035ce040d8040c090040001a04008400c09000520000d0203c200604888010001394c1a04008400c09800208080f008400c09004000006f06810021003001c000d0206c021c030240100000034087f0084012007
  | 8, 0, 2 => 0x4381a04008400c09004000000d02224200604801c000d0200420062c8a00100013834080f008400c09800034080108018120086c001aa27068100210030260000d0206c020604a9c010005b83408010801812008002081a010801812280040001ac9008400c09140020000d020d42006048880100006810360103024001680009c1b0c02004200604c0001a040e8d40210030020005e138340801080240100006810021003025de008
  | 8, 0, 3 => 0x34090f008400c090040004e0d020d4021003026000000206c02060490400e000681002100302400ee80009c1a010801812280040340837008400c090005a4000d0215c021c0302401000000340860008400c00700034fa040d8040c09004000000d0206c160104801c00000200420063d10400e0006810200604888001e80003408010b8400c09004000008207804200604801c000d020740210030003d00006810382f0801812008
  | 8, 0, 4 => 0x1a043a80420060038001a0408018122214002000f3068100210030240100013834080108018121e80003408010820c120026c0001a04008400c09838020009c0681036010302401000068103a01080185000800034087b008400c09004000000400828200604801c000d0202c0401080240100041034080b008401200800034081d300042006004000000d0217c360103001c006f138340801080180100006810360103024004d8
  | 8, 0, 5 => 0x34081c080181222004000a60d008400c09140020000d02004200604801d300006810c8010e0400c0080009c1a040580420090040001a040e804381003002000000681002100302428e0006810da011781812008000001a04008401246003800000d0202c5e1004801c009c06810381003024010000681002ff0801812008004441a04008400c09004000560d0206c0206048020000d020062010030240100006810381003024004d8
  | 8, 0, 6 => 0x1a04010042009003800000d0e804200614001c00002f09c1a040084012e0009034080108018120080003408ce0580420090040001a047300420060480200027068100210030245100006b9c08100302444008003641a04008400c090040001a04008400c09848020000d020400c091136c0100006810025a0302450008000001a040a8400c090038001a0f008400c090007a00000068106a10030249ae0006b9c081d008400c008
  | 8, 0, 7 => 0x2081a040a8400c090040001a04088042006048020000d078042006048a00100000034fa2f08018120070009c1a0400870200604c001ec0d02004200604802000820681002100302429000068103a0108018007480003402100302450c8004000000d0200420063d001c000d02004200604bb0010000200420060490400ea8000001a100302444280038001a550200420060480201a0407804381003024012000003408010801800747
  | 8, 0, 8 => 0x34081d008400c0026c000007706810020604801c1a04008702006048003d200069f40810030244400800034081b890040c09004000000d0202c200911001c00003789c1a04008400ce000681192010801812008000004e0d008400c091438001ac0020740210030020000d3e8103a01080180100000034025a0302450007000001a040587402100038001a04008400c092600200053020042006049040100006810200604bbc44008
  | 8, 0, 9 => 0x14c08010801812000b4002260d0200420060480201a04008400c09000583d20013834fa04008400c098000004e0d0202c021004b8001a04080181222003ba000e7021100210030240100d0203c021003024004d9000001a11008400c090038340801178400c090007a4000d008400c09140003d000068103a01080184400800034080f0580420090040004e0d02005e410030260000d020400c09110009b000068d402100302450008
  | 8, 0, 10 => 0x361604008400c09004001e6270681002100302601a04008400c09000789b200068103601030240008800034080108018129500400008010801812410007a0000d008bc2006048003d0000681002100302401158004501a010801812280040004e0d0200420060488a0000d008400c09141040100000034086d00818120070014c1a04008400c090b40004e0d020042006049360000d0202c6a0108024010000681002100302400ea8
  | 8, 0, 11 => 0x2081a04080181222004000000d02004b40604801c0082068103a010801801000068103a010801922008000340210030262e280040001a0476874021003002001160681002100302401000000340801080192200700034022f0801812280040001b0c020042006048020000d020042006049f001000068100210030259000800034aa04080181222004000a60d0206c0206048020000d008702006048a001000020d4020a0801812008
  | 8, 0, 12 => 0x1a040084012000c38001a04008400c76001360000d560100210030240100013a081a04008400c098002701a010801812280040004e0d020400c09110020000d020042a100302401000068106a0108018124d800034021003024500026c0001a040580420090005a00027068103a010801801000000042006048a08200700000a604008400c090b38001ae7022242006048020000d020042006048583d06e06810022f0801812009
  | 9, 0, 0 => 0x681002100302450008068106a0108018120080009c1a04008400c097068101e010801812008000340810030244400700034081d008400c00713834080108018120084103408010801812008068100210030244400806810021003024004d8069f40801080181200800034080b00840120070681002100302400168000340210030245000706b9c0801080181200806810021c0801812008
  | 10, 0, 0 => 0x3408010801812007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff8000000003ff37ffff000000000fc1e1e1e7e1e3c3c3fc3c33fff800fffffc00000000000001e003ff8000007fff00000fffff0ff8003fc03f3ff37ffff7f8078000000000001e1e3ffffc00000000000ffff000001fffe1fffe1ffffffffffff80000000000000
  | 0, 1 => 0xf000000000003fff80000000000000000000001fe0000003ffffffff800000000ffffffffe0000000038e0000007fe600000fffff0001f83ffffcfc3c7ffffffffe7fff0000000000003fffc00000038e71ccccccacccd99995999941f80007ffffe00000000000000
  | 0, 2 => 0x3fffc000007fff8000007fff000000000000000000000000000000000000001fffe1fffe1ffffff800000000000000000000000000000003f3f78787800000000fffffffffffffffffffffffc007ff000000fffe00000000001f80007f807e7f80ff00cff00f
  | 0, 3 => 0x1ffffffffc0007ffffffffff800ffe0000000000000000000038e71cffffcacccdffff5ffff40000000000000000ffff0000000fc0003fffff3fc07fffe7ffff8000fc1e1e1e7e1e3fffffc3c3038e000000000fcfdffffe000000003f07ffff980000000000000
  | 0, 4 => 0x3fffffffffffff8000ff9e1e1e7f9fbc3c3fffff800071c000000cccc00001ffff41ff38e7fffff00000000000000fffe00c3c3c300c08787800000ffffffe0001fffffc0003c0003c0007e0000000f0f000001ffff9e003fffffff980000000000000
  | 0, 5 => 0x7fff80000ff9e1e1e7f9fbc3c3ff3f3bc00000000000ffffffffe000001c73fe7ffffdfe7efffffffffefffe003fffff3fffffffffffff87e0001fffff9fe03ffff0000000007ff0000ff0001fffe00001e1ffc007fffff8000fffff00000
  | 0, 6 => 0xfffe003fffc000007fff87fff87800ffe0000000003ffffc00003ffffffffffff0001fffe1fffe01ff0007f807e7ffffffffff00ff001fffffffcffffffffffffff8000ff8000001f9f800003ffff80007fcf0f0f3fcfde1e1ff9f9c1ffc007f807e7fe6fffffff00f
  | 0, 7 => 0x1fffffffffffffffff800000000ff9e1e1e7ffffc3c3fffffffff8e3ffffff0033ffffe000000003fe787879fffef0f0fffffff001ffc00000000000000000000000ff9e1e1e600000000000003ffffff0000ff0001fffe1fffe01ff0007f807e7ffefffffff00f
  | 0, 8 => 0xf001ffc0000000007fff8000007fff03e0000181e1c000000000fc00000fffffffffe0000000001fffc000000007fff00000000000fc0003fc03f3ff37f8067f8078000fffe1e1e7f9fbc3c3fffffc0007ffffffff000000001ffffe1fffff8000000000ffffffffff
  | 0, 9 => 0x1c7000000333300000666657800ffe000000000000003fffc0000000ffff00000000000000001fffffffffff8000ffffffffff0000003fffffffffffffffffff8000001fffe01fffc0003c0003ffff800000000ff01ffff8000001ff0007f807e7f80ff00cff00f
  | 0, 10 => 0xfc0003fc03f3fc07fffe7f807ffff000000000000000003fffc3ffffff0000fffffe0001ffffffe003ff8000007fff000000000ffffffffffffffffffffff8000007e0001fe01f9fe03ffff3ffffc3ff800000000cccdffffe00001e003ffffff807fffffff00000f
  | 0, 11 => 0xff9c73fffffbff37ffff7ffff8000fc1e1e1e7fffffffffffffc00071c000000fffe00001ffffe0003fffffffff878f0f0ffffff0fc0003fffff3fc07f8067f80787ff001fffffffe03ffffffc03c3fff1cffffffcccdfffff99995e07fff807f81807f00ff300000
  | 0, 12 => 0x1f83c3c3cffffffffff8786071ce39ffff95999b3332bfffe83ff800ffffffff01fffffffffe1c738e6666656666ffffacccca0001f83ffffcfc3c7fffff87860000ffffffffe0003fffc3ffffffff800000000ffffffffe000001c70000000006666ffffa00000
  | 0, 13 => 0xe39c7333332bfffffffffffffffff000000001ffffffffffffc03f0000ff00fcff01fe019ffffffffc000000006666ffffa000000fc0003fffff3fc07fffe7f8078000fffe1e1e7e1e3c3c3fffffc000000000000000000001fffe00003f0787879f878f0f0ffffff
  | 0, 14 => 0xfc0003fc03f3fffffffffffff871ce39ffff95999b3332b3332838e71ccccccacccd99995ffff41c738e7fffe5000000000000000ffe003fffffffc07f8067f807ffffffffffffe0000000000000038e7fcfffffbcccd99995999941c738e6666657fe6ccccafffff
  | 0, 15 => 0x1f83c3c3cfc3c78787ffffe0000fc1ffffe7e1e000003ffff3c007ffffff00fffffffe1ffffffffffffffffffffffffff0000fffffffffffffffff8000000000071cfffffffff999b3332bfffffffffff0000ffffffffffe0001e0000000000007fff00000fffff
  | 1, 0 => 0xe39c73ffff2bfffffffffffff871ce39999995f9fbfffff3332838e71ccccccafffffffff999941f80007ffffe7fffffffffffff0001f83ffffcfc3c78787f87867fffffe000001fffffffffffffc38e7ffffffffcccdffff5ffffffffc000000007fffffff000000
  | 1, 1 => 0xf1c600c0000100c08000000000ffffffffffffe000000003fffc3fff800000000f0f1ffffe000001f80007f807e7f80ffffcfffffffffffffffffc03ffffff8000007e0001fffff9fe03fc033ffffc000000ffff00000000001fffe01c73ffffffffffffffffffffff
  | 1, 2 => 0xf001ffc000003fff800007ffff8000fc1e1e1e7ffffc3c3fffffc000000000000fffe0001e0001e0003f07ffff9f878f0f0fffffcf03fffc00000c00000000000000000fc1ffffe7ffffffffffffffc718e300003533320000a0000bffffffffffffffff0000f0000f
  | 1, 3 => 0xfffc73ffffff3337ffffffffd0000fc1e1e1e7e1e3fffffc3c33c718e300003533326666a6666bfffc007fff807ffffffffffff0fffe07c3c3c303c3878780000187fffffffffff999bfffffffffc3f0000ff00fcfff1ffffffe01e1c73fe7e7e7dfe7efcfcfffffe
  | 1, 4 => 0xf03fffc00000c03f80001800000000fc1e1e1e7e1e3c3c3fc3c300007fffffffff0f1fffffffffe1fff8e7fffff800000000000000001ffffffffc000000007ffff8000001fffffe0003fffc3fffc038e71cffffcacccdffff5999940003f07ffff9f878f0f0fffffc
  | 1, 5 => 0xf000003fffc03fff80000000007fe0ffffffff9ffffffff3ffffc00071c00000000000000000001e003ffffffffffff00000fffff0001ffc000000000000007ffff871ce39999995ffff3333f3333c38e7fffffffffcfdf9f9ffffffe38fffffffff999900005fffff
  | 1, 6 => 0xffffffc000003ffffffff8000007e0000000001fe03ffff3fffffc718e333333533326666a0000a0000000000007f8000000ff00f0ff9c73ff33fbff37fe677ffff87fce39ff99fdfffffffffffffc38e71ccccccacccdffff5ffff40003fff8787ff878f0f0ff0f0f
  | 1, 7 => 0x1ffffffffc00000000000000000e380000019998000033332bc0ffff00000300fe01fe601fe01c738e6666657fffccccafffff0001ffffffffffffffffffffff871c000000001999b3332800003fffffffffffffffe0001ffffffe000000000007fff00000fffff
  | 1, 8 => 0xe39ff3ffffec0000000000000071cff9f9f9f7fffffffffffffc38e71c000000cccdffff5ffff41c73fe7ffffdfe7efcfcffcfce0e39c7333332b33366665666650000fc1e1e1e7ffe3c3c3fffffc0007e0fffff3f0f1ffffe00001fc73ffffffe57fffffffafffff
  | 1, 9 => 0xfffc733333ff33366667e66657ffffffffffffe1e3fffffffff03ff800ffffff0001fffe0000001c738e6666656666fffffcccca0000000000000000000007ffff8000fc1e1e1e7ffffc3c3fc3c3c3ff800ffffff0001ffffffffe00000007fff800000ffff000000
  | 1, 10 => 0xffffffc000003fff800007ffff8000001fffe0000000000000003c007ff000000fffffffffffffe0000000000007fff00000fffff0000000000003c3c7878780000071ce399999940000000000000038e71cffffcacccd99995ffff41f80007f807e7f80ff00cff00f
  | 1, 11 => 0xf00038c000000ccc8000000002f8e31c600006a00000000000003c007ff000000f0f000001ffff81f80007fffffff80ff00cff00ffffe000000003fff80007800007800ffe000001fffc0003ffffffffffff0000fffffffffffffffe1ff38e6666657fe6ffffecccca
  | 1, 12 => 0xffffffffffffffff800007fffff800ffffffe000003fffc3fffc03fe71cfffffecccd99995999940003ff800000666600000ffffffffe0000000003c38000000000071cfff999995999b3332bffffc0007e0f0f0f3000000000000001fff8e7fffffe666ccccacccca
  | 1, 13 => 0xffffffffffffffff8000780007ffffffe0001fe00000000000003ffffffffffffcccdffff5ffff41ffc0000007f80000000f00000ffffffffffffc000000007ffff8000ffffffffe00000000000003fff800ffff0000000000000001e38c7180001affffffffffffff
  | 1, 14 => 0xe39c73ffff2b3337fffd000007fff001fffe01ffffffffc0000038e7ffffffff00000000000001fffc0f8000067fffffffffffff0000003fffc03fffffffffffff80000000000000003fffc3fffc00007fffffffff0f1e1e1fe1e180000007fff800000fffffffff0
  | 1, 15 => 0xffffffffffffc0007fff800000000000000000000000000000003ffffffffff00000000000000001c738e6666656666ccccaccccaffffffc0003fffff80000000078000fc1e1e1e6000000000000000007e0f0f0f3f0f1e1e1fe1e181c738e7fffffe666ccccacccca
  | 2, 0 => 0x3fffffc00000000000007fffffffffffe00000000000000000000000000cccc00000000000000000000007fffffffffffff0e39c7333332b3337fffd7fffd07ff001ffffffffffffffc0003c000000ffff000001fffe1fffe1ffffff8000007fff0000f0000f
  | 2, 1 => 0xf000000000003fff800007fff87fff000000001fffffffffffffc000000000000000000000000000000000000007ffffffff00000f000003fffc03fffffff87fff800000000000000003ffffc000003ff8000000000001ffffe00001fffff07ffff9fffffffffffffc
  | 2, 2 => 0xffffffffffffc0007ffff800007ffffffffffffffffffffffffffc0000000000000000000000001fffc007ffffffffffffff00000ffffffffffc03fffffffffffff87e0000000001fe03ffff000003ffffffffffffffffffffffffe000000000000000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdffd042aaaa8bff7fffff2aaa81125fc1e1e1e7e1e3c3c3fc3c33ffffffffffffaaa95555f5555ff243ffaaaaae7fff55550fffffdffd4d7feabfbff7fffff7faafd36f901555547ebefffffd5554212524affff005557fffe1fffe1ffffffffffffd554aaaafaaaaf
  | 0, 1 => 0xf921240000003fffaaaa82aaa864806deaaaab9fead55543ffffffffc90aaaaa3ffffffffeaaaa1b243bfaaaaae7fef55550fffffa6dffabffffcfd7dfffffffffe7fff921555547ffffffffd5554078e71ccccccacccd99995999959fa9b7fffffe5500aaaacaaaaf
  | 0, 2 => 0x849492bfffc01555ffff87fff87fff9215555475552aaabc0000212524affff005557fffe1fffe1ffffffffffffd554aaaafaaaafba6b24282828ff7ffafafaaaa800006deaaaab8aaad55543fffffe487ff55555cfffeaaaa1ffffe9f8092ff807e7f80ff00cff00f
  | 0, 3 => 0xdbd5555700000000055557fc90ffeaaaab9555000002aaabe7af75effffcadddfffff5ffff50928005555002aabffff055550cfd4dbffffff3fd5ffffe7ffffd36ffc1f5f5e7ebeffffffd7d72fbfc90aaaaa3fdffffffeaaaa14dbff57ffff9d050aaaafaaaac
  | 0, 4 => 0x1555aaaa82aaa85d35ffdebebf7fbffd7d7fffffa60875e555548dddeaaaa1ffff5bffbbfffffff5544aaaaeaaaaf45940042828100800505000000bdb5b6a0001ff55500003c0003e8007ea555550f5f6aaaa1ffff9ffffffffffffd554aaaafaaaaf
  | 0, 5 => 0x8000929555401555aaaa87fff85d35ff9e9e9f7fbffd7d7ff7f7bfffc90aaaaa3ffffffffeaaaa17dffff7ffffdfefffffffffffeffffffffffffffffffffffffffe7ea6dffffff9feafffff3ffffe125125aaaa5c5557fffe0aaabe0dbc005555518000aaaaf00000
  | 0, 6 => 0xffffb6bfffe8fffffffffffff87c90ffeaaaab9555000002aaabffffffffffffffffffffffffffebff29affc47f7fefffddeff55fffffffffffffffffffffffffffdc10ffcaaaab1fbfd55543ffffae9affef5f5fbfcfde9e9ffdfdcbffe9affd57fffe6ffeefff44f
  | 0, 7 => 0xdbd555571555aaaa87ffff9d35ff9e9e9f7fbffd7d7ff7f789b7880aaaaa300215555e00001f6d7fffafafffffff5f5fffffff921ffd555573fffaaaa87ffffdd35ffdebebf751528283eaaab9edadb50000fffffeaaabeaaabffffedaffd57ffffffffffff55f
  | 0, 8 => 0xfdb5ffffffd73fffffff87ffffac9002a0000181410000000000fe48490000000fffeaaaa0aaaa1fffe48555551fffffffff55550dfe14d7fc03f3ff7ffaae7faaf9d35fffebebfff9fbd3d3ffbfbc00036f55555c0000000015555e0dbdb7ffffff8000aaaafaaaaf
  | 0, 9 => 0xd921dfd555573bb32222077777fc90ffeaaaab9fffd55543ffffe12524affff00000155541555400dbdb7ffffff8000aaaafaaaaf0000000000001555aaaa82aaa8424a495fffe000002aaa82aaa83fffc90aaaaa3ffffffffeaaaa1bffa9affd57f7fc4ffaaeff00f
  | 0, 10 => 0xcfd4497feabf3fd5ffffe7faafffffdb5ffff47ffffffffffffc3edafff5555fffffeaaabfffffef242da80002e5554000000000fffffffffffffffffffffffffffa7e024bfe01f9feaffd573fd57c7bfc10aaaaa3cccddddde88880fb6adad5552e5554aaaa00000f
  | 0, 11 => 0xdffddfffffffbff7fffff7ffff9125fc1e1e1e7ebefd7d7fd7d7060871c444448dddeaaaa1bbbb44497f7fafafff878f0f0ffafafcfd4dbffffff3fc07fd567fd57a7ef24bff55fffe03feabffc03c7bff1ceeeeebcccdddddf99994607e48005501805400aa300000
  | 0, 12 => 0x224bf83c3c3cfd7dfafaffafae0f1cebdbbbb95999b3332bbbbab3f7b6fffffffff57ffffffffff3d7b8e7777656eefffffadddda26dff83ebebcfc3c7d7d7f8786424a6dffffeb8aaaffffc3ffffffffc90aaaaa3ffffffffeaaaa13d7a085555416eefffffa55550
  | 0, 13 => 0x1e39c7333332b777eeeed6eeed7fffdb5ffff47ffffffffffffc33f036fff55fcff57feab9ffffffffe48555551fffffffff555504fd4497feabf3fc07fd567f8079125fdfebebffe1e3c3c3febebe12524affff005557fffe1fffe04497f0787879f878f0f0ff0f0c
  | 0, 14 => 0x4fc0497fc03f3fd5ffaae7faafcf5eebdffff95999bbbbabbbbaa78e75eddddcadddfbbbb5ffff53d7baf7fffe54444aaaaaaaaaa4fde497feabfffc07fd57ff807fffffffffffff5552aaabeaaabefbfffefffffbecedddddfdddddbe73bfeeeeef7fefddddafffff
  | 0, 15 => 0xa24bfabd7d7cfd7dfafafffffe536ffd5ffffe7ebeffffffffff3f6d7ffffff5cfffffffe1ffffefffedad5557fd554aaaaf0000fffffffffffffffffffffffffff8f1ceffbbbbbd999b3332bbbbbdedadb50000ffaaa80001e0001e920092aa802e7fab55550ff55f
  | 1, 0 => 0x9ebdd7bffff2b777ffffd7fffd5f7ff39ddddd7fbfffffff7776878e71ccccccadddfbbbb5bbbb59fa9b7fffffe7fabffffcfffffa6dffabffffcfc3c7d7d7fd7d67fffffffffffffffffffffffffe7af77fffffdedddfffff5ffffffffe48555551fffffffff55550
  | 1, 1 => 0x41000040000100800000000000ffffffffffffffffffffffffffffffc90aaaaa3ffffffffeaaaa19fa9b7fffffe7fabffffcfffff36ff242aaaa8c02a555578000067ea6dffffff9feafffff3ffffe12524affff005557fffe1fffe03c73bfeeeeef6eefddddafffff
  | 1, 2 => 0xfdb5ffffffd73fffffff87ffff9125fc1e1e1e7ebefd7d7fd7d70000000000000000000000000004497f57afaf9f878f0f0ffafac302b24000000c02a0000180000536ffd5ffffe7ebeffffffffff18508a100003522200000a0000af6d6da80007fd5540000f0000f
  | 1, 3 => 0x9effd7bffffaf777fffffffffd1125fc1e1e1e7e1e3c3c3fc3c318508a100003533322222a2222bffff6d7fffd1fffffffffffff05db405428283028205050000018f7feffffffff999bbbbbfbbbbfbf7da5ffaafffff7ffffffeabf7cf7ff7efefdfefffdfdfffffe
  | 1, 4 => 0x302b24000000c02a0000180000536ffc1f5f5e7e1e3ebebfc3c329b7feffffffff5f7fffffffffe3dff8e777775c444aaaaf8888a0000dbd5555700000000055557c24a495fffe00aaaffffc3fffc27af75effffcadddfffff5ffff54dbff57ffff9fafbfffffffffc
  | 1, 5 => 0xfdb5b6bfffc03fffffff87fff87ffaffffffff9ffffffff3ffffe60875e55554888880000155555f243ffaaaaae7fff55550fffff0000dbd55557000000000555578f1ce39999995999b3332b33328f9effffdfdfffcfdf9f9ffdfdec285f7aaaabe911000005aaaaf
  | 1, 6 => 0xffffffffffffffffffffffffffe7ea6dffffff9feafffff3ffffd8718a122223522204444a0000b9201b7aaaaae7f8055000ffaafdff9dffff77fbff7ffeef7ffffaffce7bff99fdffbfff77bff77c78e71ccccccadddfbbbb5bbbb44497f2f8787ff878f0f0ff0f0f
  | 1, 7 => 0x224bfbfd7d7fe82850507d5557cc10e38888891bbbd5554377768c0ac9000000300fe00aa600aa03c738e6666656eefddddadddda224bfbfd7d7ffd7dfafaffffffcf5e821555505999bbbba911101edafff5555ffaaa80001f5555ff243ffaaaaae7fff55550fffff
  | 1, 8 => 0xbeffffbffffeea2a55557d55571f3dff9f9f9f7fbfff7f7ff7f7a7af75effffcadddfffff5ffff57dffff7ffffdfe7efefeffefee9ebdc73bbbb2b333777756666575a5fdfebebffffefd7d7fffffe9b7feafffff3f5f7fffffffff9ff7bffffffef7fffffffafffff
  | 1, 9 => 0x1e7bc733333af33366667e66657fffffffffffffffffffffffffc1b7800aaaaa300015555e000003c738e6666656666ccccacccca000000000000000000000000001125fc1e1e1e7e1e3c3c3fc3c321b7a4affffa35557ffffffffe00928005555000000aaaa000000
  | 1, 10 => 0xffffffffffffffffffffffffffc24a495fffe00aaaffffc3fffc3e487ff55555cfffeaaaa1ffffe0000000000002aab5555055550a24b20282828fd7dfafafaaaa84f5ee39dddd951112aaaaa2222a7af75effffcadddfffff5ffff59f8092ff807e7fabff55cff55f
  | 1, 11 => 0x61002840000508880000000002b0a114200006a44400001400017e487ff55555cfffeaaaa1ffffe9f8092ff807e7f80ff00cff00f7b6b24000028eaaa00007800007c90ffeaaaab9fffd55543ffffdedadb50000fffffeaaabeaaabfbffb8e7777757fefffffedddda
  | 1, 12 => 0xfffffffffffffffffffffffffffedaffffffeb9fffffffc3fffff7ff77ffffffeeecdddddddddde3043bfaaaaae666644440eeeef592004000000028200000000000f1ceffbbbbbd999b3332bbbbbe9b7fe0fafaf3a0a15555f414183dff8e777775e666eeeefcccca
  | 1, 13 => 0xffffffffffffeaaa55557d5557bdb5b6a0001ff55500003c0003ffffffffffffffffffffffffffe04940000005180000000f00000ffffffffffffeaaa55557d555780006deaaaab8000000002aaabffffedaffffa3aaa95555f55540c2845080001abbbb5555555555
  | 1, 14 => 0x9ebdd7bffff2b777ffffd7fffd7fffdb5ffff47ffffffffffffc078e77fddddde8889111155555eb2400a8000062faf5555055553849492bfffc01555ffff87fff80000000000000aaad5554155540892feff5f5fff0f1e1e1ff5f5f0929257fff802aabffff0ffff0
  | 1, 15 => 0xffffffffffffffffffffffffffe4806deaaaab9540000002aaabfffffffffffffaaa95555f5555f3c738e6666656eefddddadddda7b6b6d40003feaaa0000780007d125fd5ebebe741428283eaaab2892feaf5f5f3f0f1e1e1ff5f583c738e6666656666ccccacccca
  | 2, 0 => 0x7fffffffffffffffffffffffffe608410000000dddeaaaa0aaaa00000000000002aab55550555509ebdd7bffff2b777ffffd7fffd036f0015555460002aaabc0000212524affff005557fffe1fffe0f6d6da80007fd5540000f0000f
  | 2, 1 => 0xf921b69555403fffaaaa87fff87fff921555547ffffffffd5554200024a555500000000001555400000000000002aab5555055550fdb5b6bfffc03fffffff87fff80000000000000000000000000001b7800aaaaa300015555e00001fffffd7ffff9fffffffffffffc
  | 2, 2 => 0xffffffffffffeaaa55557d5557fffffffffffffffffffffffffffe48490000000aaa80000000001fffe48555551fffffffff55550ffffffffffffffffffffffffffe7ea001555541feafffff155543ffffffffffffffffffffffffff0000000000002aab5555055550
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 280 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 280 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 280 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 280 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 73
  | 7 => 592
  | 8 => 353
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc417708056077092
  | 6, 0 => 0x8c985273845845d782e3e516805a86237f54d1e87e929d467d8c792d7bde8505799b9cfb6f1c74b16a01ee9269e2f8be6947d5d3672605176639121b65b0c13e65129c22623697af60cce5f65c20fbd05960bc745861a1a0564823eb5212f7b34f4d01084ea771444d9787324abc29ab46d9b8fa44e18ba640c1e8a33cc953333b96a0e83651b677347aa6c62ee7136f2c686675280315b124d2b392249081b4232f8d6f21fe232b219e45381fb82d731f8dc9211f62e1ca1a7343021a17f57211cc76e711b8ec1911449c5c0fe430d20f16fb550ec867210bf587a309d210e4099d46b00995880a0989cf91075a15f8047c4d1001e21a6a0190ece20072688c
  | 6, 1 => 0xf74b0d6ae34217c4df3b56d8d27cb8bec67986cac5f6d30ab2536edaaf7b57d19d32eb25
  | 7, 0 => 0xe150fb00d8014360d12cdb50c5044100c33e2950be626c50ba052fb0af6d4f80aea28e30ae507220ad0f4b90ac65b250a91bd830a74d4000a5779500a106d0709e815d909928d3a0983a9890975d7d208ff05a508b4d95c0894db8b087bc6d5087b508f0875671707b3f6a50777873807689f9506f1647006eb86ba06d3820c06931115067b72fa0648ba3e05e56fe5053f77e7053e7cd40531292b052e828404f27c6e04c9fb7104b784ae047e33be045ad59203ac647f039d8bc80352193f034829b802f1115b02d6b5970285c8da027c34d501dd0ad401d9bbc601cb171101c7c30c019dd0ce016eee090151c7990150beaa008cadbf007101a00061db5b
  | 7, 1 => 0x1ffdbfd21fc2bd621f0ebbb21e40eba91db97ebd1d6a60901c67affa1c4848351c355ec21c1b4f211b1bdf051af41d9e1ae84c021ab4251f1a82b8fc1a7d1fc819edad7f19690a7c1931313f190d62d619011df918f85fc1188bb06218780cfb1841cfef181c0ca31819e0b4179f56e017756428175f864b16672ff016658c1a1665007f165248d9163044fe161f05b615c963171579778d152ade5f1525436f1515ef101503384f14f09fbe14a27132143cdd4213db80c413cca60e137d159a13675ed813525e1413486a51130fd46b12344f22120d0f3e11d316a8111cee1b1100ace410d63e7810c2f50510820ec20ffd77280f602c090e9bf3170e6fa2b5
  | 7, 2 => 0x2fab20bf2f4f3ae72f3605002f3496002ea2529b2e30869a2e2d98992e08965c2d7556fd2d3aff422cc663a72bbd11232b7899f42b6ded562b33cd122b0f830c2b03ffa72ac8d3692a71b0ff2a6230c029f8957f29b9032429aa786a2931c0292930187f289969d0283e128927e6ad5c27c49a3a278b7ca52773b8db2772c464272ca48627240e7a26cf67d3261946f32604191425c8bcd825b09a14253bc92c251ff9a024fefc2623daaaca23c3d3e623bd7fd6238c1e28236e2908236221852346bf04233bb58922fa8dcb226f8be6222cbc9922272db321f97daf21aab8b82182218f21811b9d20d7c66920cc784520ae554020917237208cfc25204a2fe5
  | 7, 3 => 0x3fce115d3f4384b93f2e5e1d3ebb25ae3eb9fe2e3e7ea2cb3d6d39193d55e40b3d55953f3d53b7463d536e2e3d3953f53cf23fa03c5936f63bc53a363bbfd1513b8dcaae3b1006e93b0164463af99c2c3abf5c353a24e7783a15bdcf39fd135939c3ebeb399a680e398ac8683927368d390150a33861ef55383e24a837ed4d1737a9b3b836cb34ab36c2c61036a54b3236823e553652973f3649fda23582d56734f5a8ff34ee810e34b1ebf2347ab70e3434f57e33e68d3533c7430733a2557d336bcf1032b0d2f1327dfa05326fd12e325fc724323d584731ac721c31aa24b631932a8630fdd95130cc821c3084f21b30672346304688583023a0502fc5d49a
  | 7, 4 => 0x539ee27653877f1853489516533f520a5339be9452f5349d529eb81252936dfc5283bea7517586c7512a4ed850447e7d4fce385c4fc893494f8217a04f52bb704f1c089c4e6491014e278a6f4e0ac3704df930024dd2f6ac4d2a12b84d00fea84cd089404c83a5fa4c7768cb4b94d3bc4b4b224f4b1ddb444b01ae4b4af7ca634add0e754ad4bf8d4acc86bd4a9af9fc4a77870c4a4c441249880388494dc8ea491384b748f03d5147b8accd469ebda74634331746250cd245d98c7f4598f8e74524d30e44f1bd3d44c5664a44bd6d93445e0ad843f26a5243bbe51b43865724428bfec1426691544207394041f812fb4182dde2415271ed40bc82d53fd7371e
  | 7, 5 => 0x6b34f9f16ac05b686a77f32168da98a768c920746889e0736822d4a96810f87c67bc2ba967ba188f679e9220679932746730136c669225b266796d71662ab787657ff8ca63e0daa3632f3cb5630a18df62f7163562efadd26285beb26236c44d61e7721761cd841f612176f46105ed176101f15c60c749656036b9165fc3ccf35f4ccf1d5e9a62205e240f755e21f32a5e0501665dfd2e695de5ef405ddd122b5d89450c5d378f395cbea7345cb2fe005c19f3645c09febe5beaa7ec5bb5aa935b21f82e5abed7735abda2825a3f1ea5595a8fb5588f44ed58572761574878fc56ef789f56996fef5506e3675422d80d5410516753fe502253f4d42853c3432c
  | 7, 6 => 0x82a48f0e823aeeab821ac346818950bd813e4678812d36fe80b062338096d1e380685adb80564e057fd1139b7fa386e27f34ac6f7f0d5c5f7e7520ea7dfe23147de86fc37d31c4957cd4847c7caee35a7c7c8b577befcc4f7b3c6fc47b19ce8c7ab94d377a43d354799058d578cfeaa478c5d11c78bfb359776d562d76963864768628ac75890611751f57d874bd732a743ee0ce73a2ad4573405c5672f1848772cd888872395a887220a247720bcf6a71f0a60171d1ec5d71c9719671b5cf03719899b9717cb6c0708c04e0704a126c6f9882be6e3170506e295eb96e1c139a6d5cf94d6cec92016ce793366c5f0b096c55282c6c0ef7276b828e3b6b35032c
  | 7, 7 => 0xa44f2b4aa3619718a3120dc9a2d4b0bba2af6169a299a634a294f7bea23591f7a03607f49f8d98769e8267929e28e6169d1eedb49cfce74e9ce0d80f9b78c7539b56ddee9b08f7629a76712c9a3a2cdd9a383f6a991a769d98e38b8d97e5a8c2979656a296dbb838966c1a7095aa9881958aec58946084ed92ce3a7a92cbdb9a91c827d0919a97cf91519451913aaea09117501e9110daea90bc028e908c724c8fc4254d8f85cc288f43733e8eec82708e9086588e7641ac8e1b7a948d4c72af8d321c798d1964388ccaae4e8bedfa868b4ea12b8a6c67b38a344baf8a09b4da89e3b78289a81592871b3cf5868ac88b8647bd1d859142d484a63bd982ee431e
  | 7, 8 => 0xda720330d8b3a6c1d786c149d723b091d600ba5dd4550fcad3ceed02d3984e2ad066fb3ccf86b67bcf7c1695ce85770acd3d5fe9cca32108cb64243acb48f4f9ca82e4d1ca413250c7e7b523c5d810bac57678aac48290e4c439c78cc39d3cfbbef45337bed35d5dbe0edd4dbd0f724abccb9742bc42ac35bb08f23ebac97c48babe8c3abaae640cb98de3f4b9113bbdb89f86c5b89c9b0fb89a4bd5b874fc83b777c4cfb6c11026b6065c84b50a61c8b4f05d68b34acaf8b2e488ceb083ae49aff3f7a7af39fd97ae322b3fadc0bf04ac2a84c5ac124d99ac11cc84abc3169aaa5056b2a9c70475a98b533fa71f7285a6f2a527a6daaecca6d67604a596f8ba
  | 7, 9 => 0xffdf9f6aff5e4a71fde618fefc5a1117f84907b6f49329d8eb8a2c20e95de944e6e25abfe6d02b6de603d098e4ae3a4adffcea8ddd0403f6db3a502fda925f1d
  | 8, 0 => 0x194af0fa19056fde18d249fc18be3e00182316f117d0b1b8166078f416410bfc15ecdf7b14d87607148bea7d143b447a1398ef5013741cbf1363b45d1344524f12afea60127e08431212504612034bf411aa665d1134d98b11337061100673930ff72b020f3fa5900f0eb80d0e6e27760e5087eb0d35e4690c96cc030c7be21b0c773f860c3965cf0c0d30c80bfe0a830adca4e30abeb7b10ab35a530a7b81a90a6e173a0a4627ff089092cb07db97c8075bdb93072f7f9a069910f8068a022605dedabf040b579703c5ab7203adfa42033360f9030b9f2e030285c302b2e7c002364b0c0207384501dbcf08011ae94c00e34df1009a68d50028e6e600274461
  | 8, 1 => 0x35fd664935a63ddb357b370535758c3a351f28e73415ef49340a2dc333af252d338452c9331bd8e232b0d2f132624d2e321af59831fa58a8316461b030dfb2f8307e3de2306723462f822b562f6adf782ecb0af82e8161812d964cd22d8ab2772d3767d92c07c3d52b7606152adb030f2a03bd0c29cf964b29c14690292cd5a028d33cda286ba29d2770017726bb18582629e4ba25050bbd24582c8423d66c0123a94bd6239cfdf323511c7e22e9472922cbe4a52272cfa32227758f21f21be52148f6822073dbac1fdcceb81f6c42e51f598dcd1ebe6d631e4504de1cf51ab41ceb37d71c726da01c4f9d401bfa5e071aea0a4d1a69146e1a30c29a19cec221
  | 8, 2 => 0x54faa4b6547a381d5398c6f25320374052f4ce4052d9dbb3528778155214412e51e8ca485184b15050fca3b6508cd7fe5024b8534fd860234f47666b4f3dc68f4f18773d4d1f0d0a4c976bcf4ba98a764b8cf7014b1a6c94498803884974c04748f2133348ecdfec48729a874813172c47aa8650479eb2bf477d573b4729fcca465611ed462e36a144bce07c44a1f912443d19be43007ac44273a13c4211196f4210a9cf416d3a76404f1c0b3f2f8ff33f22939f3ef803273db6d5af3d79f0be3d4653de3d421e443ccdfadc3bef7fd43ac0c3fa39b5888338fa1ff638bf936638b598033861ef5538334b8d378e462f375e1d7e375cae6736703f89360b2631
  | 8, 3 => 0x7a915ed17a72d5957a4a86af79d6d6de796de2c7781bbe8877f911f877d546257780824676f5200b769239d875a338447583527674202eff72de8bd972ddcc4d726882b67265fc2771d18b376fe334a96efb5b9c6e1c139a6c53776b6bc50eb06ba5f3e66ab65cf36990f250696c7d4d68f2e2c1687be4eb67c38335679d2e7c6718f764670c27f966e9ba7566a83bea65a07173659bd6d46589e6d0650d018563e0daa362e4a8246256236e623d59bb61c4ca09615cecf960de9ed75f0070025ec4e5225e2929975d9313835d5a6afc5c99a7b05b9c324c5aec5f875abc8ed05a5db14f5a4f1bf4583fe4dd57fb0ff15682191155802c5955432b30551c322b
  | 8, 4 => 0xbb314856b917cd8fb7f3667ab78bf1b0b2eae545b1979858afb0dd90aec60e88ad512624ac03c689a9dcb0daa87d0737a854886da7b45779a5131d6fa3bc95ada2b5914c9fdffdca9d9b0b2d9d1eedb49c35912b9af4a6149a412a4699f3538198a02c33986b230f980b9786973e1753971b0b0c96c7ac3d9631d63d961097e39575775e943c37c0936e5d7d92b76c1d924c0e44922391349117501e904481bd90063eec8e8a72468d6196138cf9d90f8bf9ac1f8aebb8cd8a11f00d887d9a7e86b12f5d8679d8ee85096e758245fc6c81825f1680f8674380bf2f2980761e00800163fe7f4caa8d7f3218677e5546467e1902957cd1c3137c35fc257b4f81ea
  | 8, 5 => 0xf76ac41ff4ea3e47f4d53b27f4a87c20f16dda4def463ff4ed235708e90c618ae2699555ded08536dd4e61d9db9cc1d4d980a4dad8a058a1d553ab03d4029aa7d3261dd9d0a04b2ccf2bfc21cd8669b3cd75390ecb0bf4d2caada87dca6f605dc665ab70c57678aac401c7bcc1c961a3c1a17268c16c4e23be3cff8dbceb6dddbc493651
  | 9, 0 => 0xfbb07c3fddcd7784d292fa8ec439c78cac905a35a11191f49222e77085e9baae823aeeab7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c12eaf124025b09a14227957f715d5932113753dcd11f2fca40ebf39420c51f0e906b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x38a8c102600d846485300
  | 6, 0 => 0xc81a86a98163114454c08000002420718430813008e12a4a180c3194434c05a88c1aa6031832081300c62288a9807510d430c09b06490a60190350d53008a1b08a980b6016204c07188a22a6018c45115302c42288a980c7181214c078a6c102602000000e104c81a86a981640d4354c0ba8c090a6038c45115302051b04098087918204c0230429026018c45115300c62288a9817510d430c02128c10260590350d5301
  | 6, 1 => 0xea21a86180350d8204c04246c102603d4344d0301c81a86a98171518204c0b826c10a6008536081301c62288a980750d1340c05a0ca1a2600dc604853020023040900360d9204c04006c10a40000000000028e1020b180640d4354c09b84a928604dc21412300ea21a8618146518204c000000000007c5460813028c01440980000d9204803a884a10603d4344d0301ea21a8618071518204c0a38c090a6051462115301
  | 6, 2 => 0x18c45115300ea21a86180000852548043c6c10260200000000036c1a842980450d8454c01b8c090a605d44350c300
  | 7, 0 => 0x212091000000a05880000c299040000164942000001409100800d0214800008c902404000288120000000000000001a21480000052284000060508202003106890080118254808000000000400434812000002c0710000181420800004a9284020000000002000144290000019250800000522a404000640e201000320710080181214808002c81c400003609520200000000010000a048808008490a4040021412202
  | 7, 1 => 0x1407100801813208080000000002000640e20200014091000018845480000ca1024020046085201001906a1000000000000800c099040000000000020021a86100000d9204800006882440000604c8201001020710080185058804008410a4040000000001001a86a90000118354804002c81c4000046081202000140710100185058800008a82c4020000000002002128410100059048804006c12a4020061508201
  | 7, 2 => 0x1a84290080016048808006c22a40000614162010012a07100800d8028804008410a400006150820200102071000000a21480800428244020062115200000344090100118354800006a81c4020045115200001926410100000058400008a102404004250820000000000000001203880000ca0144040002881202003108a90080085204808008a22a4020006412201000000b0810000a204800008c1024040032416201
  | 7, 3 => 0x1c091008001a2148080068902402000580e2020031086901000d4048804002c81c404000280e2020012a4a10100012038800002c81c4040020416200000b20910080194214804006c814404004501620000212841010010834080800000000020002816200001926410080085038804000c81c40400000000000010a0b10000000028400004281c4000045416202000148a1010011445480400ca21a4040002812200
  | 7, 4 => 0x14091010018505880000000000000060508200002288a9010018835480000000000040002881201003020b10080194204808000b01c402000000000000000000000011445480000c282c40400000000000010207101000d1028804006c1024020016494201000000508100185320808000b0244000000000000002304a9010000000000000000000020061508200002288a901000d4354804000522a4000036095202
  | 7, 5 => 0x188354804006a1aa4040060416201000240710100194434800004a81c40000425082020012a42900801140588080005024402001640e2000010a6a9008011835480400c2a104020002816202000000000080085058808006c814402004340e202000344090080081048800002c824402004350c20000230429008008104880400000000000060508201003108a90100118354800000501c4040036085200
  | 7, 6 => 0x10a0910080085048800006c22a4020045115200000344090100115058800008a22a404006210d200003020b10000000048400000512a404002541220100014409008001a20480000408244000042508201003108a90000000058404006a82440200320d420000192641010001925080400c082c40200214d5202001020710100181420808000000000400254812020000007080800d4214800008410a4040021481200
  | 7, 7 => 0x428800000e048800000502c402000688520200000000008018105880800ca10a4020021481202001b04290000000000000000c82440000038162020002c09101000d820480800c2a104040045115201001aa0710000195214808000b1024020002812202000000000080019250804008c12a4000000108100002306a9010000000000000ca102400006540e200001a20b10080000028404004081c4000036095200
  | 7, 8 => 0xb24a10000000028400006410240000360852000012a0b101001850588000000000000004350c202001a209101000190488000000000000003608520000014849010000a048808004a90240000460952010022842900800d4354804000c81c40200364852000001c09100800c9204800000000000000000000020002c091008018505880800849024040020412202000144290100108450800000d10240400350d5200
  | 7, 9 => 0x320710080000000008000c824402003240e201001026a90000194028800004a92840000000c8102002288a90100118028800006c8144000020412202002306a90080181320800000c824402004350c201002104290100188454808000502c40200164122010032842901000d8454800000510a40000425082020032886900001150388040084190402000688120000014071000019520480400052184000032412200
  | 7, 10 => 0x2280710000194214800000c81c4040025494201000140b10000118254800002c824402000280e20000034409000018142080400000000020065081200000000000000085048804000902c40400350d52020001c091010011820480000c2a104040035412200003020b10000000000004008c102402002141620200102091000000a204808008c81c404006210d200002108a1010018845480400000000000036485201
  | 7, 11 => 0x22a09100801883548000000000004000640e201001926410000000000000000510a404000001210000000000000011903880000000000020060485201000000000100118354808006c10a40400614162020030242900800000000000000128200006041620200014409000008505880000002102040036095201000140b1008019421480400c082c400004250820000000000008010c058800008c12a402002040e200
  | 7, 12 => 0x12a4a1000000a20480000ca192404002148120000310869010000e058800006a90240400650d1201000000000080118354800006c10a40000344d0201001920910080185058800002c81c4000006885201000000000080000000000000502c40400421142020010a07101001854208040086a184000000000002003108a9010019443480800ca8244040005881202000144090080195028800000c9284040000000002
  | 7, 13 => 0x320910080000000004004082c4020065081201000324a1008000a0588000086a184040061416200000000000080085038804004081c4020060416200000000000100118254800004082440000450122000010a0b10100195204800006c12a402000001610000000000010000a21480800000000000000000001001b08490080188344804002c81c4000061416200003020b1008009525080400051aa4040060508202
  | 7, 14 => 0x328869000000005840000689a0400002148120200000090800010d028800008a0244040006881200001904090000181214808006c10a400000000000000014091010010832080000000000040002909200002306a901000d821480800c282c4040032485200001020b10000000000000000002c2020034485202000b24a10100000000000000510a4040036115200000140b1008000a204804000c8244040021481202
  | 7, 15 => 0x3288690100000000004008482c400000280e200000140910080118204804000000000400460952000030a0b100800d8254804004082440200614c8200000000508000188344804004282c40400254942010002c409008018105880400c09904000000000000000320710100188434800006c10240200204852000012a4a1000000000000800689a040200650d1201000b24a1000018d0588040040a2a40000460d5201
  | 7, 16 => 0x12a4a100000190388040000000000006540e202000000000000000048400000b01c4000005812201000140b10000059038800006c1024020035481201003286890000000000000000502c4000016494202000320710080194204808006c12a40400324c8200002306a90100000038400006c10a4040061416202002306a901001883548080084a10402000000e101000000508100000000008008682c400004300e200
  | 7, 17 => 0x19040900000d845480800ca21a400000480e200003106a90080000048408002c8244020002895200003106a9010000a214808002c9284040045115200000140b1000001a214808002c81c40000650d12010000000000000d820480800c09904040060416201000000b0800010d4308000000000000001640e2000022842900000d825480000ca8144040000000000001b0409008018834480000c29904020021412202
  | 7, 18 => 0xb08000000000000000000000000000941020031a0b100001942048000084a10400002541620000000000000000000000000c422a4020002812200001b04090080108214808000d1024000000000001
  | 8, 0 => 0xb0800000035440400000000040000012102000008a880000003204000000024200000000e100000000b0800000003840000000000040000000001000004288100000028408000001c200000000a100000000000080000340404000021a2000000081100000004288080000320400000010220400000d5100000000000100000048408000001c20000000121020000000000000002044000000218200000000a101
  | 8, 1 => 0x508080000028408000001c2000000081101000000b08000000028400000012a2020000012101000000b08080000204408000010a2040000012101000008a88000000058408000010a202000000e101000008608100000254400000022820000000c910200000050800000005840800000000040000012102000008a88080000000008000001c2000000081101000000b0808000021440400002122000000016102
  | 8, 2 => 0x6a08100000340404000002c200000011510200000050800000025440800001a2202000000000200000428800000042040400001a0200000000a1000000064880000000000000000102200000008110000000428800000045040800001a8202000001210000000050800000043440800001022000000016102000000508080000204408000002c20000000d4100000000000000000048404000010a204000000e101
  | 8, 3 => 0x70808000025440000000142000000000000000000b08000000038408000002c200000000a102000004288100000058408000002c2020000115100000000708000000204404000001420400000c810100000408800000003840400001022040000085101000000b08100000350408000002c2000000108101000004088100000320408000019220000000d5100000004a08000000430408000001c2000000012100
  | 8, 4 => 0x84080800003204040000000000000000e102000006a0808000000000400002102000000085102000008488100000204400000001c200000010c102000006a08000000000000000021a2040000000000000000000100000028400000010a2040000016100000004a8808000000000000000242020000081101000000b080800000284040000228202000000000200000428800000000000000000242020000016101
  | 8, 5 => 0x84081000000284000000190202000000e101000008a88080000028408000012a2040000016102000000708100000254408000010a2040000000001000004a080800004544040000014204000000e100000000908080000028408000001c2020000085100000006a880800002044080000000000000001610200000408810000032440400000242000000085101000006a8800000004840800000142040000016102
  | 8, 6 => 0x8a08000000028400000010220000000d410000000000008000042040000000142020000016102000000000000000058408000001420200000c8102000000708100000204404000021a2040000012100000008688000000204404000000000000000121010000086080000000284040000228202000000e10100000070808000002840800000242000000081100000008608000000434400000001c2000000109101
  | 8, 7 => 0xb081000000284000000192204000011410200000090808000005840400001902020000109101000000708080000048408000000000400000951000000000000000004344000000190200000009410100000428808000003840000000242020000000001000004a08000000000008000022a20400000c91010000064880800004204040000228204000000a10000000408800000000000000001922000000000001
  | 8, 8 => 0x5080000004344080000128204000000a102000000908100000250400000002420000000161000000064880800002044080000000000000000a10200000070810000032440000001022000000016100000006a881000004244080000000002000000a101000004a08100000038408000001c2000000012102000000000000000450404000002c200000000a10100000408808000005840000000000040000016101
  | 8, 9 => 0x860800000043440000001aa2020000085101000006a8808000020440000000142000000000000000006a88100000028400000001c2040000016102000000b080000000384080000000002000000e1020000005080800000384040000014200000000a10000000848808000002840400001a22020000095102000000908000000204400000002c202000009410100000848800000020440400000242020000114102
  | 8, 10 => 0x70800000000000000000142000000095100000000b081000000384000000014200000000e1020000009080800000000080000024202000000a102000000508080000204408000002c2000000094100000000000080000028400000012a2000000016100000008a0800000005840000001aa2040000012102000000b08000000038400000002c200000000e100000004288100000028400000001c2020000000001
  | 8, 11 => 0x0
  | 9, 0 => 0x10000000000800000000000000000000000000000080000000000000000000000000000020000000000800000000000000000000000000000000000000000000000000000000000000000000001000000000080000000008000000000000000000010000000001000000000040000000000000000000000000000008000000000400000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 426 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 426 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 208 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340277170583424297613525712077573849088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_102132__k11_aux

theorem PEqualNP.Outside.V_meta_102132__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424297613525712077573849088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424297613525712077573849088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102132__k11_aux.upper, PEqualNP.Outside.V_meta_102132__k11_aux.lower⟩

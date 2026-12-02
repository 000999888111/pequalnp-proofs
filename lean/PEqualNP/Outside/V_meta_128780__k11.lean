import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128780__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x8888333388883333888833338888333388883333888833338888333388883333
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xf3f30000f3f30000f3f30000f3f30000f3f30000f3f30000f3f30000f3f3
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa0055ffaa0055ffaa0055ffaa0055ffaa0055ffaa0055ffaa0055ffaa0055ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x3333333300003333333333330000333333333333000033333333333300003333
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaa881133aa881133aa881133aa881133aa881133aa881133aa881133aa881133
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xbbbbbbbb11331133bbbbbbbb11331133bbbbbbbb11331133bbbbbbbb11331133
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0xbbbbbbbb88883333bbbbbbbb88883333bbbbbbbb88883333bbbbbbbb88883333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffffffffaa0055ffffffffffaa0055ffffffffffaa0055ffffffffffaa0055ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xbbbbbbbbaa881133bbbbbbbbaa881133bbbbbbbbaa881133bbbbbbbbaa881133
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfbfbfbfbaa88f1f3fbfbfbfbaa88f1f3fbfbfbfbaa88f1f3fbfbfbfbaa88f1f3
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (3, 19), (17, 19), (18, 19)]
def r1sG : List Nat := [2, 16, 3, 17, 3, 17, 18]
def r2sG : List Nat := [0, 0, 1, 1, 19, 19, 19]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee7bbcbb29373b812468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5000580008f0000c000ca000a0000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6a9b50da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2194d555e15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f0e1c3e0f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (2, 6), (20, 4), (22, 6)]
def r1sG : List Nat := [2, 16, 2, 20, 22]
def r2sG : List Nat := [0, 0, 6, 4, 6]
def mpG : Nat := 0x1f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000280028440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6b15
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x394
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 4 := S_22.noCircuit

namespace S_25
def pairsG : List (Nat × Nat) := [(16, 0), (9, 1), (17, 1), (9, 8), (24, 8), (9, 25), (17, 25), (24, 25)]
def r1sG : List Nat := [16, 9, 17, 9, 24, 9, 17, 24]
def r2sG : List Nat := [0, 1, 1, 8, 8, 25, 25, 25]
def mpG : Nat := 0xff
def pool6G : List Nat := [9934410350592]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb7d5a21778600b99273522b6
  | 3, 0 => 0xe0be1cc3c0299e3db7d5a217a14886457d4c4681
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1010101808080b0003008000800000303c0c0001030103
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0x65333182ca546633
  | 4, 0, 0 => 0x653
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x916eba2a2ad5d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x19e6f8e01fe01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

namespace S_27
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (9, 1), (17, 1), (3, 19), (9, 8), (10, 8), (24, 8), (9, 25), (11, 27), (17, 19), (17, 25), (18, 19), (24, 25), (26, 27)]
def r1sG : List Nat := [2, 16, 3, 9, 17, 3, 9, 10, 24, 9, 11, 17, 17, 18, 24, 26]
def r2sG : List Nat := [0, 0, 1, 1, 1, 19, 8, 8, 8, 25, 27, 19, 25, 19, 25, 27]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd5474334c1bc9e2abcd56fbc34b932c7
  | 5, 0 => 0xe0c836d4dfc185117ce430df6a603d9839a061352543baa6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000f000f000000f0f5050505f0f0000f050f05c0c0c0ca0a0a0a
  | 0, 1 => 0xf0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x86174614543214432104
  | 5, 0, 0 => 0x836105361055361075361045061054036144
  | 6, 0, 0 => 0x36104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1810c7c806ede183f912e7cba4a51e7c
  | 0, 1 => 0xff7e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe20d7c001df01c3fe20d7c3ac20fe3c
  | 0, 1 => 0xfe3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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
  | 4 => 11
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63df4ebd4cd8b08dcecaf216bd9d277db19ad1e5af90815dff8ea8aab786753f207c24b77006d8a0f2
  | 5, 0 => 0xfe59022bf4087a7bde06fcd5c60a764c9dfa85c59d824dfa9d277db17ca810b76a5fbd6e5ca6efbe551e2d114dec476042d5d9c8256ff9441a9db4f60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000000a1008010102100021010a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x66560688
  | 5, 0 => 0x5d6db76d6ddb5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (9, 1), (3, 35), (9, 8), (10, 8), (9, 41), (11, 43), (34, 32), (34, 35), (42, 40), (42, 43)]
def r1sG : List Nat := [2, 3, 9, 3, 9, 10, 9, 11, 34, 34, 42, 42]
def r2sG : List Nat := [0, 1, 1, 35, 8, 8, 41, 43, 32, 35, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00cf4fab0de
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc8cf0a88ace
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (17, 1), (3, 19), (3, 35), (16, 48), (17, 19), (17, 49), (18, 19), (34, 32), (34, 35), (50, 48), (50, 51)]
def r1sG : List Nat := [2, 16, 3, 17, 3, 3, 16, 17, 17, 18, 34, 34, 50, 50]
def r2sG : List Nat := [0, 0, 1, 1, 19, 35, 48, 19, 49, 19, 32, 35, 48, 51]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [55191168614400]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 10
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf15dcd35d9ab9915d6f10ce6b6e75c00a0f48bed983bd00a621d603f4de376ad3bb6269216ad4705
  | 5, 0 => 0xdc4a32a1d90fca069e9958d14b5405dd459eb59a4213af592e5ade2926366b082368236309277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300030003f000f0000000050005000500050000f0000000ff000f000c0000f0000000f0000c000c000c000ca000a000a000a
  | 0, 1 => 0xf000a000f000ae000e000e000ef000c000f000cc0000000c00004000400040004b000b000b000b8000800080008
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x618446cb046297460744621a46257462194628746154432104
  | 5, 0, 0 => 0x6e2105062184062074621b0562104506104462d1056c2105062154621075
  | 6, 0, 0 => 0x62104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x72bc00f90cc35f8033caf8d41bc
  | 0, 1 => 0x33fefef7fffc803e0107f8034
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x553fd60510cc2fffc33d0aac2bbc
  | 0, 1 => 0x3bfcaef3bf08a40000fffeab0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6a2ef51e48ad369cc90d529c5df4773bc2c7e1cafd440107b86ee167316d6a061cab86f5b724b845978a4ed41107ce140fb48ae29c5ac2a0d0f8b7c
  | 5, 0 => 0xe49a92e5cc3cd03aa20b34f19e4f78d69c3a66817edf20c877ee626857b2db944ae3d7b64758d17529c5ac2a18e3986409463f30
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20080000011420018400108000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x15c2a5903440
  | 5, 0 => 0x104020000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 9, 41)] (by decide +kernel) (by decide +kernel) low_25

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (3, 1), (9, 1), (17, 1), (3, 19), (3, 35), (9, 8), (10, 8), (24, 8), (9, 25), (9, 41), (11, 27), (11, 43), (16, 48), (17, 19), (17, 25), (17, 49), (18, 19), (24, 25), (24, 56), (26, 27), (34, 32), (34, 35), (42, 40), (42, 43), (50, 48), (50, 51), (58, 56), (58, 59)]
def r1sG : List Nat := [2, 16, 3, 9, 17, 3, 3, 9, 10, 24, 9, 9, 11, 11, 16, 17, 17, 17, 18, 24, 24, 26, 34, 34, 42, 42, 50, 50, 58, 58]
def r2sG : List Nat := [0, 0, 1, 1, 1, 19, 35, 8, 8, 8, 25, 41, 27, 43, 48, 19, 25, 49, 19, 25, 56, 27, 32, 35, 40, 43, 48, 51, 56, 59]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [18940992618544, 12344022478883]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 5
  | 4 => 313
  | 5 => 1416
  | 6 => 1609
  | 7 => 370
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1283bbec6dae9c7bf2758ec21fc13871b51c9c1
  | 4, 0 => 0x3dd838303dc8e3573d75121f3d6e6a3c3c1ff2523bc3b3fb3a70ebf53780cafb376b9768354ea45433e004d03116db8430d47d02308c8ecb2e8318b92e1f38b72c5138e72c083f852be8f3572b2889b62aae8db32aa9b72429d898bc28bb5ef128b8cf322843a9ea2373db4a21c7f2561e0abc261db3ad581bd0d6f61b1f200b19bc320618e4e9d71823945a16e989bf1508644014a9b8b212b741b2127def3e1172b91310e5e50110bff8160fa1e19c0ec3c9380de17e3b0d6b75ea0d29ce940c1a1e1f0ab4b8d20aa0722709f56a2308dc8ba0069e16e505b5a7b30584e30605239d30050792a304a18a5c04964eb60467d214020336140116e177005aa089
  | 4, 1 => 0x717d2ea67029ea8b7021271c6f8654876f1b161c6c73dc3d6ba280956b8c5a316ad872746a8f17a66a2dd1d067d081f6667216fb6574e08165239f1164f3622464921c4e648351196452af5d64219c66631cd3f06252db3c60a2db5d5f994ff65ed0244f5e41d12f5dbae00d5cfd93b85ce16ed25bf4b5935b5611f55b53df805a2a0ec759d8859b59d1d9f958fe786757f7a19f57c0864457917efd5661b62b5658d78654b155c354af234e547cdcab52eae649523765a851bf0bb050e4e50e4fb7849a4ee51b404c8ce80e4c88117f4b92a9764a7c36134a016d21492b2b1e46defb70469b0ac24567f3c4412a2511410c2fcd3fa0b8a83e8dd90c3e5d145f
  | 4, 2 => 0xa4c03e48a37e8ca7a261231da1fcba29a1ca0484a0f3729aa0e7b1eea0d1db599fbe456e9fa766a89f0d50179eaa485f9e20ccb59e1c6e4a9bbc69d99b3b7277994113d598b0287498a167f2983c3ac497b26a63979dfc76976c05979718b0bf97011f029573eeeb9496b6459420566293b46b4892bdb4a691b574448ff8b0738eaa38898e57c8cd8c6d72018b861f658b6069678aa5a2d5895bab65886313f887a1cceb869c9e93850d84ae84a5bd85844aa0ea8422269f833d28d37ff772de7f43fa6f7ebb80467d53cabe7d34767b7c0552d47b4d9fc47b1ec3c77aec83ad7977a931774f39e17609a35875d47ab375227e20751047987200d7d071d67fe2
  | 4, 3 => 0xd5f1bc14d5dbdb35d53730b9d4f99038d4ddbf05d3e9f3e5d3733595d30a5980d20ca8f9d186ab9ed161ca55d12565c8d085ea79cfca1f45cede8854ce51026dce26b577cdefbc97cd9f7c3dcced80c4ccd96f70cbe3e20bcafb1139c9f71f59c8a46bfac6b79cbec5c20e7cc3393a64c254aa83c1856584c0bf2c41c07a1696c0754007bfdcd360bfb7db32be6123ffbe08eea4bd84e963baaf4e99ba69a444b8cb87b4b84e27bcb64111f6b622250fb530b61db51c3437b4a13aa2b47aa34cb4248598b32b617cb18d44ecafad037eae8bf9ebac616bd6ab452248aafb3336a9945b37a8fb1f9da86fb0eca86ec0b6a78880b7a76aada4a5855fd3a57c2504
  | 4, 4 => 0xfff95ab3ff27b1f3fed31048fe87f653fe4bd70efbb00771fb3c9886f9fac9c6f6399f88f5f35ff3f5c52ca2f5b081d6f558c51ff46003cef37db8d1f310c1fef2ce2550f2af7c28f17c4cd4f11b9785efc1f9eaed5fdcb0ec1164c6ebd579b4eab3acc6e9cff424e98ac76de978ecc6e94f9480e883b722e7cb6921e7712497e71cf62ee6d1069ee5e7569de3a1e1ffe2f3a257e2b0d225e20ce9c2e1defaf0e1d1946de17e2a2ae14fa882e126acefe0f5e822e0d8d31ce094a24ce0778d46e05250a9df47e053ddd98a04dd114b73dc639f37dc2f0e3bdb0799ced8ff8955d83030cf
  | 5, 0 => 0xea8e2860ea00dc20e910d5d0e62a3000e08ed7d0ddf853f0d5261ad0cd7cf2e0ca048c30c8796280c7a2fa50c40e1c70bd9330c0bba674f0bac1cfd0b996e500b54bab70ae071bb0a6647a00a309dfb09ec5fbc09cc59010965068809030c9408eb887208d6c99e086193af085fd5a6083f4f4d08110e4f07f7066b07c6f6fc07568f8f070c3a6f06f7557b06eaacfc06da5ab006ada57b0687875705ee888c059bb327059717ff058a2ad5058a19d6055769f3054629280521ffb4052087b504f35ce30407348103e4b47903e1e3e503ae499c038be1c9038aab8a02caa69c02a0b1cd0237cf6e0221eea70199664e00654449002a9124002a836a0018045c
  | 5, 1 => 0x18ab058e18a7b8671883a401187585ac180b8852180794b417fa01d917638108174d222117092ee11689b7161675ad10166af61c164d00d8163bd1aa160620c1160422c815fcaa3515eac85c157085221544c9f414d3728414bb4b6514570bca14085f82139a4b2513954926138952021382dfff132c525a13240d95130e97da12eceb0512e59df912c801c9129c04b71266466c1245865512320f501220215811fdddab117c97631179a1d61153d8e11107aed010bdc84f10931e261054cb7a103b8a610f9abc750f8c50260f6ad59f0f61648f0f2565ed0f1965d80f13966b0f0a285c0f002c8c0eeb4a630ee049e20ed3b7060ece34770ebedf9e0eb2539f
  | 5, 2 => 0x23cc712323c42ce023b3902d2373db4a235ba3d022d519fc22d09ae822cdc2dc22c95e3c22c1734722875d3e227df93921dae15521d567d721c7f25621bc0f79212ea56f212e381a20ef8346206d53501fd575991fc5dbec1fb349a71f74cea11f0b69971ebcb5c01ea8a9e91e64e0f01e3927ce1e1444de1ddce23a1ddc51b31d8557701d8233871d4373091cf5dc671cf1bd0a1cc6436a1c7930b21c6bc0d61c685bea1c14b3351bf534511bf3e0ea1bf2cb551bb9a54a1b83eb731b616a0d1b52a3971b2336241b219a7a1b13940c1ae6fc761a7bc9c61a31d4491a21276519e0863b198f92b1198265901947ac211939d75419211fba1909a31118d2af7b
  | 5, 3 => 0x2f136dff2ee5409f2eb654ba2e9ac4be2e0febd02e0b15412da444c82d47732a2d355c8f2cf61afd2cdffd152cb054702c85aaee2c702b662c63add82c61200f2c55d90b2c42f42c2c30095b2c274b452bf0f30f2b69c33f2b20e9df2af260552aa6c44b2aa4cd8a2a92479c2a86d8462a0fce9129df7fe42911c5332906ca1328c9f01928b3d7b3288f94f22822c8952811988827fde33b279c9d652741eeb227120f8227041eb426f9137026a12ce1269678a826724ca0266436ac262afd9625bacee125b8066e25b39c1525560a5e25443725252cb50924c5070d24980afe24901278248d4bba245ba74b244b5a16242d64d22412664d23f18f7423dfc3c9
  | 5, 4 => 0x3d268a763ca545713c8bc0af3c74c34f3c006d943bcf65343bca8ea53bb1f1713b8e80393b8513ed3aa2c8f03a41831a394acc783948ed3038d0dab338c12e9c38b4ea9938760fe538367643382020c93814112237ff4d5d37eff55037e91cda37dc95d437cf5ae8374aecd83746c2f436ff601b36f38a8536c578a636b8486d3657cb9a36431f3135f4eb3035f1e2f835bbb3b235ae4cb3355ed5ae355a6ddc355963bc35490d5f3537505b351bf4cf34da76b5347a657834125ace33e47507336ca5273312e78e32db552632ce4978329d84cb323c3ef5320953c331d153b331c0fa073198d7a4313abc273124d15430dde61a2f9e62ff2f94b7552f896c2a
  | 5, 5 => 0x485f89b94845362847ac577e479efe65476296364740b181471750ed46c7734245f756dd45caac88457c7881453f4bea453c06894525557a451ec109451b32ab45090f7d448fbeed4452e93d438c5036434986b243485f88434523194339c7b642de3be142baf86342b0b90c42928fb742849408427d1cc8425b9dcb4255ae4c4250f843424ecaf2424981ab422f6fb6422e51df41dd9c1c41bf088841971c82419245f3419224f74162c843412efba0412a251141299b1140d34a0a40ad40c6407da32a4078cc9b407294bb40672dc73ff842853fb452ad3fa15e013f7d21c63f65eace3f2e7fc43f1002df3efa745b3ebab0623e2a8ddb3dc0cf413da2d9fd
  | 5, 6 => 0x5512f2785512b7fc54f99dd354f7b4e754c5341354c0c6ff54b62c5254b1722654b155c354ab4dd0548133f4544c65c6539da0eb537cf5b95363fa29535cd5e6535af14d531963d252fe31a552ee83a852c06dd152a8d863523355f351ed40ca51ea611851c0dbed512e6d7e510c4cb650f1cfca50e4de0950a7bb2750a6897f50a134d8508bc97c50648def50392d9b50133ef450067c544ff8be234fee70f24fe0eb4f4f6891984f1c6f4b4ede7c344ec5df004d38eed64d1f518b4cd839874c8939cb4c7db94c4c3cd7f34bf33f6e4bd447a74bbfeedd4b41e9cc4b1344044af1dd494a6ee5ba4a65397649c6e8c149c3002d49b4b8a74982f813496537b8
  | 5, 7 => 0x61d12c256173360760b04e4f609c9dd060658c3b6013b9ed5ff73f8c5f891ae45f48a4795f37513c5f22072a5f11f2eb5edc65c45ed7ab105ec542035eb770125e9824505e97d6765d919aa45d4a82d55d387b715d3205bf5caf3ce15c685b775c67aa3f5c2a02e75c0eb0615bee68875bc7c98c5bc1b7f85b01ed315ade32535a99ec245a4689c05a34b6df5a2a395a5a0b921d59be2004599c55f45950688d591212d058fe4f6958aa3e0c5897c932586708a55837747058215e365801101557cd745057cb46ff57abe367577b13cd575d445c56ee8f6356b0dabd568d498d5675f3345658d7865650569e55f548a855ef10c8558c29ca554465cf551cfbc6
  | 5, 8 => 0x6b6c26ec6b63673a6b4f23c16b31c3b06b226f026b1e5f146af0b45b6abd193e6a8f6e856a8a2e0c6a802d866a6bce526a4953e06a2dd1d06a05633269b345cd699e203d68e2d11468734640685e7bad683f799d682eb9b36817057467e4042e67dfd6cf67d081f667cd73dd6759965567318cb56700164266c88d8a66a14601669839466671d9f9664d234465f5b2da65c4da1a65c2cb9c65baa24765a5f4ae653691fa650c7da2650bf90564e8a7f064ce3b6464aa678f644794b3642f5baa64252fac6410f85e63cf74c263bd368f638e5f5663552f5262fa4caa62dfe33162d838eb62b5fb6a62b25b5e62a9e4f262a595b06265ace66254b594622952cc
  | 5, 9 => 0x77251b1376ee8492766b4bf17647183476447692763d2c1c76164e6175d9be1675cb1bda75a1be187599af22755ae11f752a063e751ae2a374ef3e7574b3cd49743577ca73b52c3e7396757a735330437332c9bd731eab4072b4f77e7289f6ed72358200722a28387225a9bf71e451d371e4264c71d67fe2719a1703718eee2670d1002370b7508c70a8ec0070031bde6fcddd8d6f6a7f546f43a5286f2ab2186f0337df6efd01e66eecf4856eda05a06ea5f3876e975d8c6e9350376e75c5796e695b4b6e2ee3186df075c36dca4d9f6dc698c56db2a2026d0e51116ccbb6246c84bb676c76e9766c6550db6c5f4b0a6c33d6e06bec6a406be53abb6bce74fc
  | 5, 10 => 0x832f1a168309d6178306772982c93dc582aee3648270b1f382483231823a1a358208aeb481f3658381eeb05081d78d5d8177a675814890ae81461c14810f85938104666080fcffbb80ae3fbd80955b78805e2d1d8057f53d805764b680289f847f8ad7057f7c5d317f5567017f1a9c4a7efe3c027e4b86d17dc1e5a47da62fc37d9381817d1008237c80a2787c3f15467c2a9db37bf046d67bc384c47bafef277ba40cfe7b51138c7b4ea9517b3f47a97b360c1d7b2270bb7b07c72a7af96e697aec83ad7ab2e25179fb1ca37948af827938027a7914c2aa78ea6d4378cee46a7833aa587832ff327803a88877ee9e4377d3a30377b34dfb77a6ca9f7725e977
  | 5, 11 => 0x8ec946fb8eaeec4a8e5a4dfc8e54d4dc8e380c9f8db664f58daf7b3f8d4686ec8d3ea1878d1fe08d8d0870d68cbd09828cad344f8c6319ce8c5028e98c169d1c8c0c2c2b8c01d3f88bf2dacf8bda2beb8bae48028b0d4ad08adad7e08aaa79fc8a975eb08a78f63e8a41eb2e8a17b0688a0a6b2c89b961de898e7782898821258931a84b8922a3a68913637688f17c6e88ea6c6788bf2a04889fc2ef889d7d8e8886c24f8877aeca885ea16e8772b2c087639e2a8751798186fcb16f86e527a786c919cd86ac95bf86a3541386a1a379866a9e3986056d8f85e485c585bf897a85098bd084c3669684c02135848e54968466a1d6839e6345836955f7834b6617
  | 5, 12 => 0x9c6cf0df9c350fab9bb59be29b8ac0079b4cf56f9b0044879ada2ca19abeef2b9a6b26409a35ca4f9a0ad0a399e1fbb09989686399858559996ea25798e5d20498de1967989aeed69896b56698962d7c987d6418985e005d982b5f719809f52d97eb235197d97fc197cad4ce97ac7113974fda2896c50cbb96bcb84e968a600a966cef7a96683418966767ce966220b696567c37964b1bcd9634f56996115e6d957a963594e2c5db94dbb67b9496b645942f687c9419cd5993b46b48934fe16192e0f09292a1ccfc9222e5159221df2d91df1ca891d4735391bdc7679149a2bf9133503e903575b58ff2621e8fe8a89b8fdf8aff8fde1ea58fbd48478f2a8cd1
  | 5, 13 => 0xa53ebcf3a52a0f5aa51499b2a5145477a4e48034a4e1d29ba4d9c91ea4a3c11ca457e5a2a3b7ddefa3824a57a36350d7a361524fa33a955fa2f2208ea2eca89ba2d949fea2cf5c30a2bbefd7a2bb1d94a29c5c9aa292c1b0a284ece3a25aaa01a244a026a22f7c39a2124214a20b4727a1cf7286a1baec9aa175875ea163ab5da156d880a15546d1a0d20080a0b23e90a07d15eba04eb6d3a03be2449fe15cb59fdc19529fc6afa49fa6d9e29f957e1c9f86e7399f53880c9f3fab089f3b71989f22204a9f1cb1be9f1953fb9eebbadd9ebb6be89eb80e259e9cd0949e033e5c9dec12069d9f03869d21ec309d1ddbf39cbc961d9caf8c629c9d5f149c796444
  | 5, 14 => 0xb04e8717affdd7a1afcf0716afc6f71bafadfb8baf3bdb2daf020166aeeb60b4aecac1d7aec7bfd4aeb5d305aeb4436daeaf5fb7ae68f726ae1c463eadcaed85adb916c6ad678950ad6012dcacba7af0aca9d5a1aca18710ac5c49f8ac42bf85ac06dc17abfd6e5dabdfadceabd1cac2abcecb8caba76d9eab9afc13ab8dda7aab89caacab1e0c34ab19865aaa6fb7d4aa0e71fea9e48acda9cdc805a9c7dae3a9b868dfa98380bfa95d05a0a951da6ca9262d16a9223ae9a8c7baaea8c4e740a83387e3a7d9bbc5a79f6122a782fe22a76dcecea702c796a6f37305a6c2c6caa6bb56aaa6730495a63e875ba5ef8c7fa5d13df0a560281aa558b22ba540579c
  | 5, 15 => 0xbb9a4057bb1aa2febaf5bd7cba321f90b9c96af7b9920ad5b981f610b9681f7eb96345cab888739cb8800c1bb86aafe0b85f676cb85a46d1b833a982b830562eb7df1a6bb7dc0169b7bfd13cb784d5e1b73768a7b716f90ab70539e3b6cbc3f9b6a5fe3fb6946a9ab6569716b63eb39db62eba9db62a374db61e3bbbb60d5f5ab5e5991ab5b85e51b5ac359eb5ac1984b58dbe04b5888a73b56c7c06b569b46fb560d58cb5434aceb524c170b52355efb4a2c8b9b3d1edd5b3b6e666b2fab065b2e2b15bb2d41316b2b9ef95b267ee19b1cecf63b1bf2c24b1be39b0b1bbe064b1a96b8ab15cf3dab141b649b13a5e39b110f19cb0c9d09db0c9717cb07cc094
  | 5, 16 => 0xc811a5e9c7f04d33c7e357efc7cc630bc7298acfc6867126c5eeb8e5c5ccc3cdc5bee750c5795e0ac56c7669c558f95dc54b8323c50b5fd0c4c65ae5c473b518c460c619c44223e3c430016cc42a2ef0c3e57333c3cebb96c39bd064c398c24bc2dcd510c2ce39fec2abcfbbc272491bc2659efcc23e1a95c2385dd2c21e031dc214a0cfc21193ccc20cccfec207626bc1ef266cc1bf5f30c19d1a2dc12df130c0edeb0dc0e48626c0c456edc0960267c0832e53bfc5d758bf8dc02cbf4456f0bf012fadbed06b00be6f252abe66a39ebe3c39f8be0ca7e0bdbc09e7bd77affabd61d4acbd519195bd149d89bccf2ca1bbf4365bbbdffcd3bbd3ab7abbc8550f
  | 5, 17 => 0xd332638fd33147b4d3175beed2de50b9d2cb87a2d28806b9d260bf04d251855dd24caeced1b6d7a2d1583bafd0f0d87cd0df655fd0ca6569d0bb31a8d0952642d07faddcd050302ed024c03ccfc9f3facf9d3852cf45e704cf2b22f4cf1bf316cf1601d6cf0aa5d3ceefad31ceb6420ece5cc2e9ce3e22c9cdaa4b8dcda3a74acd365506cd2f0d85cd09be55cd05410fcd0317d4cccaa198cc9a604fcc99c45bcc8e471ecc8c8b82cc729fbccc3294cdcc295170cc060df2cbd9dd5ccbd506cdcbae8844cba6b35acb9c0dd2cafb1139caa13d7dca684510ca5001e0ca47e7b7ca448cb6c99ec260c95ab554c93d7c8ac8fda1f8c8b64ffec8977e22c8366ba2
  | 5, 18 => 0xde4f381eddfc87b5ddf781b8ddd98c74ddd3fcb4ddb500b3dd8e21f6dd8ad386dd2e8d7fdcc18a2adca606dcdc35e024dc241412dbf3edf2dbb04b30db4de6c2db39b68edb17f6dadae4461bda8ee4beda3d785eda3bc6e3d9e013c6d9d4c9edd9a4dd2ed9a1db9dd99d050ed984432ad94d90b3d9349523d8ed4ef9d8af685cd88dedc2d859511dd7d300c5d7c05570d7ba96a2d76ba279d7666873d72ee04cd6ed09afd6dee722d6bb6150d6b7d21bd66a671ad65a1b7ad64d5a2ed643e08cd63e0555d61d6215d5f6beefd5d0b12dd5c0af48d5a533cfd54d0ec1d53c1405d52f9472d510d378d49f3fc2d455f1ffd43cf66fd40f9558d38a7d2ed33f1c81
  | 5, 19 => 0xea34e6c3e9ad3b65e968a579e9604705e95a070ce94aaae6e92c66ece8efc0fde8b189dce89eade9e825f79de81c2243e7c92adbe7a19c45e76c3afde75dd671e7351db6e6fcf45be6a3f35de658906fe6546c8ee63f7156e6036340e5609c5de55b24dde559c5f0e5483aa8e52aafeae50da1ede4d2d959e4986f23e47e48a6e3948518e3902a91e237f4cde1b9bcfbe1a04d1ce19fd08ae19e0b1be193dbc3e1767844e16d0c13e15182dae142c413e0778d46e051d532e048b095e02142c6dffa6a62dff24ce5dfd9c3d5dfd95155dfc634d0dfa8ea4edf98085bdf216bf6df12991dded77a82ded13c76decd20d0de7b52f5de5efaedde5dcd8bde583707
  | 5, 20 => 0xf5f7ddf4f5c52ca2f5a7e25bf530504af4f725e4f4d8b38cf48e2884f4486bf2f4088a82f3febdf8f3f4a1eef3d58ff9f39551c5f2f9f408f2af7c28f29f5017f26b0a06f264a181f223f341f1ec08c5f1d75b2cf1a417c1f1652678f159cb6ef14b04f8f11b9785f1094de5f0fe790ef0d1026af0659636f0386e00f0261d8befb842f0efa40ba8ef76dfd9ef5321c2ef1fcf1fef19811bef093152ef07bdbcef032629ef020472eefe3bb6ee68386cee0047d2ed7fa8e3ed71ba55ed4fe5bced3691e7ed19c082ed16efb2ecfc02a5ece42d88ecd974e5ecbed980ec5c4922ec456239ec23b5b6ebf50b96ebbc0119ebaab3b4eb5dc646eb2cc73eea848394
  | 5, 21 => 0xfee55da4fec00a77fe9e4474fe84b971fe4d9e16fe4bd70efe0663f2fdf19284fd6aff3bfd4790a6fd47352efd1f88aafd1a9f85fce5ef58fcc2fe2cfcb54431fc85e3a6fc7c52e8fc66ac9dfc295d5bfc0a658dfbf0db44fb785107fb750ba6fb60cc8afb505b8dfb414c42fb32e4b6fb09f47dfb0623c5face372cfabd686efa9f732afa883cb4fa850830fa79d828fa71e821fa706c01fa543f65fa47539afa2a19d8f9edbef0f9c51b61f9aecb79f983b07ff90be239f9095db3f8ec40a2f8c49e7ff8c1bf9df8643c5ff8481775f846b1a1f82e5416f7d2527df7c161ebf7b470daf7a71adcf743ebe8f719ff99f661c13cf61b9c0bf616cbb3f6039c3d
  | 5, 22 => 0xfff95ab3ffe692bcffd0026dffc35768ffabc88eff4b6a47ff369ec3ff012ed7
  | 6, 0 => 0x92c728a09276523090c8210090796250881472908656c2a085fd5a6085cecca08425a3d0804265407ff205707cecfcd0795c0950757b3f90708723506eae77706e0ef3c06ada57b066b7ce4065e28ab0658a6b0062a92320623e2d305fb8c9105d4d86f05c092120566414f0551f826053ff4f80468f75f04618c3e0458d40a044a76d50445a046041eb27603ff7e8103f3e906038be1c9038420d20365d65903580394032df1080327629f0304908302ff500a02e952f202bab77a029bc833026b4288024ecfca02397f4a021acd9b021146ca01c23541017a8b8c0173411801719af3015e2e0a011c60a9010dacdd00bf70ba00a5890d00993099005be59c
  | 6, 1 => 0x133e03fc1326ada51311d33912f44c1b12ec62dc12d8e15b12495b5912184d6e11d0c97a11cc8e3711a5f73d10e3ee1610ce9c2b10c0941310a8cc5610262df80ff52ef00fb63d250fb13e420f8869910f61648f0f3661320f26035b0ebc3a320ea3dc890ea00dc20e58a9fd0e572a460e3d20500e310d2b0de0dd950dd0031d0d9ff5990d8d2e140d595f530d4be8910d2e66390d28ef470d120ae70c51f1ec0c3d23900c11a2fc0bf01b7f0bcf80800b8a289e0b5cba0f0b5921790b2a197c0b20287e0b0ae2730ad108d80abdd26a0abdb1d80a7f2be50a7c10cf0a4f965b0a0ed7b90a0a754a09ebd21209d6099f09c8a762096550bd0944461d0932ad82
  | 6, 2 => 0x1d8a274f1d7b9c641d70b7a61d5f1f0b1d5817601d3543331d3301321cd9d41d1cd430061cd3fb931c5833ac1c2b91e01bfaf8f51be7f8f11b9345891b616a0d1b2336241b0edbf71a97ee6d1a7ac4b01a5c03b61a4ca6e019e165e719de084b19c21c5319211fba1904b6a418d0f23418bd09a0187d4bce187169a518674ff3182f5a9a181c05f817f880f41777e3da171e8e5116e11384169033b0167b2a361675d0fd164d00d8161b51c11614bd50160862c21606617e15d5627615c7fb3815b7c9ea15b3777a1520680914ffb08e14d5c95d14bbfaea147d4920146df2b714691c28144d23e0141140b113f84ed513e1e8cd13b8406913b469a71370a182
  | 6, 3 => 0x26e50d0f26c1a88226b478cd26af687a25ea48ac25e27ed325dcab1b25a2aa0525686b29252cee75252c3afd2529cf2d251907392518b74924c5070d24939d32248bbf1a2474b3f5246db699242c4bb723fa2e0123c6833323c5c6802394dbda236a5ad52350eb2c233a1b87232cbba922d04e1222bd7f9b22b7b585228f3ce3224fb614223801bb2228964f2228958c21bc0f7921b99f9d2186863b216c978c207e6375207d14af207821f3201e6a521ff21fe41fd327d51fcccb411f892b981f5925471efd7a611edd7e361ed416cc1ecceecb1ec0c22a1eb61a391eb258871eb125ba1e9d3d261e8d83131e4a192d1e2d61cf1ddce23a1dd968d71da44b76
  | 6, 4 => 0x321df5c432197c1831a80ded3191655b3182f5e83180265c316ad249315af40230f994eb30c218c8309e3f6e3084a535307f172b307b20c2305e034e304eb647303fb337303b4ff330146a7a2fc922ed2f8ded842f2826542ef6aee62ee290a82ea0649c2e4d6e412dfe26012dd170b82db3f0242da3d0452d9111c52d8c3d642d89c9412d7245e52d5384eb2cdb44e52c9ddb2e2c4877812c298d462bf7e9782ba2c2622b96a3a22a789da529e8ef6729e43b7329dfe90329c5092e29b92e40295d04ec28f4724628e86c7328b0819828891898283c67b0281d0f6f2817521f280370ec27882bf8278524fe274652e5273e44c227123fa026f82b5026e78132
  | 6, 5 => 0x3c2c3b953c2bb8c83be6b0a23b856acc3b6b4b523b6a2d3b3b5b77803b286ba03b07e3ae3af73d593a9ae2793a7d8ceb3a586abd3a4f15643a41831a3a083b2739cf3b5139ce784a39b929b739b129b039a8c7c4394903aa393b97ce3907cb2b38c570de385c86e437f9c73637f6128937aaffe9375b8e353705018136ca673136be0468369e1a453681ce4436592b5735ae4cb3359ae65f3589534f353c831b352557f1350faa3434e1ecae34d5a15434c57109346ee1de3459fa433409ff2033fe23ca33c8943e33abf7b133a35d753396f5bd339423aa333a4c21332a7f1f330c6d7e32ff06fb32ed33b332e6bf9c32a52d4f329adeda327ff2a132795e30
  | 6, 6 => 0x46d06b6c46b1e774466509e84650dd66463a6cac45da399c45ccc2da45bdf29045bc2f444547f8d5451b32ab451576f945107b9544f5f8bc44a4a9a6448e439e444ff18c4446ecc0441725d543e364e943aaf3c54373110e4353a0c6434decc543306c31430ffc75423ea8e6420c1c404201a07841ee819d419ee847419048e7418d5c59414d757d414b5a0a411f3e6f411d78c040f83e1240cba124409444424091c789409155b5407294bb401483203fdbfbbe3fb0e5293faeabd03f95b07a3f894c7e3f36f9fb3f2806a83ef36c333ee6720a3ec76f313eb6aff13e3988e53de9876c3d8a7e9e3d8976753d736d403d63839a3d223f5f3ce266873ca3a356
  | 6, 7 => 0x508f7a5c505c374d5044aebf502f1eb1501098914ffc27244fea1d724e9fa99d4e9d80844e9a2aac4e97b1174e893d0b4e85c3a84e5bd0ba4e52f8b54e45acd84e2d804f4e26ebde4dff576b4dc28b9d4d8bb0924d808ad74d71f9744d0c062a4cdd79ff4cd839874c6505174c62aec24c6215484c470fd34c3543f04c2c72734c1ad3d84c0a56644bf606e24b2f9d104b1d88fc4ae0d4bb4a8c26414a82d29d4a7c03c74a6e77244a48afcf49dd143849dac67449bae846495a244b4950397d493dea184929a69f491fd98248f1e29248b9f726486d7fa747e480d947e1077647ceb5234791c5ee4766bdaa474b11a8473d147b471dcf6b470d903646dbcea5
  | 6, 8 => 0x5b08402e5ade58fd5ab444b15aa7bfc75a8c90aa5a82bf615a7ab85e5a5ff9c75a3a40425a2ff33f59f9f9d959e2e08759d2667e59aeb56358f3fa6458becece58b8870858b3b079586708a5583486c958178a6f5812b3e057916b5b5788984d576afdaa573cfb2e56e79bb45699bb65568d498d5619b891560dd1c255f9eba955ef10c855d882d655685b1354b3760854ac6c2954a95e10545ab3695459e40954462e9853a77152537270e75366037953547831531963d25307723952d8538252d4f05d52c357c252b701de5265fa6e525ee294521a129c520581da51ea89ea51a8b7a251a864c7518b57bf5150a8e3514e6cb350ae3b5650a8cb8050a5782c
  | 6, 9 => 0x641c25aa640d97c563cf74c263ab61cc63a1b55b63831814635c4473631eab1d6317db7463141d7a6303636d62b6959e62b0d6556288e158628882376277f6206260c34c6254b594623e14e26233790d6220f6c5620213e561ca7c3661a35d1e6186d2716104b5f960ab8da06070df0a606827d55fff4eaa5ffc89cf5f7220e55f5990455f48742a5f1e43f35f1dc39d5f0d46445ebc8f3e5e98e8785e6fde565e61af6f5e4ca52a5e3a34e55e3673335e0ee18b5dc0a5215d5916155d404ae25d3e77975cf51f285ca5cbc05ca27d795c97c29a5c79eeeb5c58163f5c10f2625c0de4495beded5e5be3ad045bcde4b55b794efd5b361aaa5b305f755b2c6ff3
  | 6, 10 => 0x6f265fa86efe234c6eecf4856edd47176e9211f76e5a87dc6e247f486e2441e56dfa5ab46d98cc556d38e56d6d0489b76ceba85f6c67a3c06c1637726be53abb6bd796d86bd2c0496b9877a26b6a66e26b5372b76b369a3f6b31c3b06b26dd0e6aedddeb6adaada16a862fba6a28e83669e39a5d69ada8f4699167cb698d5e19696424a669634b9a6940b2946932089c68fb0ad268e11f9868d5cf9968c475446872a02168516c6a67c86de06760c32867159b3c6687703a6678006c667329dd667079e865e8ddec658e477f6578a3316561aa916506551464f3bb7064c951ca64aa678f649c316d6499bfb264786a746475d26a644921b96431d15f641c84cb
  | 6, 11 => 0x7a2099f17a067f1c79e8d17f79cc3453799e8a397987176c79202cf979151e8b78ff942178e61ad378c6313b7826856477e5538177e18a0e779b7b0c7788b5fc774e1b0a7748497a7711ccdb76ee849276e5732b76cd590576c942d8768557eb7680c7bd766a61b576688a15765bf094760a95f9760343f475f453a675dbe64675a319a8757cc5037518e6d9750d6dfb74e8c559746c7ef373a6e3e6739258e17388bdf7736c66fe73277821731b106972a3253872a0ca81723390fc722947fb71f9652871ea7c0071cb994071c6c122718eee2671053fa570f75e9b70cc311a70acdb827088568f70731252703c5a73702bda32700841176f46ea896f2cf419
  | 6, 12 => 0x84e5d0f284ba84378442188583f1219883b3cd0a83522d7f82d4f90f8291771f828105c4826ea744823f130f823c0f118225c3c881dafe9481d9432a81d512ef8172bcdb815567b3813bd52d8133097a8130fb4080db03d180ae3fbd80a1936c80764d198061e1bf8057f53d7ffce7477ff6af677fe956937fe38c407fc4e92b7f60166a7f4f43097f1b05947f013c727edfa9c27e81ccee7e630bf47dcee7ee7da53f8a7d4c65667d44e9ed7d35b2137d115fe87d0d91217cf787ec7ccaf6617cc7c7097c9c8d567c72a6257c2e57d87c03ec477bf4df697b4ea9517b3881127b360c1d7b32f6e17b2c57947b060b4a7a9628b97a9619937a55e3ab7a511c17
  | 6, 13 => 0x8da179f98d887e698d4d64e08d2fa7038d07e14f8cbd9a098c71684f8c4a65998c436fee8c11c50a8c01d3f88be6ddc28bd5527a8bb645c88b939b4f8b8e71108b7a218e8b42871b8b1e06998ac8b0c08aad39468aa4b7b38a975eb08a96d33e8a6d2ada8a5babd38a1d426389ceed6c89a9368c899efc208990b983897e4f4489600b4a8929a5c98913637688e27db6889fc2ef88694e0e884581c0883e11d2882b22ed881fa14587fa23e587cd8b7187b2e2e487a84ae3879fdf5b8798d887877dd2958753e9aa86deed0486ae5a9886a23d8c869b6b99869a76c4867c16e2865c4bee86360220858c11b0857bdf06856c076f855e54488537c84485098bd0
  | 6, 14 => 0x9607701d95f408df959f0c57958f1c449588391f95877fe39581d93c9560084d951aa72494f852fa94e0bec194b96a7594970d249491ccab948ebe92948e5348947bcf93944cfcf79446bb759435706f93fd14dc93d5ee8893a69a4d93891a779338f2929334dd0893328a6c9301106592e814d592b0cd88928b8ce5927046749263bad09257979f9239a25b92332d429207dfbc91715b769141bdd1912db88d911dad1a9107b4e190fb41f690ce2b3690c1fe95907706c49054c1e3904291b4902992d8901295a090039d528fed5ed78f7cd8cf8f58c91d8f3675dc8f1c39278ee2ce048eb64bc58e9bdcca8e36fa498deca5b38dd713618dba9ccc8da33047
  | 6, 15 => 0xa16c1819a12ce2b9a0f62331a0ed11caa09dd9d8a06c74b0a04eb6d3a0171103a0134f4b9fe9a6e79fe3bd339f9675859f627fbe9ef154319eef10569ebb6be89ea1de499e49b3ec9e3d16699e3a08509dfd0ad29ddbd9a19dc93afd9db2d4f59daac0cd9d24c6f09cfb2b879ccc103a9cbc961d9c9d5f149c7f1b1a9c5794769c2bbfc79c2814dc9c26956e9bebc4eb9b0cde449abeef2b9abc38729ab4da3e9ab08a9f9a8a107b9a6feb619a6273a99a2269979a13b0689970d015992c67e9991d032498f1b953989aeed6987d6418982181fd9811cc3797f8146297f23e4a97eb235197d81cca975e1a3c973dc8a8971f84ae970dec1396ad774d9624fe02
  | 6, 16 => 0xab049e5aaa9cfa17aa33723da9d8b58ca9d88a6fa9c97904a9c8fadfa9c33782a9bb8dcda9b3f16ca9450e6ca930a84ca92d25afa92371d4a9223ae9a8e836d2a8d44127a8bef18ba8af0679a8652b32a8488ff0a8298665a81d6617a7d30bd6a7d19eeba7adce62a7aa54ffa79adf63a6bbcd35a6a51c2ea67e0d5ea64ca836a610ee80a60b8ae6a5a14636a576a76fa558b22ba546e648a52a0f5aa4ee701ea490b24aa4533eb7a42f900ba403d047a3fd089ba3f9ed16a3e303fca3aa36e1a3a94a58a3a86002a3a7b757a3966be7a393087ba35af873a2ff2beba2c54868a2ac43c0a297397ba274cad4a26474a6a23b48f7a1ede45ca1baec9aa178a9e5
  | 6, 17 => 0xb5ee7c61b5b89507b5786235b4d9f597b3b99276b3735c66b33946eab334bc0cb32f5102b32d6095b2a51c2db2338202b224e52db1d7d23bb17d7fd4b15a9a8eb1591820b1538eb6b0ed1645b0c9d09db0c6c284b0c268edb0a21563b07d46a1b0723cd8af6f43bdaf6eb04eaf53c9d2af2541f2af2254e4aef283fcaee0181aaecb0535aec7bfd4ae841e3dae59fc0aae341e43ae2a69f2ae168e0cadd74974ad89dbb8ad7e7560ad6f30f1ad149f29ace9ea39acb04718aca6eec3ac9c00bbac4fd0d0ac41866eac3e3dc0ac2b2066ac048e53abfb0422abf16d8cabe29d33abcb54aaab9aec85ab8a8bc5ab7084ecab6a3a31ab2c082aab172432ab0ee4b4
  | 6, 18 => 0xc041011fc00f0ebcbffb0bf5bfd4c3f3bfc8c3cabf96bae3bf8a3ea2bf3f0df5bf2245c3bf20900abf0d6f43befe0d53beea647abec18a79be863be8be2ae66bbe0cebf9bdfaae7bbdbc09e7bdaedf40bd3b5e80bcf6c06abce1ce48bcd78f84bccff323bcaab519bc9d8dabbc933893bc7119b5bc58fbfbbc297dccbc0167e6bbfce346bbf6c0d1bb45881cbb35572cbb2183fbbaef0d8dba181898ba0d2e57ba02d736b99d4338b97b507fb8ee492bb898dd56b87176ffb841c475b7e0f0b3b7d428e0b79bbd45b78e79f8b765a4bab73768a7b7128b93b6b0616ab690e62fb6765515b66ab86db64fc237b627fae1b623766bb622a070b61e3bbbb61a55e5
  | 6, 19 => 0xca1aedeac9f71dc3c9f28bffc9cdf581c9bdd38dc9ade8f1c9ace7e6c9a4d3bec96758fec94e8b19c93d7c8ac921ee2bc90077ffc8977e22c759d21ec756d7d6c745b3e0c7437e42c73715e6c72311b3c701ed41c6d5942dc6d48c04c6d3aed9c6773988c63493f0c5eeb8e5c5cddd7ac589b53bc5673fe4c4faccecc4f88aebc4bd01d4c45c9427c4472eebc42e2091c4126f42c40f4b59c3e5d254c3dde61ec3768eaac337e7b6c329394fc319ef88c2ed70a3c2ba5991c280f8bcc24164b4c21193ccc1f2c1f0c1dfbb69c1cce0dac1b409e1c1a79c73c184a530c175fdc1c14110b2c1216e61c1158ab2c0beec1bc08f2279c0811a67c06d9e0dc05f1e7d
  | 6, 20 => 0xd3f53553d3f35e29d3ca6918d3c32c6cd3c0077ed3adeca3d32b1073d317eaeed2f0c5aad2d3135dd2cf594dd2b46317d25e1dc5d23cf821d1e7c81bd1bbcd2dd1a6ffc1d18bfa68d18ace25d1039acad0e72293d0bfaa1cd0044ee5d002210ccff71b8ccfe32848cfc6ac60cfbe7504cf8d1b6ccf689aeacf1c3851cf1bf316cf18e4fdceed269aced6d9b0ce9eb05ace0dc65ccdeaa29bcd98db7bcd1cef30ccfe8759ccc2bc33ccb3e25fcca3fb39cc9a604fcc8c8b82cc56c8d1cc4a31becc0d623ccbddd024cbb9ccdbcb9ab7c8cb6ba8d4cb69ac41cb5c2bd0cb4fdaf5cb4cee2ccb483e94caf26b66caf02a97cad871e8caba7ca4ca84b48aca5ede98
  | 6, 21 => 0xdf2963f3df1fc684df177e86df0656dbdf04e371de90f6c8de8c652fde5cebe9de57fc56de1ab33bde1773ddde0f5967ddf781b8ddf761f2ddd98c74dd8c77eddd5835e3dcc0d575dc9f8dc0dc4139a3dc2d8da2dad1101bdaa042b7da845f33da6f9253da6b8893da669169da64c3b0da5625b6da52a8d5d9aa9c9ed9809bf8d9687608d95b614ad93d6ca8d90d830fd909a005d8f4eac1d897eb4cd8966b95d88c844dd87c835bd83bbce2d8253357d795e6e3d6b4391bd6ad6a45d635f13fd62f5cced60e7ab6d60c2cf2d602128fd5d96961d5778802d5770f4ad572fa07d54f992dd5436c8cd5052d44d4eb5da4d4d0b72dd48f5ecdd48d2605d45d1269
  | 6, 22 => 0xe9fc7c68e9b3cec3e9a14d7be96fde15e951e2b1e94bf58fe9282ea9e90a349ae905abf2e8bb69b1e8997825e88eccc3e86ea8fde8585bd3e8200fe9e8075f5be7bdd454e77410a4e761c5f3e760f263e711370ae6f792a1e6df2e23e6bdfa55e687c6e2e62e0954e5cff3aee5c33e36e5b3e817e55c07f1e4fc18c7e4ae3cb0e492da5ce465ed47e45355bde4296e8ce3f24c45e3671ea8e30f1291e2fdc478e2e76b83e2d55ddae2cb21e3e287aabae2849ca1e2706806e266222de249d528e23b4821e23b1720e237f4cde1f67641e1a35be4e0ce72e8e036593ce0232248e01307eadffc7185dfe30ab0dfe1b766dfbffcf0dfb3d43ddf795fb5df2af48e
  | 6, 23 => 0xf3773f51f3770f2ff315c959f2f77712f2f6f83ff2e8a3f8f2dc7cc1f2b8d6b8f2a4905bf295616cf274fe43f26e719af23e0a41f223f341f220e528f1f08148f1bdb5b0f16152d5f13087ebf0f25148f0d9e8a2f0d4d936f07da80bf06cd1f9f0468399f03e26fcf03c01ddefd2a1c3efd0b9deef5321c2ef498f59eec5789cee80b1bfee62b411ee61f0c5ee396f50edbf7e4feda36f03eda1af64eda060eaed386197ecff9750eceec67becc45cd5ec94cabdec67fa68ec596e5fec3ffc71ec25a1bcebf51ee6ebc2586cebb26d4cebabd8dbeba196f5eb7e8e9ceb57be99eb574f7eeb3920e6eb37fa22ea9da106ea899a93ea5bce57ea48409dea36db3c
  | 6, 24 => 0xfdcaf63dfdc187effd7ba735fd77d00efd36a623fce5ef58fcdd6e70fca36931fc8f05a7fc4254bffc141f36fbe2aa0dfbaa1398fb84ccb9fb64177ffb524be5fb41254efb22832cfaeaaabffac79591fa728f32fa6f5757fa2ab8bdfa07d94df9d00a0af99c3344f935f035f904e20ff8daae39f84df3bff810b207f80426c7f7d77389f7d5441df7cc7042f7b1ea2cf7a07a1af7972928f780e6d5f77ee79cf70d464ef67faaccf67b88c4f60dac91f6048113f5dea34cf5ae51f9f5a3ac71f589827bf563ca6ff55f86bdf55e3373f5577994f541565df540c5d6f530504af508eef8f4e01087f497fd62f4925bacf48c7e6ef3cdaaaaf3a75704f39382ad
  | 6, 25 => 0xffe05e8cffd84a64ffb96c79ffa3ebfcff090c75feae7608fe81d91afdfafcc8fdea5c2e
  | 7, 0 => 0x2c4877812c18e5692b7939922adb6a2a2acf4e2b2aca779c2aa0cf3829dfe903299f5f7027797ab826e50d0f260be18e25f3c55f2476f5f6245bffc02432575c220bc5662169762d21649f9e20ac4b22203987721f67255c1f65d2121f37eee91d7b9c641c2b91e01c2883c71bc5544f1a901e0919da4062181c05f817d2f66717a94e03161143ed15ba0beb15b3777a15862d3b14137979134e83c4125ffa720f63a6900eb3e30d0e72666b0e6d1e690e5af45c0e310d2b0deeed580d6ebd470cc750e90bd6e5ff0bbf8ee70b865eda09310292090c821007ff205706a72c5f05b8ae9c058c315d0489176f03b23b3d029e0a340259b6e901dfea1000591830
  | 7, 1 => 0x533c5b1552e18de0519c681a518fca9750fd74fb505612b14faa48a44f79499c4e27f7354e066d0d4ddcc4a94db527d74bc13e3c4b9dde8f4b74362b4ab1230d4a19b3304a002b7b495a244b48d48d6a48c860c947e480d947e1077647833b0346dbcea545ef979044c40fa444a0950f43fa8ddf43e5a6ea43c9baf242ab7d4b423806914117d9d840d17e363f6479383f2806a83e7591563e70bac73dffed743de9876c3dbfdf083d45a29b3cfbeaba3aeb8cb53aa69dd83a63065a385ec8e53794ccb3373604d83591c73d3527c71d34c5710934c550773483af6e3416765833179d5931a80ded3060454f2f4793972dd9fd012db806ed2d67b4132c72e127
  | 7, 2 => 0x7cdff2217c6681337bd9fea57bb056417bb003667aac864c7a007ffe795292f67797f180766ca3b6754cefe07493c4e073f2fc8a7361c2ea734caeea73277821727426a76fc3cde36f4f97746ded187e6d7f33c86d558b646d380ad06bac95bf6b848a006b26dd0e69e39a5d6993399b696d0a136890f396670c46a464a55690644921b9641c84cb640fd9c6640d73a763b06663634d93e6625468be61acb03861a4e52960ad68995f90f1ee5f5742815f4421ba5edd3ff35ebcee5f5e6198e25e119dbf5dd032dd5d0e41fb5d06a59a5cf4d2525bafac8c5b7c3a935b25c0045a1cbe715a1c091959d0c18c5841244c56fbfe8656c48a8d53f08e0653660379
  | 7, 3 => 0xa332f468a30732c0a30556d4a25b8bc3a1738f4da10c80aea0f62331a0379c47a01711039f150c9a9e6661649dae82859cc292439c1bdd469ab47a21997946b9990e529797b8a1759762fbd7961dd61195df357795da5ee89552906e943086d592cc13e3925c6e2e92590b099257979f91e1053f91784a87912c7f738fe0d38a8f8041d08dd713618d65df398cfcd7c28cf801338c9020d68c5c54338be91fc38b8e71108a06ed498a001e7389612ee4895ee120883e11d28747e9818715e09a868989578616d1628420fad984125e4a83863a6282c025a782bb4f18826ea744819036ec81729c49801570617ff6af677f60166a7eb2c7de7d6da2187cf787ec
  | 7, 4 => 0xd929f383d6f0947ad6a39f5ad6230240d578238bd50c53cbd3d117a3d3cad621d2dbdfc6d2b6a518d2502e8fd0c36bd4d0b1d339cfacbd5fcf7e460ecdeaa29bcc8bfbfbcbf582fbca1aedeac9f14586c72c658fc6c04e3ec303f270c1f2c1f0c1a9de74c0b515ecbf8fd7bebf67a6ecbda45c04bc957a94bc5f363ebc4a4808bb78fa15bacb92cbba1a343fb9e1b98ab9cc79abb735e428b6520438b6097297b5ee7c61b5495204b45d1aefb32afe92b2273fe4b1857134b0895a51b00c713bad958a07ac88a463ac2d6267abc163c1ab56daf5ab45afc2aab5de5caaacdacfa967b509a7d41196a74c888ca60b8ae6a5f74489a576a76fa477e773a38eb60b
  | 7, 5 => 0xff7f26a1fe6c860cfdd207b7fd804ef7fc4496c0fb11fd5bfab971d8fa4921e0f87a1212f76bf9e9f6a95330f61500dbf5a25667f4e01087f0dd32ccf0dc2aa3ee6432c6ec490353ebaf3b12ead40492eab2f7e7ea1dd9a0e8c92918e63fe7e1e4fac21be414ccf6e3d75963e3c07e07e3671ea8e2ff063ee2730b78e2496314e1e88f52e194fb80e0e05175e021f484dff08f5cdf9b2bafde77c2f7de07883cddc13115dd36efa1dd329d31dc502ae6dc3b20a1dc0335c6db9ef9beda90f8f0d9992e40d9921e6c
  | 8, 0 => 0xff13f26aebb17d13e4fac21bdf9b2bafdd329d31d55e7994cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899374a8b29113e5437d6da2187d43f9b47407ca1a6ecbae435bafac8c47833b033d56226315a71cec104786800f0260ba0d6ebd47
  | 9, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0c01030e0c0103e0c0e0c0e0c0e0ca0a05050a0a0505a0a0a0a0a0a0a0a1030e0c01030e0cf0f0f0f00000000c0c0c0c0c0c0c0ca0805070a080507
  | 0, 1 => 0xf0f0f0f0e0c0e0c103010301030103f0f0f0f00030003f0f0f0f0e0c0000f0f00000f0f0000a080a080a080a08f0f0f0f00000f0fa0a0a0a0a0a0000
  | 0, 2 => 0xf0ff0f0a080f0f0a08a0800000a080000303030303030303506050605060506a0a0a080a0a0a08f000a000f000a00f0f0f0f0f0f0000
  | 0, 3 => 0xa0b0a0b0a080a08a0a00000a0a0000000050500000505a080a0a0a080a0a0000f0f00000f0ff0f0f0f0a080000e0e0e0e0e0e0e0ef0f0f0f0a080a08
  | 0, 4 => 0xf0f04040f0f0404f0f01030f0f0103103000001030000507050705070507f0f0f0f0f0f0c0c00000000f0f0a0aa0a0a0a0a000a00000000005050f0f
  | 0, 5 => 0xf0f0f0f00000505f000f000f000f00b0b0b0b0b0b0b0bf0f0f0f0a000a00f0f0e0c00000000a0a08080a0a0808e0c0c0c0e0c0c0c00000000f0f0f0f
  | 0, 6 => 0xa0a0a0a0a0a0f0ff0f0f0f0c0c0c0c505050505050505f0f0f0c00000000f0f0f0f0e000e00c0c0e0c0c0c0e0cf0f0f0e00000000a000a000a000a00
  | 0, 7 => 0x5050a0a05050a0af0f0e0e00000000f0f00000e0c0000f0f0f0f0a0a0000f0f0c0c0f0f0c0c101010101010101f0f0f0f04040404808080808080808
  | 0, 8 => 0xf090f090f090f0900f000f000f000fe000e000e000e00909090909090909e0e0e0e0e0c0e0ca0a0a0a0a080a08a0a0b0b0a0a0b0bf0f0a0a00000000
  | 0, 9 => 0xf0f0e0c0f0f0e0ce0c00000e0c000000000000f0f0f0c000000005070f0fc0c0e0e0c0c0e0ea0b0a0b0a0b0a0bf0f0a0800000000f0f0f0800000000
  | 0, 10 => 0xf0c0f0c0f0c0f0cc0c03030c0c0303e0e0c0c0e0e0c0cf0f0f0f000000038080a0a08080a0a101010101030103f0f0e0e0f0f0e0ee0e00000e0e0000
  | 0, 11 => 0x40404040404040400000000f0f0e0ce0c0e0c0e0c0c0ce0c0e0c0e0c0000000000005070507f0c00030f0c0003505050505070507f0f0a0a0f0f0a0a
  | 0, 12 => 0xa0a0a0a0a080000f0f0f0a00000000f0f0f0f0f0f0a0aa0a0a0a0a0a0505b090b090b090b09f0c00000f0c00001030f0f01030f0ff0f0f0f0c0c0000
  | 0, 13 => 0xa0a00000a0a90b090b090b090bf0f0f0f0f0f0a08a080a080a080000f010f010f010f01a090a090a090a09f0f00000a080000f0f0f0f0f000f00
  | 0, 14 => 0xc0e0c0e0c0e0c0eb0b0a0a0b0b0a0ab0b0b0b00000000f0f0e0e0f0f0e0ce0e00000e0c0000505050505050000505050505050a0aa0a0f0f0a0a0f0f
  | 0, 15 => 0xa0800000a08f0f0f0f0a000f00000010300000103f0f0f0f0f0f0e0c505040405050404a0a0a0a0a0a0808101030301010303000000001030103
  | 1, 0 => 0xe0e0e0e0e0e0c0c505050505050f0fb0b00000b0b0000000050700000507c0c0c0c0f0c0e0c103030301030303f000f050f000f05a080f0f0a080f0f
  | 1, 1 => 0xe0c0f0f0e0c0f0f0000e0c00000e0c0030f0c00030f0cf0f0f0f00000507406040604060406000000001030f0fa0a0a0a0a0a0a0800000000f0f0a08
  | 1, 2 => 0xf0f0f0f0a0a0a0a00e000e000e000e705070507050705f050f000f050f00c0c00000c0c0000f0e0f0e0f0e0f0ef0f0f0f00000103504050405040504
  | 1, 3 => 0xf050f050f050f05a0a0a0a0a0a0a0f000000000030003e0c0a000e0c0a00f0f0f0a0f0f0f0af0f0f0f0f0c0f0cf000e000f000e00f0f0f0f0f0f0505
  | 1, 4 => 0xf0f05050f0f0505c0c0c000c0c0c00003000300030003f0f0f000f0f0f00a0a0a0a0a0a0a00f0f00030f0f000300300000003000050505050505050f
  | 1, 5 => 0xf0c0f0c0f0c000000f000a000f000a507000005070000f050f040f050f04f0f0f0c0f0f0f0cf0c0f0c0e0c0e0cf050a000f050a00f0f0a0a0f000a00
  | 1, 6 => 0x5050f0f05050f0f00b000b000b000bf0c0a080f0c0a080000000000f000ff0f0f0f01030103f0c0e0c0f0c0e0cf0f00000f0c0000f0f0f0f0f0f0f00
  | 1, 7 => 0xa000af0f0f0f000e000ea0a0a0a0a0b0a0b000000300000003000030300000303f0f00000a0a0000f040f040f040f04f000f0f0f000f0f
  | 1, 8 => 0xc0f0c0c0c0f0c0cf0f0f0f0f0e0f0e002000200020002003050700030507f0f0f0f0f0c0a08a0a0a000a0a0a00c0f0c0e0c0f0c0ef0f0f0f00000a0a
  | 1, 9 => 0xa000f000a000f00103050f0103050f00700070007000700300020003000200000000f0f0e0e4040f0f04040f0f00a000a000a000af0c0f0c0f0d0f0d
  | 1, 10 => 0xf0f0f0f000a000a505050505040504000000000000a0ac040c040c040c04c0c04040c0c0404f0f0f0f0f050f00c0c08080c0c0808f0d0f0d0f0d0f0d
  | 1, 11 => 0xf000f000f000a00a0a0f0f0a000f00f0f0f0f0f0c0000c000c0c0c000c0c505050505050500c0f0c0f0c0e0c0ea000e000a000e00303000003030000
  | 1, 12 => 0xf0f0f0f0000000f505050705050507f0f0f0f0f050f0500300030002000200a000f000a000f00f000f000a000ac080c080c080c08f0f0f0f0e0e0e0e
  | 1, 13 => 0xf0f0f0e0f0f0f0ef0f0f0f0f000a00f080f080f080f08f000f0c0f000f0ce0c0f0c0e0c0f0c00000000f050f0500e000a000e000af0c0f0d0f0c0f0d
  | 1, 14 => 0xf0c0f0c0f0c0a08f010f050f010f05f0f0f0f05050505f0c0f080f0c0f08f0f0f0f0f0f0f0cf0c0a000f0c0a000000f0c00000f0ce040e040e040e04
  | 1, 15 => 0xe0e0e0c0e0e0e0cc0c0f0f0c0c0f0ff0d0f000f0d0f00a0b0a0a0a0b0a0af000f000f050f0500000000f000a000030f0f00030f0ff080f0c0f080f0c
  | 2, 0 => 0x505050405050504e0e0e000e0e0e00a000a080a000a08f0a0f0a0f0a0f0af0c0f0c0a080a08301030103010301a000a000a000f00f0e00000f0e0000
  | 2, 1 => 0xe0c0e0c0a080a08f0f0f0f00020002b010b010b010b01000000005050505a080a000a080a00f0f0a0a0f0f0a08f000f000a000a00f0500000f050000
  | 2, 2 => 0xf0e0f0a0f0e0f0af0f0f000f050f000000c0c00000c0ce0c0a080e0c0a08e0e0e0e0e0e0000a080f0c0a080f0c00f0003000f0003f0e0a0a0f0e0a0a
  | 2, 3 => 0xe0e0e0e0e000e0000f000f000e000e505000005050000f0002000f000200300030003000300f0c0f0f0f0c0f0f0000000000f000af0e0f0c0f0e0f0c
  | 2, 4 => 0xf0d0f0c0f0d0f0c000000000000505f000f000f000f05a000e0c0a000e0c003000f0003000ff0c0f000f0c0f00200020002000200e000a000e000a00
  | 2, 5 => 0xf0f0f0f0f0a0f0ac0c0c0c0c0e0c0ef050f050f050f000000b0b00000b0b003000305070507a000f050a000f0500000000f0f0f0af000f000f010f01
  | 2, 6 => 0xf0f0f0f00000005000000f0000000fd0d0d0d0d0d0d0df0f0f0f0e0e0000f0f0f0f0f010f01f0c0f040f0c0f04b000a000b000a00c0c0c0c0c0c0f0f
  | 2, 7 => 0x1000100010001f0c0c0c0f0c0c0cf0f08080f0f0808303030003030300f0f0a0a0f0c0a0800f000e000f000ea0a0a0b0a0a0a0bf0f0f0f0c0c0404
  | 2, 8 => 0xf0f0f0f00000303c0c0c0f0c0c0c0fc0e000a0c0e000af000f010f000f01f0f0f0f0f000f050000000000e000ef000f080f000f08f0f0f0f00000101
  | 2, 9 => 0x505050005050500f0f0f0f0f0f0e0ef0f0f0f0c0e0c0ea000a000f050f05f0f0f0f0c0c0f0fe0e0a0a0e0e0a0af0f0f080f0f0f0800f000f000f000a
  | 2, 10 => 0x303f0e0f000f0e0f00d0d0c0c0d0d0c0cf0a0f000f0a0f00202020202020202f0f01010f0f0101f0f0f0f000f000af000f000e000e00
  | 2, 11 => 0xc0c0c0c0d0d0d0df0f02020f0f02020000e0e00000e0ef030f000f030f00303020203030202f0f0f0f05050000f0f00000f0f0505302030203020302
  | 2, 12 => 0xf0f0f0f01010101f0f0c0c0e0e0c0cf0a0f0a0f0a0000f0f0f0f0f0f0f0af0e0c0c0f0e0c0cf0f0c0c0a0a080800000000000000f000010100000101
  | 2, 13 => 0x70700000707005000500050005101050501010505f0f0f0f0e0e0c0cf0f0f0f0f0a0f00f000f000f000f0fd0d00000d0d0000f0f000005050000
  | 2, 14 => 0x202000002020000f000f0a0f000f0af0f0f0f0a0a0808000000000050005a0a0e0e0a0a0e0ec0c0d0d0c0c0d0d000080800000808f0a00000f0a0000
  | 2, 15 => 0xf0f0f0f0a0a0a00000000500000005f0f000a0f0f000aa0a0a0a00000a0af0a0f0a0f0a0f000000f0a00000f0a8080c0c08080c0cf0f0f000f0a0f00
  | 3, 0 => 0xf0f0f0f0f000f0f0000f0f00000a0af0f0f000a0a0a00f000f030f000f03000000001010101a000a0a0a000a0af0f0f0f0f0a0000a0a0a0f0a0a0a0f
  | 3, 1 => 0xf020f020f020f02f0f00000f0a0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x240c0830101c0860203014c040401980802003
  | 4, 0, 0 => 0x5804422040102c021f4010183c1d401018381b408068020a4080300c04401064141740c004141740c00408174010582a1440102c02134080080c12401044020540803c080e406824020440602c0c0a4
  | 4, 0, 1 => 0x80b0022a40803c0c0a40b0042a2840581808224010185a1b4118b0020841582c0c124080080c2a4058a4142840109c0c044080600208401098082540102c480e401064481b4118080c0840580414224
  | 4, 0, 2 => 0x1028741b41c82c0c354080080c2440803c32044010e01c1b4010d41c1b4010186e174080d80c3541a004141b41980408174010b8020540800802244010c8141b41882c020a40480410304178b802054
  | 4, 0, 3 => 0x24804141b401090281b42402c020a42002c0c354048080c3540102c8e4440102c884640102c8a4440110c841b40102c0c414080cc02084160046e174200b8023f41f02c320a4080f40c0441e0ec02214
  | 4, 0, 4 => 0x7804081740d02c141440113c9c3840113c9c3541602c1014405804144d405804144c420004141b4160041017416010281740112c141b4010186a1b40102c0c4a4010181017408008322440806002244
  | 4, 0, 5 => 0x803c0c42407818081740115808464178b80208405954142842a02c020a401018a61b40102c845240102c143a40102c6a0e40782c0208401144a00a420018081b4080b010144080d8080e40089036284
  | 4, 0, 6 => 0x8004085b401168020441e004421b40113c0c08401004481740613c0204401004b21b42c0183c2840782c0c0842002c0c1e4058182428408008143a41a02c0c0a40115c02054080086a0e40803c02084
  | 4, 0, 7 => 0x803cb80440113cb8044010b80a1441a02c320a408008ba0a40613c0c04405818542841c82c0c0440782cb8044010281c1b4010101c1b40102c481442002c080e40803c0c08404808080e408004145b4
  | 4, 0, 8 => 0xb124021540102c604442002c0c0a4010b802644048080c0a40102cc63a431004084d405804482840113c0861401028be1b43002c0c35401018be1b405818085e40602c860442482c0c0a4080080c354
  | 4, 0, 9 => 0x4808320a4010b8881b40113c9c0a430018081b4328b0020840602c0c6740102cbe0e42a18802044010a4141b43302c020a405818482842482c320a40806002354328080c084170040a2841582c0c354
  | 4, 0, 10 => 0x36808026c40102cd64441782c020a4010b8ac35405864482840102c843a4010ec0c0840115c023f40102c026a415818081b40102c140e4081a4020a401064141b4010eca00a434008020542002c320a4
  | 4, 0, 11 => 0x59d4080e4011d0e60441782c0c0440d0ec020a40102c0c724030d436284010b802714278ac9c044060ec0c04401018e06f43002c080e4160ec020840102cdc0e4011580830408024020a408008140e4
  | 4, 0, 12 => 0x102c0c7b4010186a174080080c7a4080b0027241b02c0c0840102c14794010b87e14408004087841b018081741582c080e4080d8ee044080080c7240102cec0e4080cc02354010040a464080240c044
  | 4, 0, 13 => 0x602c0c3541582c0c0a4010ec9c0a4170047e2840102c0c76401138087d43e0080c084160046a174080b0027a408008520a40110c6a1b40582874284080d80c08408018087840102c0c6e4058d41c284
  | 4, 0, 14 => 0x1154141b4080600c04401018101b41a02c0224434008023f405a0c08224058186a28402038362840102c148243e008b8044080b06a144012040205401018841b401005007f43f004081740602c0c384
  | 4, 0, 15 => 0x6018081b40102c840e40102c6a52401064841b416004101b401018241b4080080c6c401214080e42c1000c1e40102cc60a40109c0c3540102cc60440102c483a4010042a8440803c02354080600c0a4
  | 4, 1, 0 => 0x80080c8940613c9c0440102c100e408060320a403028362840806032044030103628405804148840113c9c124080090e0a40480414174080080c864010101c1741e02c421440803c0c3540d004141b4
  | 4, 1, 1 => 0x10040a304010190a0440602c080e4011603c0e4080080c37408008100e40102c240e40102c328b4048180817408060026c4080b00286405818088a40102c326342482c022440102c0c37401018541b4
  | 4, 1, 2 => 0x1004088d40110c081b4200b8020540102c540e4058281c2840c8283628401018141744602c020a4010180817401090be1b401004481b4080b0023742002c022440480802244279380828401010a41b4
  | 4, 1, 3 => 0x602c0c0444882c0c04408008aa0a4010b41c1b4080080c0840102c0c90401018481b40123c088e40602c020a4
  | 5, 0, 0 => 0x5804089614280816451c0e94802e0205036a022c204021e50102c08950a28081694008d5420022b81074a101b0b90e045011601604072800340b008290042e0c82836a0205938020a50102c86730228087693180d54202c0580410a0b4900414285
  | 5, 0, 1 => 0x10ec169c0228400401182194040b1c0e88ca0205818022450114416060228bc162e008114049b0580414a98178b8020454d008160144a808760b030d5404990081036a00080b0020844c0085c01392800202c020510162e0092850a9701018081b5
  | 5, 0, 2 => 0x3400816015028001606050a1016190202850a1001250023550127c02040ba9a0040b00a79404060206d1ca100782c02045058640c04142808160a0a8514040b2b90c84a020595c6a5f501160ae010428089e0b0082941a020580414a02058046a9d5
  | 5, 0, 3 => 0x80080204122808169f02051416810081050a000803c020440102d4c0452a8081662009094202f1700408a680682c0204508009480105280816011b8c140401150c036a020595c02a35000081606152008160627029404a20081142a09170046a175
  | 5, 0, 4 => 0x584402351429a0780b02051404260581808a2f538b802045011601601052860040b0089142036008d48ca0205a700235508008020a1228d804060206d4043b0087814a4005844081450129c5c013929241657008294040b2b89028a02408043c1d5
  | 5, 0, 5 => 0x102d3e01482840045700a8d404ab0580448a0208810281b51c82c02352328082c57008794044f0581814a020595c0c355080080c4e02280816aa008d541201020c02ea021d804141b50102d52011aa80950010206d4b02e0f05050a021700408055
  | 5, 0, 6 => 0x580096201022808165725811404ab3101028a02058b4080e5080093e040a2ac004af008114000205810a4802058185a0e51a02c5c010929a0040b009294040b008d55ca020580414ad5020508c1b14284004011b8c14200f0581808a0205ab002045
  | 5, 0, 7 => 0x10ec0c040f2a5c040b020394001007818088100113c0c0450102c02355b29a07858008794d00200a8c36a0205819263552c10022010f280816b5008d5404011a86d68ab30102c080e5010046aa50da8081601252954040b5901028a1001160020a5
  | 5, 0, 8 => 0x102d7001052800040b008911343c0580408a021d818081b501160ae015ba8081692008914040b008283aa400595c020a5011441619052808161900891404580581814a0205988141450102cee040a2808b00b030114040b009c014a090115c020a5
  | 5, 0, 9 => 0x2c320a1420081601052ed404010206d3aa680102c02bd508008024a52a808c401022f1404ab3100424a022c0b810145080081601122809500b008794042e498d576a0205ae8020a50580414151428085c015185d4000205890be80205ae402355
  | 5, 0, 10 => 0x600b802040ba8094e2e009ed4ca022b80410a02058b9461451600802350da840045803011404010206d7ea02059880212534008b01e0a2af8040b0081140458590043ca023a02c860450102c3243022808162e00815404570082836a022b810be1b5
  | 5, 0, 11 => 0x2002c02352328406c2e2a811586020580408a00010b8020542002c5c01612acc040b0081140406008d436a0205b04020450102c0c70022809480b0c82946c02058101ca09010046a4650595c02241428092604182ed40010010044880b4f80408285
  | 5, 0, 12 => 0x101028460ba84402040d8a14040b5d01808a400580408ae5000081606122318040b008294040b2b8646aa02228046a1b50127002040da80816012531541a020586408a02008286a1b50102c024a052944802e008794040b030103aa020580408c45
  | 5, 0, 13 => 0x2002d6a01022a68040b0084940002058b41c80213a7c02045328081601052808ae060506d404570301036a020581808bb5080085ca30a2840585800811404aa0081036a0217004841b5278ac1606022a68040b00a414040b2bb1c08a7e01004081b5
  | 5, 0, 14 => 0x59dc0204142808769f498114162e0081196a022c02c320a50102c0c2d02284004570c8d54042e008d594a0f0102c0c4251b0b832040ba808ae350a06d534022c0043ca020595c941453002c020464a80816c80081140401022b836aab3100408285
  | 5, 0, 15 => 0x11605cb70a282d3e350a0a14ca100100414a021d82c080e50101808380da8080c041a86d4048f0301036a020580408ce50100408cd0daacc040b03011404064981036a9a0102caa045012d402040da808160102331416620082850a02058d428c95
  | 5, 1, 0 => 0x102c0c04472808161925295404580f0508ca10010b8320a5080605c01052840302e008114042e0505036a650102c0c0451a02c020452a8081657009654040b5934408a02680046a1b5012e402040da8d8162e0c821404046785036a970102c0c0a5
  | 5, 1, 1 => 0x102c02350728406c2e0c8214042e00a4036a020595da83550102c020a2da8084e2e008d54040b3b0c028a0205804085b50102c083a52a808021e18075412022b86408a65010b8101450102d6201212808762e698d55a402058046aa9a0102c32425
  | 5, 1, 2 => 0x102db4010229942002030114042e0084836a0200811b21b51180802081828081601050e940411008102ea000102c322440102d6a010f28081606023615ae020581028a9a0102c02d6501290c4010528245c01023554cc0b1700584a681e16002045
  | 5, 1, 3 => 0x8008022a18280802de0206d5ba025200408a022b804e06f50102cd6040a280816061c06d4040b030d436a0b170046a2250109c0204182808165705039404570c82836a022b864081b5010ecae5002290002042306d404576e01036a02058b802db5
  | 5, 1, 4 => 0x102c0c3807280816061a8394040b008d54aa0205a4c080e5080d93e011aa994202c008114680b0081014a0b008d592285080085c016da8bc16570081140002058185a8022bb84081b5700081606022809be010205d4ae011a86c50a0b2b80494285
  | 5, 1, 5 => 0x58c06a141428f8162e008d5420092b80408a58170056e2854b808161905280808146486d4040b0301074a0205810700e50102c083507282c02041808940419228e036a0001018701b4000080c350da1005c010f0754040b1a97d4aa680580408205
  | 5, 1, 6 => 0x102c020472280802800506d404191c11836a1001044020850102c0c043ea8400411020514720b4f8046aa0205810143a50102dbe040a280816211a851402046786c50a02171d83c1450102c023571a82404010506d4040b02051c4a091700408085
  | 5, 1, 7 => 0x102dd00102280816570517d4040b008293aa10738b8020450102cae01732809480b0090942002008d54aa0205988022452c0043c46142840042e00a254043b0581814ae5010046a1b50120402350da8b8020a0d8a1404010f02836a021d82c0c045
  | 5, 1, 8 => 0x1a02cae01092809da011a86d412020301036a162482c020a501004080e0da840043b030114040b180e074a02760046a1b5013ac02040da8081601023a9556340580414a100137c02085331605c010f2840049400811420026f81028a020580408e95
  | 5, 1, 9 => 0x10b8e01437a80816a9008114040b780046aa0205a506a1450102da0041d2a68040b0089140457008d42ea027782c020a501044021e0ea808162e220e94166b0081050a02030103c1b517004081e11280816061a97d5dc020581028a020581802355
  | 5, 1, 10 => 0x1782c5c040a28081601022b94202c1d80408a020595c08795000d01601052009480b050514800b008114aa2e1a850362851c82c0204232b80040b0c82945c010206c44a0205bc80204501004141b78a8240401022954d0022c0056ea022c02c02425
  | 5, 1, 11 => 0xc00816011aa808160a12051402046486c50a1001004143550102c320a1d292416010202940002058e01c8020581048145000081635072100169f008d5404011b8c02ea021715808bb534008020a0da8400406008d542036008c06aa090127c02355
  | 5, 1, 12 => 0x20c0281b1428f85c010206d4040b4781808a022c3d0021e5010b8020a0ba80816b5008294720b008c06aa0205ad402045080245c040a2800040b050e9004010529436a02030101c1b50100408a50dabb804580087942002228046aaf30102c020a5
  | 5, 1, 13 => 0x580408227d2808761149811404ab00811f2a027c004081b50102dee010228400401022b94040b0233c28a0205bd8020457a8245c011aa808160112241420022b81814a020595c520a50127c02350da80808210a06d4043b0586414a0200811c61b5
  | 5, 1, 14 => 0x13ec02040da800042e008fd0040b00829f2a0901018020450102c323552a84004b50081141657020e850a02522bc020453002c023523282c220102089404580582828a021d80414155179605c010f2bcc200200829404160082836a02170e0741b5
  | 5, 1, 15 => 0x8009a0011aa800040b21909020027b80408a0c058189c045340086a140da9001601020294040b0090460a0217004481b501058ae010aa80816572a8d5404570090836a0901114020450102cae017e280816c702295412020081014a100101808355
  | 5, 2, 0 => 0x10b86a140ba808161902275404010202836a2e009c0de2850102c421e0a282d28011a8a14040b250514aa101b02c0c0450102e00010528080c010506d4d03c1d80408a020595dfe045013f8020a0da80816040f039404060081036a0205bf402355
  | 5, 2, 1 => 0x178b8021e0eab18040b009094722e008d436a1016004083555202c020a1428081703008d54040b008d604a02058046a9650102cd6381d28089e0b030495340d0580408a02059a4020a50102c080e0da80816570c82940401024042ea02008118a1b5
  | 5, 2, 2 => 0x102c32061aa840042e00849420360c91408a7c0102c0c045000406c0602202c020a120a14800b008c06aa02008120a1b5001241601052000040b12051016010209050a680102c025950100408c90ba80a08010506d41202008c06aa10010b802905
  | 5, 2, 3 => 0x102dda041d28406c1902119420022b86414a000102c0c354058189c04142840305700829430020082836a100c15c020450c00802040da808ae0a0a06d4ca02008208ca02058b8030750100410300ba80004040706d00404180502ea020595e0c045
  | 5, 2, 4 => 0x5a7c0814142808160105431404060202836a022c02c030b50102d54190228089e4e008114050a0580484a0205c246a145048081601052840040b030d5404067f01036a021d988020a50129210011aaa6804011a86d4040b0205192a9a0102c024a5
  | 5, 2, 5 => 0x102c5c016b2808ae010906d404d00081036a0205c40020a50102c0d0f022c38040b008114040b408046aa5805804142853e04004060228081608180514042e008783aa582015c021e50102c030d022808160140029404ab0082836a022b805201b5
  | 5, 2, 6 => 0x10d428460da840580b008d55a4020580408a0205ad43204500100160105200802048886d404190229436a100101028c9534008027037a9b4040b008294043b1715808a0004808020a43000408460da8002002030d509e0b0301050a0205804141b5
  | 5, 2, 7 => 0x102e280102280004010506d06c0b1744c08a0249004141b5048081606022808160105039416012529450a0200812241b508008021e0528400408180514040b21810a4a020c804141b54d00816015ea80816ec008d54d02f0580408a022b954081b5
  | 5, 2, 8 => 0x2c02241420081604070954042e008ddaaa028b02c023551b0081677022800202c008d50b00b0301050a6d08008020a508008020a0da8cc040b008d5404060206e2aa0205818090c50113c0c4e0229005c011a86d4040b2b80512a022c07860145
  | 5, 2, 9 => 0x2000408300da8406c2e8981142002008101ca0205a64081450102e3001052808171700c2d4040b00810f0a0205818141b50002404060220085c012506d4040b0301036a0281804081b5058b8020411280802044b06d556343100408a020580414f15
  | 5, 2, 10 => 0x2002d020102280802358d86d4000203010368020c810141b50102c0c0a0728081601052954040b0217d4aa025202c02245080080c040f28406c9f008114051a0082836a020c818081b50102c02048ca840045700a254040b2ba1c08a570082836285
  | 5, 2, 11 => 0x102c54300a2808a22e280e14b0401707828a3905a7c020452002c22011aa80816191c259405090205036a02008c0a61b50102c020471a84004060206d420361701074a02058101cc550102c080a0728d0162e008d54040b0345008a0001018141b4
  | 5, 2, 12 => 0x80b002040f28089e0b2701146c581700410a1001018080e50104402350da8080270231bd4040b03010f0af30118802045010581601052b9404010206d404810081036a0b2b8646a28508008ae87022824ae010205d4d03c058046aa025218808145
  | 5, 2, 13 => 0x80b002040da80a40010206d420024f8046aa0205804849d52002c021e1828bc1601021194040b7d80408a020c8c0701b50102e3e011aa8081601024794051a00811e2a025402c081450102c02218ea8046a460d8a142002008294aa0205c7008145
  | 5, 2, 14 => 0x89e4e022009da010206d4162e0c82850a100480408465080082c0105280802049086d534020581074a000102c02594013b002040da8081606052954b0010f0c050a020581808a550102d64011aa8095662008d5404580580448a021da4c08c95
  | 5, 2, 15 => 0x105816060229a0040b518514003c058044280205864141b50116016430228081601122b5466020081036a6005a7c023550102c6a145a280816350a2954040b3b8046aa0205818085f50102dfc01052809da010506d404580f05236a02910046a1b5
  | 5, 3, 0 => 0x48093e010228081619020394040b008d646a02008282a1b5011605c0102a80816573b811404580887828a101b0b802a350102c0c0412a840042e0089146c01021182ea0205bc0020450116150010f2808ae010505d4040b4a01028a020b02c0c0a5
  | 5, 3, 1 => 0x102c0cfe02280816040a2fd548620081050af30102c024254d008164321282c022a180a14720b0081060a020595d4c3550800816040729a004012106d42002008118aa000102c140e42002d3e0102280816b249811400020c82836802058a4020a5
  | 5, 3, 2 => 0x102cae902fa809560b008294040b9280408af5048b8020450102cae0148280802049206d480110081036a022b804481b50127c02040da809fc04234554122e020502ea1001410020a50102c02fc52a8d05c010206d404013808436a2c0102c6a145
  | 5, 3, 3 => 0x58440814142808a22e498a94040b938046aa02058b8029e50102c8a350a2808160a1a85140010010101c8020595c02125340081619052a68040b00a8d4ae190206c50a021da6526045010046a460ba80816061a8514042e008224ca681e004081b5
  | 5, 3, 4 => 0x8008ae0148280816572a829430020581814a0205ca0020450102cae55022860040b03011420020301014a028f804081b50680816012528094e9400c7545e2e008d436a020586414a550102c320452a8085c0102875404582b8043ca020580414845
  | 5, 3, 5 => 0x8160a2fa04004d0008114043b498a860a60058046035501004605f0da808169200829416011aa9450a0205804091250000816062fa00816040a2b941e02058046aa970102c02245012c802040da9946c2e00821420025580414a100149402045
  | 5, 3, 6 => 0x5a5002041428081601024a9404ab0581814a020205036b450101028a50da808c4010506d404770081036a025582c0c045058b8020494a840042e00a79404a72b8063aa020581809155010581619052900162e008d54040b708114aa100115c02125
  | 5, 3, 7 => 0x102c0204812808160102259404010210836a024f8d4281b51d82c0c0414284004350a1194b0110087850a02170046b2c50102c020495a840042e00a814800b088043ca0200b3c6a1b508008320452a80816b502051404a717004e0a020595c03075
  | 5, 3, 8 => 0x1160021e57280816d01a851404010248c36a0205bfc0c0450115c021e0ea9a0040b00b6d420024900414a022b804381b50102e5a011aa8bc1681008114043b0581854a020595c324251c8b802040da84004572a8114040b1700494a02058b808445
  | 5, 3, 9 => 0x798095e010228087606270115ae02058046aa0205a480c0a50102d240602280816061ac7542036170646aa0f0102c0c355010b802a30da8081619030294040b8d00414a020595c02d650d02cae01052808161903011404ed0c81036a1a0595c02045
  | 5, 3, 10 => 0x9780816010529a0040b00a2542002968046aaf3012c4020450102c5c900a282c0c011a8a1420020581814a022b864081751600808140da840042e009294040b5c80520a9a01004141b50800802044b2808b0b5008794040b9700408a022ba98081b5
  | 5, 3, 11 => 0x300b802350da90016040a1194040b358046aa10010640c045080d832041829a1ce0b00811404060205036a02058b8241453280802081828081681008114040b9881028a02058b802bd504808081423282c8a011a8a141601050d450a101b0ba60045
  | 5, 3, 12 => 0x580408ae14280816012106d53402058646aa02058d4290250595c0c0a142808020a0d9fd430020586414a00080080c0a4000081629052060040b0c811420020c81014a020595c32085080600204052808b02e0f051404450205036a0202028281b5
  | 5, 3, 13 => 0x102caeff09280408a50d8a1404011ab2436a020b18802045001801606022008760b00891420024080408a0205cc802355012ac161905280816570ca414cc0b170046aa0f01004081b52c1005c015ba808ae012506d416570081044a020b02c02155
  | 5, 3, 14 => 0x8008ae1904282c0c041a8a140427008d48ca020595c32125200b802040da8400411008d54202c0c80408a02058b832445010ec02210f28400401051b1416b50081050a02538ba3a1453000408300da80816011ab894040b910046aa020b188020a5
  | 5, 3, 15 => 0x10b83c140ea88c040b03011416d0008d450a021d82c860451a02cae011aa9a2680b0081140451173443cb330102c0204501160ae190f282c5c0102135404301a85036a58200043c46500008162e22200004160085500002009083689f008d436285
  | 5, 4, 0 => 0x80081619052840300b00829420180580408ab00102c020a50102c14140da8f0040b00829400020586414802288b8020850102cae351d284004df008d54040b4906414a0205804153657280816350a280876931a9194040b0f02828a02174d4be1b5
  | 5, 4, 1 => 0x10ec02081828081657008914040b8186408a0b17004242850102c86011aa88c2002030114040b009094aa34058b8020a57700816011aa8240411008114040b009c042ad701004081b59b82c5c0102282c5c01480a15340205804b2a0f01018081b5
  | 5, 4, 2 => 0x400419052008162e00ce5400100c0041480205a546a14522804081b14280020180081100002050503680102028362850102de8011aa8400401050556700b170046aa020595c485f50102c020492280816350a485404010242c36a060081036285
  | 5, 4, 3 => 0x680816011aa80802045285d4162e0205044a3c0102c0c0451782c5c011aa994042e00a19404110081036a54058b8020451e02c02045a280a760b008114040b2b86454a0205804093a5011ac02040daac02002008294040b1702874a0b2b86414285
  | 5, 4, 4 => 0x581028c914280802047106d402301a86c50a00058186a284330b802040da8093e011a85d40401380c0dea02059dc08a55080245c011aa80956620082954e2e00c7450a025598802045118405801022840045700891420024f80408a9a01064081b5
  | 5, 4, 5 => 0x102caed31aa82402042305d45e0b0081060a020582828a55011605c011fa980169f008114040b3100414a02059ac32385010ec5c930928081677008114040b008c0e4a020595c0c2450137c02040da80802211a86d4040b0313870a02058189c355
  | 5, 4, 6 => 0x3400816010929605c010f089420090081060a029e82c0c04532809be010428d0ae010206d5ba025580408a0205a7c6a1450128816010528f0580b00811416010f02850a2e008783a2851b0b802350ba9a0040b00a41404350a46c36a020595c093c5
  | 5, 4, 7 => 0x102c021252a84004770081142002008c0e4a022b810741b5078081604072b74040b008294040b1715808a022782c0c3850113c16061aa8082c0b05051416010506c50a020580520a55a002c5c010228081657008714040b0082a7ea0205cf8020a5
  | 5, 4, 8 => 0x102c5c240a28088a010205d4040b2ba9814a020081014175080093e350a282c0204070a14040b7d81028a02058040942501160021e5a2808b0010f2954040b2800414a0203004081751b00408300ba80a82010206d4040b560046aa1001188020a5
  | 5, 4, 9 => 0x102c020a50a809e8010206d4d002538063aa00010b8ac0440101029210da80886010206d418020581808a020595408a551f1605c010f28341601022754040b3101814a0000828362847700802040da8081662030114920b1700414a02173f86b155
  | 5, 4, 10 => 0x102e4e0102282c0c040d8a14040b020518aa0217004101d5178b802040f29001657008d5404ab0580484a0205954020a50d0081601052808b00b030e140458058186aa024a0046a1b50102c0c010428d81601040c1412022b8046aa0b030103c285
  | 5, 4, 11 => 0xa18bc160102280802041206d40457008d436a020595c024a50100460350ba80817040505141a020081036a02498108cbb534008021e0ea8406c010232545e2e0081036a1001004f4305013f808308aa80948010506d4d0020586484a0200828366f5
  | 5, 4, 12 => 0x4d0081606052840040600821420c01700408a101b0041030505818080e1428081601054754040b0300424a0205d10020453400816016b280816570c8914040b0082920a0205804607b516008b0010f2808165003011404010509036a022b8d4be1b5
  | 5, 4, 13 => 0x102caa0602280816010505d4169f008d450a1001114020852002c5c010528301606008114b0400580414a0205a4802425011600c010f2840040104029404062701036a0205d140204500018081b142024042e00829400020590c6a80b008294a285
  | 5, 4, 14 => 0x102cae015ea80816015ea75686020580408a10010046ac950102d6419022808172d00811404ab3106408a0227818081e5080cc3201022808b0010506d404ab0582828a020595d2014501018081b37a8581601050a14049f0205036a100115c024a5
  | 5, 4, 15 => 0x8008020a0ba83c040b030294040b030123aa0205988320a5058b80224142808b0570f05142002180d428a0001004141740102c02761828084e9f008d5421471700408a020595e8c0450113c0c040da8bc1611008114040b2b84828a0205b4008145
  | 5, 5, 0 => 0x10b802b70ea824042e1a851534020090836a0205a48141450800a5a0102280802210f06d4043b4fa4c6aa000102c0c4240100494a50da8081601052f1404572581036a0205804481b50102da001482960800b03011420020301010a2c0102c022a5
  | 5, 5, 1 => 0x2015c02040daa5c040b030d54040b0317008a02059ac020451b0ba60040ba808b0060206d560023100408a0255abc020450102c0204a4280802700506d65e020580484a40058b86a1450580408c51428081606008a940462008126ca020581808175
  | 5, 5, 2 => 0x80b0020404280816af008294042e1a85036a0205810290250102c08144b28085c01028794040b0c94014a025c8046a1b5012e0020a0da80004011206d01657008109aa02008788c1d505c10020a14280816430206d404ab5880408a090100408c95
  | 5, 5, 3 => 0x8008d60102280004430206d020020081290a0200811921b5015241601052808164e020394580b008102ea4005810601450102c0cd10228001604070a102002030102ea022c15caa1e50102d620105282404041805140002030102e89a0102c320a5
  | 5, 5, 4 => 0x102c0c0430a8080c700206d5560b0082850a0200820601b50595c0290142800040b2a8290d0020580448a0b03010142854f804081b142800040b0302100427008108ca0252188023550102c020429284004062e01140509008d436a0205c88020a5
  | 5, 5, 5 => 0x102cae1925282cae01090a14040b008914aa0b68004082850102c0204a62808b00b03079404b800811e2b4b17004081750803c0c0102280058010205d0040ba501808a340595c020a51b00816061aa8084c0b02039420025780414a100102c0c085
  | 5, 5, 6 => 0x586408a5142808166b1a8514b0570087850b4e010b8020850109c02301aa83c040b0c8115ca020581028a0205a04081454b808020a0da8089e0b02039404a8058046aa10160040817501144ae50022d34040b008114c00b0880408a022b8646a1b5
  | 5, 5, 7 => 0xb01601042544040b00811405500081036a0b2b954082852a02cae01022800200203021016350a11850a000102c0c1240102d3e01a7a82c0204230894040b2b82874a02058446a1450114416010528081657020e94040b2b80672a58200043c305
  | 5, 5, 8 => 0x301606022040580b02051400022c0183c80205c880c045580081601212808163d03011404160580448a000102c32424
  | 6, 0, 0 => 0x580085c010206d9e6100115c020460102e9520008118040b6815c023561e0085c010206d800020581029215631a0040b00811800020590c02045010ec02042306d82002173f8020464d0081662008118d00205cd402356000001601050a10040b4f804091d63400802041a86d80552058b802046
  | 6, 0, 1 => 0x11601601180e18045805804603560102cae01023e5934020580408426000085c01381bd4000205a50023550102c0814a991983002058b8020a605804081e180a18040b0092808a560102c5c50008d583002058b8020460102cae2e050518200217004080a6080085c01021e9804580595c08146
  | 6, 0, 2 => 0x4b808169f008d58002f058b8020450102cae19008d58203617004080860127c5c010206d8040b00810421b608008b00102119800025202c020a5058b802041d0a181601020c0362860102c081e0a46d8040b17004087b6000b802350d8a152e020580408a564d008162e008d58042e008106a176
  | 6, 0, 3 => 0x102cae2e008498040b009c0084660102c5c041a8518040b28004083061b02c5c010205d8000205804142450000816571a97d4040b17154023560102d7201020d5800020580408245000081657008d54040b02052361b600034040b008114040b4915c02356012ac162e008298040b2b8b802906
  | 6, 0, 4 => 0x408300d8a1404582b8b8021e60102caf35008118045700810141b6010b80204a986d800000581808284012905c011a86d8040b008108c1d6014f45c010206d8054905bb4020463002e082e008118042e008d4366f600040122e008114040b8015c02046080081657008d5804577f004081b6
  | 6, 0, 5 => 0x102c0204232ed8045782004081b60102c5c011aa4182002558b8020460000808148d86d4040b2b8b8aa0464b80816fb008119480b2b804082860102e082e1a8518040b5d004084663400816010f0d58040b173fc020460000802041086d404a70595c02356000081606270114040b1706408a56
  | 6, 0, 6 => 0x80085c01040d580401020c0366f6080085c041a85193010010b80204600008b00b008294040b17004ec046080d85c010205d8040b490b8020a6000400457008d54000205a7c081453400816011a86d8d00217010281b60102caa01020c18040b170046b1d6000d85c010205d4040b17064020a6
  | 6, 0, 7 => 0x100526042306d8043b17004086f60480816570081185c010207836286010ecae62008118040b17418020464b8081601020298040b170046a176000089e0b030114040b17554023560102cae19020d58055417004081b64b80816060081186c0205a7c0235608008162e008298b040058b802356
  | 6, 0, 8 => 0x2c02cae01020a18040b2b804081e6012acae010206d82002490b802046080085c011ac758040b2b804090c60102eac2e0081180401020e08c1b60100408352306d8d00205804083a60102c0204184758042e00811841b6011605c011a86d80068010046a1b50102e062e008118040b17004e01d6
  | 6, 0, 9 => 0x328081601021198040b2b804081b60102c02041805d80002170046a17500268040b009094000205804421e50102e2057008118ca025d0b8020461b3d4162e008d5800020580494a550595c5c01050a18040b2b8043c0a600040042e008294b0400580408306080080204040c180002173f809155
  | 6, 0, 10 => 0x40b00891004a405bb4020460102c5c191a8518043b0580408b46010ec16010229592e020580460356010ba60010205d9340217004081b60116002041806d800022c02c0c045080094e2e008118040b17005a2356080085c011a85d8040b2b804141b6000240457008115ce02058b802046
  | 6, 0, 11 => 0x10b802701a86d800022b804081b508008162e1a8518042e7f010281b60000802041805d4040b408b8020460116016810081180559058b80204601248ae010206d8043b05a7c0235608008ae010207980002058b86a1450102c5c040a561804570c804081b60102c5c010255d8000205ae402355
  | 6, 0, 12 => 0x5c105c011a8a18040b174d408146011601611008d58ca100100408466010b802040406d820022b804081b6ad008162e008d58042e008d4361d60102c02d1020c18200200810601760102c5d4a008d58040b08804081460102c02046c119800022b804141b5010b8aa010206d8040b0c80408c96
  | 6, 0, 13 => 0x81601040c1420021700409576700081645008118040b008d48c1b60002d3e01020a14050417010281b60102cae01023c58d002008103c1b65202c5c040a0a1820020580408c960102c3204180518000205c24023550102c5c19280e1804b8170046a1b600000040b21811004a7058b86a146
  | 6, 0, 14 => 0x102e442e008d58045805bb4020460102e9401020c186c02058046035634008160102275858021d82c020460102c5c010256d82002058041030601004e0041806d8200205810601462c1005c01020798040b4fc200235600040042e1a85166802058b8020460102e305700811804271700408356
  | 6, 0, 15 => 0x102cae01022958043b05818020460102e44010248d8043b1724c083560102c5c01025758051a2b804081b6000400401023254b04017004081b60025c040b008294040b22804083a6010b802040f05d8040bae0b8081460116016010f0c19c00205804084660000816570c8d54d0020595c020a6
  | 6, 1, 0 => 0x102cae9f008d58001001004103050102c5c040a431800100101060145010ec1645008118043b05804080a60102c02041d1199340205ac4020460102d02010207580002008d48c1b50102c0814a9c858040b2b80414a5604808162e020518040ba80640204601290169f008118040b1721c02046
  | 6, 1, 1 => 0x8008ae01022958040b008106ab460102c02041aa958040b84804090c600024042e020514040b17010281b600008162e0c829404160595c020a601144162e008d5804160595c0204600008b0010f0c152e02170046a1b62c02c5c040a0a18040b170103c146010ed742e0081192e0205c0c02046
  | 6, 1, 2 => 0x10ec1601180d58040b84804081b6010b832040a06d92e0200810601b60102c5d5f00811800970102c0c04534009480b020518d0020580408a360102d3e01498d58042e00b44081b60102d3219008118d00205c1002356058b832011a8a18055e058b802046080085c0102219820021721c02046
  | 6, 1, 3 => 0x80087601021198162e9a80408286000085c040a06d42036520b802046011441601020c1820021700409366799a0040b008118d03c058b8020462c100162e0087992e0205c24081462c10016110081182002170103c1460102cae2e0089185cfe008103628601160169f0081180427058b802356
  | 6, 1, 4 => 0x102c32010208586c02170046a1b60102cae06008298040b2b988023560102c02352f9198161900810602860102caefe008118040b17004096160102c5c011b8118042e00810541b6080085c040a06d8040b17004096065382c5c011a8a181202008108c1b60595c5c19020a18040b2b864081e6
  | 6, 1, 5 => 0x160081601020d5800025218802045000081601150c140058200b8021e5000084e2e008d54000284804081b57a8085c011a86d80401020788c1b60102cae01023158049b058b8023560102cae190206da082e00810362860102cae01020298043b058b9263560116022010206d8042ea5004081b6
  | 6, 1, 6 => 0x80085c0102585800021d8b9263550102c0c01020d582002170046e0461b00802041806d8040b08805a20461b008161922811800360102c0c04501290162e00a8d8d0022c02c081460116016b2008118040b2bc10020a6012acc42e008118040b17004094f6080093e2e008118040b5c00409366
  | 6, 1, 7 => 0x340081619008d586c0205864084660c008165700829830020595c020460102ec62e00811820022b804080a600008760b0082942002520b8023560102cc42e00829820362c0b80204601290165753011934025202c0204601588162e008118043b05a4c0830600008ae190206d4052217004081b6
  | 6, 1, 8 => 0x12ac1657008298040b170054c356012ac1657008118d0027f004081b60102cae06020298040b17004093f6011445c0102079820022bc100204601160162e008d58000b020508c2850102d3e2e1a8518043b170043c35628900162e00811804a2058b8020464d0081657008d5800020584408145
  | 6, 1, 9 => 0x102cae041a8518040b91004090b608008c42e008118045117004081b6340094e0b008d58d0020595c3204634008b02e008799ba02058b8020463400817350081180002058046ab450000816011aa954040b1700409236010ec5c011a86d8045805844021e6000087693020c16c802058b802046
  | 6, 1, 10 => 0x48085c01021bd93402058b8020a6080085c0102355934022c02c020460102cae190229582002b28b802046010ec02040f0c18d00282004081b61706402040d8a18000205a50020450102d28011ac758040b00a4c60356001a0040b00a8d4040b170d4295360102da0570081182002aa0b802046
  | 6, 1, 11 => 0x4d900162e008118040b2b8046b1d64b808169f008118040b2b864020a6b2040042e008118040b2b8046a906080095657008118120b1700408176010ec02041806d8049f008106a1b600008760b0301142002008106a46600008b0110087941202520b802046080085c0102309820022c0b802356
  | 6, 1, 12 => 0x80d8160102119820020595c020a60115cc4010206d8040b17010141460102c5c011a87580451058b832386000081657008294040b17154020460102c08300a54d8040b17004e03560102c5cfe020518000205804089d50102d2457008298040b1700409266014105c010205d8040b4915c02046
  | 6, 1, 13 => 0x11441611008118040b170046abb6729a0040b008d58040b3b80408c96000245c010205d404a70595c020460126c5c010206da5e680102c023560102d742e008d5820022c0040830601598162e008118002c0102c023550102d702e008d5800020580408bf5010b802040d9bd820021714002046
  | 6, 1, 14 => 0x58b80204528a18040b008103ca560102ed02e008d58200217004092660102c02040a325820024915c020460102c0270020c18040b0c914023560102c5c01022418000205818023550115c5c011a86d820091700408176b3808162e008118040b2b8b8024a60102caf0300811804580581028466
  | 6, 1, 15 => 0x102c02045286d8040b5d004083061b008169f008118040b175a4023560102cae19030118040b0c8046a4660102e345700811800020591402355000406c01021194040b00810601d600008169c00811400100115c020a5080085c5500811812022c0b802046000081601050d54040b008103cb46
  | 6, 2, 0 => 0x800816011a919804fe008108c1b61b008162e020e982002820b8081464d008ae010206d8040bb50b802046000081657030294040b0081060bb63400832010206d8042e00a4c6a1b60102cae19020298040b175540204601290162e0c8e18040b0081036b4600008162e009094169f170046a286
  | 6, 2, 1 => 0x802045286d4040b7d804090c6010b832010205d8042e00a98081b60000816571a85141657008106a2860102caf040c8118200217004091d6978081657008118ca101b0b802046b5808162e008118045817004081b6012ac162e02051800020580408ae50102d3e011a86d8042e008e06a1b6
  | 6, 2, 2 => 0x100408301c06d80401020c06a1b6000093e011a86d40010010046a465000081606020e1400020581808355160081601020798040149810601b6010b80814a986d800020580408cd5000081606498114ca02058b8023560000816b5008114040b1724c08bb60000802040dad146cf5058b802046
  | 6, 2, 3 => 0x102d242e020518040b170d63a14601160162e0c8e1804a405c88020460102c0c01020798162e7f004082862002c5c01020758040b17064020864d998162e008118040b1700408bc61600816010206d804ab058b802126b6008162e0081198c9a0102c020460116016010246d82002b50b802046
  | 6, 2, 4 => 0x32840042e008d58040b03004081b6340081601022958120205804084660102c5c011ab618ca020580408306010ec169f0081180002058b814145058b80204050a1804ab0595c320460102c5c76020518042e008103c1d6000085c93022ed4040b17004096d6581a0040b008d58000205b4002355
  | 6, 2, 5 => 0xb004010206d4b00b008108c286010b802040f2ed8d00205a7c023560129c162e020518040b22804081b6118085c01020218040b00810141b60100408460dc558040b008108d0c6ad008162e008118042e00810361d60102e1219008118040b358b8020460102caeed008298042e00812dc1b6
  | 6, 2, 6 => 0x102cae040f0518000203004081b500008162e0084952e020581028466080085c01022dd8000901004084650800ae02e008118040b03004080e6010b802040daed8200217064020864d008162e0c8118040b578b8020460102c5c01025bda5e6801004081b600008162e00a41560680102c02a36
  | 6, 2, 7 => 0x88a010206d4045805c88020460000802040506d4200217004082a60102d24570c8119c002058b8023560102cae01024d98ca1001004083060102cae01050558cc58058b80204601524162e008118040b2b804081560102d3f08008118045817064021e6010648a010206d8040b0081060d86
  | 6, 2, 8 => 0x5582c5c01020a182002008103c4660800816570c81180419008108c1b608008b02e00879820022c04402046580081657008118040b2b810281b60000816570c8294045805b7c020461e0081657008118042e7f004086f60102d3e011a97d800020595c320450129c162e00c75800022c0b8021e5
  | 6, 2, 9 => 0x10ee082e498119c00205804083066b8081601023258040b08804081d63400816fe008118040b2ba7c02046058b808350a0a18042e9a8046a1b697808162e0205182002008108c1b60002cae011a8a1446021700408176080095e2e008118040b170046a3a60102c02301c06d8040b008c06a1b6
  | 6, 2, 10 => 0x802301c06d40002008c06a1b55804004570081180002058648a3850102cae2e020e9800000102c0c38400000040b030d500451058b8020460004004570c8114040b02051b046634008160102029800022b810281b5010ec162e008d58ca0217004081e6000094e2e00c754040b170043c1d6
  | 6, 2, 11 => 0x816010f0294042e0081037716000085c010f0755dc022c02c020460102c5c19008a98000205864704650102d3e0149811816921700408286058b802358e8a18040b008114ac560102c020405295804a40595c023560102cae55020798040b00810603a6328085c010206d800020581028c95
  | 6, 2, 12 => 0x102d282e008d58041605804080a608008a22e008118040b17010703a60000816010506d41202170046a1b6012ac762e498118045805bd002046581a004010206d820021d8b8023560102c5c040a56d8040b840b802356012acae62008118040b8200408a5600394040b008d54000b1700414285
  | 6, 2, 13 => 0x128816570081181657008103c28617960162e008119ea0217004081b634009560b00811960021700408176010b8021e1a86d8040b2b81028a560102cae62008298040b2bd50020460102cae62008118040b00810be4664d1a0040b008d58043b538b8023560102e2f220081194e0b1700408286
  | 6, 2, 14 => 0x3400816041a8518040b2b804093f6328081611008118000001004141b40480802041806d8040b2b8b86a5f60102c5c01024f18000205bb4023550102cae0102309804580595c02356080087601020c18040b17005a63560102cae010210981a02058b802046080093e01020d58000205804080e5
  | 6, 2, 15 => 0x4b8081601023898200217004086f6080d85c01020d5820022b988020460102c0c01020298040102078601b658008162e020519ba020595c02046700085c010206d8000205818081e51e008162e020518043b05810284660595c02040d8a18040b008c06a5f6012ac1601022958040b1701029366
  | 6, 3, 0 => 0x4d0081657008298d00205a48020463400816011ac759340205804089d6010b802041d06d8000b170d4282850000816060206d420024d8b8020460002c5c01020894042e00dcc081b60102cae50008118042e008dc081760102c5d720081186c02058b83235604808762e008118055e058b808146
  | 6, 3, 1 => 0x10ec5c010206d8040b4900408a560102cae01022858000b008119228530290162e008118040b0c80408b460102c32010229580458058b8020a6001a0040b008294ca0205b7c020460015c02040d8a14720b170040835608008ae2e008d58040b4f8b808146010ec5c01020798040b7f00408466
  | 6, 3, 2 => 0x102cae04050518040b2b8040808608008160102295878022c0b8021e601290162e1a8518040b4f864023560000004060206d0d0025382c020461b0081619020c18040b2b95402046000081601052954000205818080e50000816010229545e0b17004081d60102c02350a11996010010b808146
  | 6, 3, 3 => 0x8162e1c0e94040b1700494a560102caf04020518ca100137c0204608008169f008d58040b17064703a64d0081601020d5aea02058b80204601290ae010206d8000205a7c02355000081604108514040b1700409746340085c011a86d8045700810366f60c0081601020298000b020c028285
  | 6, 3, 4 => 0x10b802352f86d8040b310b80814604808ae2e0081181657008114a2860102dda010206d800100100408a55600085c010206d8040b17004820460102cd601020e98040b2b804091d64d008162e00909804ab05804080a6010b802040bb558040b2b804089060102dd8010206d800020b02c020a5
  | 6, 3, 5 => 0x80080204180d5800020595c0242500040049f008d54057617004081b60000816fb008114040b008108d15630160162e008118040b17004081d62c1001657008119346801004081b608008ae01020218580205864020460102c5d35020e982036058b8023560102cae01020498040baa0b808146
  | 6, 3, 6 => 0x729a0040b008118760b008108c2860102c08350a1198040b0c818020460102c5c04610518162e008126c28600009d8010206d40458058b86a146001a0040b1a8514043b05844020460102cae010205d8040b5c8b802356058b8081e0a0a19e69a0102c0204600008162e00891404582b804081e6
  | 6, 3, 7 => 0x8008160600811820360580408306048085c01020d58040b49004080a6000406c2e008d54000205818020a54b8081657008d58045717004141b60102c3201020298162e020503628600009da010206d404582b804081b6012ac1657020518045105a64020460102e2e2e008118040b1700408bb6
  | 6, 3, 8 => 0x5a7c5c01020a186c0217064081b608009702e008118040b2b9883204600008ae010205d4040b1714008146015e0162e008118200205804080a6080085c01020758040b17010297762002c5c01020d5800020580408c55080085c01025b98000205804080a5080085c0138011804580580408c96
  | 6, 3, 9 => 0x12ac1657008498042e008106a1b60102c5c0125011820021700408bb60102d3e016a0d58002e02050362850102c5d46008118042e7f0046a1b6340f01601020798000205c10020a50129c5c01020758042e008101017608008ae010205d804580581060146000e4162e008d54040b008d63a466
  | 6, 3, 10 => 0x400401020295480b170046a2860102c3201180d5800000102c080e40102cae01022dd92e02058b8020a60102caf70008118040b4915c0814663008162e00811820020c914020460102cae2e0c8d5800100101802045000406c01020c14040b2b80408bc60102d3e010206d80458170043c146
  | 6, 3, 11 => 0x10b808140d9bd8009a0102c023550102c5cfe022ed80457009c0081b6014105c011a86d8040b2b804082a60102c5c040405180401020508c1b6010b896010206d800180102c020a57a82c5c0102431804ab058b94c04600060040b00811400020595c141450595c0204050a18040b1715408146
  | 6, 3, 12 => 0x340081601024d98040b2babc0204600009560b00829400020595c029053400816040f0519ea020595c02356000081606020294040b2b864a0046000093e010206d404575c004081b60595e0801020a1804580595c021e6080081601180d5804fe00810601b6012905c040a06d820020c80408466
  | 6, 3, 13 => 0x10b80204bc86d8040b0880526046080085c040405180060058040846504808162e008d5800020595c02125080d85c01020798175417004082860000816d0008114d00205810281b6059885c01020a18040b170123a1460102d6257008118056a1700408176080085d35008d5934020595c32046
  | 6, 3, 14 => 0x34008169f008118040b17010281760000816350a11941601020d48c286011601699008118042e00810377a6058b80204610a18b00b170046a286011605c040f0518203617004081b6011605c55008798042e008d43715600008161902295400022c15c021e5000400401180d54b040058b808146
  | 6, 3, 15 => 0x340081601025858040b1744c0204600000040b008290120205804083064b808162e1a85180009010b802355000081692008294040b170046a1b6011605c040a06d8006801010281b51e008b02e00811820022babc02046000081619008295560b2b804082860800af62e00811800020595caa045
  | 6, 4, 0 => 0x85c040a05d5340205804081e6011441657008118040b0c804089662c02c0204180a18120217004097c60102e4401020d58d0025202c023560100408300dc558040b00810610c6058b8a001020a18043b0595c0235600040040b0082952e022b804081b600100162e008d5446020580408466
  | 6, 4, 1 => 0x4d00816010206d8040b17004083a60116016040a46d80002170046a1b500008162e009294000205c0c02045000081601022594200217010281764b8081709008d582002170043c356011445c50008118057d0580408c96011601601020858040b4f804085f6010b832011a86d92e020580408c96
  | 6, 4, 2 => 0x129c5c011a86d8042e00810a61b60115c5c190206d8042e00812f81b6010ba6a010206d8040b170116e146118400401021198040bb80b808146080085d13008118000b2b80414285058b8aa01020a18000008008020a4080085c011a86d816922b804082864b808160418051800090100408305
  | 6, 4, 3 => 0x816011ac6d4000205864080a50800802040f0c18040b1700408206a7008162e008119482e0081036286010ec162e008298041900810601b6010b8e0040a06d8040b17010541460102c5c350a361804585402c020463400817540081185c010206cde286000081619030114d0020598802046
  | 6, 4, 4 => 0x81709020514d0020580408c267a808162e1a8518d0022c02c02356012e05c040a06d800100102c0c0450102c081e0a1198040b2b804086f6340081601021098040b3100408a5605c105c040a0a18009a01004081b501160162e0f0518040b17004097e600000040b03029004580584408146
  | 6, 4, 5 => 0x394040b008114000205a0402045068081657008118040b020508c1b6010b808140daed87802058040846601288160102295ac8680102c020461b0081601023258162e008123a286011605c01688798049b0595c02046012901657008298200217004083a6bf808162e008118200200810601b6
  | 6, 4, 6 => 0x2c0235230a170202058b80204634008165000811800022c0b83c1452c0b802040f0a18040b4f8046a14660008162e00811a9c10010b802046000081611008d54800b17004081e60102c5c01c00118040b2b804142460102c08300a3618042e0c810701b60102cae01020918040b170046aa56
  | 6, 4, 7 => 0x11601657008118040b17004089d6010ecae0102079934020580408a560000808142306d4040b170046a72600040580b008114040b170d4283a62c0b802040d8a1820025215c02046000081619180e14042e00810370c6010ed4e2e008118800b17004081b60102d282e0081180000080080c044
  | 6, 4, 8 => 0x1144162e020518d00200810366f60102c020452a858040b00810605f6001005c010206d4042e00813041b60126c162e00b098043b058b86a146011605c50008118000205bb4020a5011601657008298053d0580408466198081619008118d0020595402046000081722008d552e0217010281b6
  | 6, 4, 9 => 0x102d3e041a8518d00205804091d6058b802045b8a18040b173f8023560102c02048d86d817701700408286080085c011a9c992e0284804081b6340081704020518043b0580408c960102cc40102029a8e02058b80204600000202c0081115634058b8020463400948010206d8043b2b804081b6
  | 6, 4, 10 => 0x4d008165700909804ef058b80204600000040b0c8290040b17004098360102cae0125295820022b8b8020a60102c5c191c06d85c013801036286058b80204150a19c00205d4002046080da082e00811820022c15c02046010ec1604180518042e0207828d8600008160105055404a41700408176
  | 6, 4, 11 => 0x1144b02e008798040b17010286f60116016011a9198040b2b988081460102cae01025b98040b2b804e004601160162e00b098d0022c004081e60102c5c4b008119702e008103628605804081e230a18042e0081036f16001a0040b009094042e02051b01b62c02c5c010f0a18b00b0880408286
  | 6, 4, 12 => 0x81657008914000205a7c020450102caeb8008118040b2811402046b59a0040b008118d0022c004081b6011601601022b98160102118362860126c162e020518040b4f8046b1d60102dfc01020c18040b2b804081d60102c22010206d8000200812361b50114416570c8118040b4f86402046
  | 6, 4, 13 => 0x102ca001021198042e008114a1b60102f082e008118040b008c06a1460002cae19020a14040b2b80408bb6001605c010f0a1404ab05988020460102c5c040a4f18200205a7c0204679808162e008118040b2b8b86a146001a0780b008115340205804080a60102d7457008118000217064701b5
  | 6, 4, 14 => 0x80085c010228d804a4058b8021263002c5c01020d5804ab058b802356010b802042f86d8000102118362850127c5c011a86d8040b170046b1560102c331f0081182002820b8023560000822010206d4040b170046a7b64d0081704008118045817004081760102d6a2e008118045805ad402046
  | 6, 4, 15 => 0x1160162e020518043b05a64020460102caa01021199e610010b802046340081601022dd8049b2c0b8021e61d82c5c011a8a18043b170103c14634008177000811804a40595c3204600009566200811404a42c0b8021e601614162e00811800100127c0204508009482e020518043b1724c082a6
  | 6, 5, 0 => 0x10ec5c040a06d878021d8b802046630081657008118000291004081b50100408460d9bd8040b00a4c08c96010b802040de198d002009c0081b60102caf35008d58d00205804082a6078081606008118a20b17004082860115c02041a86d8040b2b804940460000816011817d40458058b802086
  | 6, 5, 1 => 0x5a7c02041a8a1934680102c320460102d242e008d58ca020595c02046011601709008118040b17064023563400970010206d934025582c0204634008b00b00879800020581028b450102c020418455800020581028a550000816620082940002059dc020454b80816570082980451058b8022a6
  | 6, 5, 2 => 0x816010248d4040b4f805a804608008020404119820022c0b802086010ec1601150c1820022c0b8081464c040042e008d581202820b802046010ec1601020858d00205ac4020460102c02048e919800022c0b8020851d82c0204180a18040b020c06a146000081601021094000205a7c6a145
  | 6, 5, 3 => 0x102c5c040a5b9b0e6801004081b6010b802350a06d8040b171c00814600008162e00a8d4040b008108c176058b80204378a18040b2b8b8320a60595cc401020a180451058b9a20460000816ed0c811404580595c32046001a00458008794042e00810141b60102c5d30008118b0400580408466
  | 6, 5, 4 => 0x102cae010f0d58002c0102c081450102d702e0205192e02058046a46600268040b0082940458008108c1b601144762e4981192e0205aa802046328085c01020218ca100115c0204608008162e00a8d8040b17010281d64d0081692008118200217064023560102c02301ac759360b1700408286
  | 6, 5, 5 => 0x34008a20b00811820022b8b8320460102c32450205180002008108c1750000816060205142002174d4020460102cae011a86d8045717010281b6080085d30008118040bae0b8020460102c5c040a2ed8d0021d82c023567a808165700811a5e680102c081460102d742e0205181657170046a286
  | 6, 5, 6 => 0x11605c010f0758762e008103c286012ac5c010206da5e02058b8023560102c32040a1198000205914081450102d750900811800020581014145080083201020c18043b310b8020460102c02d10211980010010b802a3500180162e008d542002008108c1760100408300a06d82002538b802356
  | 6, 5, 7 => 0x1d8b802040d8a180401380108c1b60102c5c016a0d5820020581028466010b808350a06d80458058b8022a60102cae01020e981202170640204601290762e4981185e02058b802046328085c010205d8040b880b80204600008ae011a86d4a23e058b80204600008165700929404a42b98802046
  | 6, 5, 8 => 0x40b009091352f0102c020460002d3e011a8a14042e00b70081b6340081601021bd80458058043c466001801601020c14040ba500408466340081788008118040b17004141b611808162e008d586c02058046a4660002c0204528a140002058046ac950102c5d351a8518000f0102c02045
  | 6, 5, 9 => 0x102c08350a46d800100101028465012485c010206d8042e008d63a1b6080d8162e0c8118042e0c804081b632808162e0082186c3c058b8020460000802046786d4d0024d82c0204632808162e0205180002058c06a1450580408301a8a18043b171400204600008b02e00add4043b0595c020a6
  | 6, 5, 10 => 0x10ecb02e49811804a405a7c02356581a0040b020518040b2b8046aa56058b80204b70a181a020580408a56058b80270020a18ca0205c240204611840042e008d5800022c0043c46500008162e9a97d4460205804083060102e4504008118000217004141b5012901601022958d0020595c02356
  | 6, 5, 11 => 0x580406c2e008118ca10010b8020862c02c5c01020898ca10010b808146000406c2e0c8114000f0102c0c04505ae05c01020a1812022b804081b60102c5c01023c592e020595c32046010ec5c010202192e022c0b8021e600194042e00821404a717004081b6010b802e10206d8162e008103a286
  | 6, 5, 12 => 0x2c0c01020a14043b058046a4667a808162e020518ae2e00810362860115c02040f06d8040b490b8323864b80802042306d8162e00811762860102c5c011acd98d0021d804081e632808b02e00879800d70102c020450102f122e020518040b170786a146011441645008118040b8c0b802046
  | 6, 5, 13 => 0x11601601022d18040b0886402046011601601022958040b2b804089d60102cd61900811800000102c141443400876010206d8000b0081014285011441601021198040b031380204658008162e008d58040b170d4281b61e008162e008d5846100100408306058648a01020a18000205804090b5
  | 6, 5, 14 => 0x978085c010206d8043b170040817658008162e00a8d956340595c0204601160169f008d58042e009c0086f6340081601025d18040b4a004083560102d3e010205187c58058b8020460102c081e180518006017004081b50102c02046486d80002059ac02045058640204230a18040b1700414a56
  | 6, 5, 15 => 0x113c16060081180416058b8020a601058162e008118040b1700408726118085c01020799609a0102c02046012901601020298040b17010283a60102c08300a06d8162e9a8046a2861e0081601020c186c022c0b8021e600268040b0c81140002170d4281b51700408350d8a18042e00adc6a1b6
  | 6, 6, 0 => 0x340081601025b98040b1700409866118085c010206d86c02008108c1b6340081601380118040b2b804143560102cae041a97d8000200811921b5080085c01022958040b2b804083564b808162e008a98053d058b8023561b008162e2a811934680102c024267000817090081196010010b802356
  | 6, 6, 1 => 0x102c5c011ad3d96010010b802a3616008b00b0081180002058d4291b53400816b8008118040b2b8b802426080093e2e008d5804570081036f160102df62e008118d00205804081d6013bc165700811800020580442355010ec1693021198043b1724c08bb6000081601023894000b008c06a285
  | 6, 6, 2 => 0x10ec5c01022dd8040b310b802356010eee02e00811804580581802046014f41601020c1804ed17004081b634008ae010206d8043b05c2402046340081601022ed82002170040872601290165702051804ec17004081b634008162e1a8519c0020595c320460102caf04008d580002020c0281b5
  | 6, 6, 3 => 0x1161742e008118040b00a4c6a4660102caeb5008118162e008786a286048085c040a06d800020595c083a50115c02045286d8043b058b802126011601645008118045805804080a60102c5c01021e58042e00810375d679808165700811820022b80408356000087693021194040b2b864083a6
  | 6, 6, 4 => 0x162e008d436286010b8081e0a06d86c0b1700408086012ac1657008d58043b008103c466010ec16570c8118043b2c0b8021e6c39a0040b00811804571700408176
  | 7, 0, 0 => 0x102d242e0c80408f2f0102e082e00811c6c022c02c5c01023808162e008103c147000ec162e0081050c000102c5c041a851800000102cae011aa80004ab058b8020460004005041700408c02288ec162e00811cca022c02c5c01023800040b00810601460000816571701028c3601290162e00811d2e022c02c5c01023840040b820b802047
  | 7, 0, 1 => 0x1a0043b0580408c02058b8aa0102079c000b2b8b80204143000040b2b804081e60025c040b008108cc00080085c1900811800021700408140db00004a7058b80204600000040b1700414a100102c5c1900811d2e0205ae85c01023809483b058b8020470000816921700408c000102c5c011ac758040b1700408140db800040b1706402046
  | 7, 0, 2 => 0x40b020c028a025202c5c01020e1c04a4058b802041ab88c2002058b80204701290162e00a4c08e0011808162e00811800360102c020423300000020580408c950000004570081036a0000008162e1a8514000b1700408351430025e02058b80204632a5c040b1700408e0000180162e00811400020595c02040db0087658058b802047
  | 7, 0, 3 => 0x8162e0205036c001e008162e00811800021d82c0204233000040b170040936601160162e0081070e022c02c5c01020d5c00680102c02041ab000040b170103c14601160162e00a4c08ee04b808162e00811c00020595c020452b0004610010b802046010ec162e0081176e000102dda2e00811804580595c5c01023800d0020595c02046
  | 7, 0, 4 => 0x816578200408c000000816040a46d400000102c020410a800000b00810602850000816570081014c000102c5c010254d800025202c5c011ab000053d058b802046002c020021700408c00000085c040a06d4000205a7c5c01023000000b170046a2854b808760b1700408eb008008162e00811c040b820b802040a38016002058b802046
  | 7, 0, 5 => 0x1290162e008103ce02058b8325000811d2e02058b802041ab800162e008103628600009560b2b80408c000102c02041c11980002058040835233000040b1700408c2600008b00b170046ac00001a0040b008d540002058052604233000162e008103c2860000817541700408c000102cc42e0081192e020595c5c01023800d002058b808146
  | 7, 0, 6 => 0x8008162e0081010e00012905c010206d8000217004081b37b000040b170040808600040040b2b80408c000000816570082940002058b8aa0102300000020595c020450000816922b80408c000102cae19008118000017004081b142809480b17004081b70102c5c010206cdee004d008162e00811800022c02c0204183000040b1714002046
  | 7, 0, 7 => 0xd0020081036a100102c5c010205dc0002058b802040bb0000002058046a46500008b02e008103cc021d82cae2e00811c00582002c5c01023000200217004080860000020022b80408a022c02c5c010206dc00680102c02040db000040b17004091d60000817041701028c022c02c5c0102079c00680102c02040f30d8040b1700408357
  | 7, 0, 8 => 0x8162ea500408c001b008162e008d58000217004e0040db000040b17004082a600040040b1701028c0000008162e0205140002058b802045bb000040bb80b80204634008b00b1700408e000102c5c1902051800970102c02041830002002170040817600000042e008102ea021d82c5c01020d5c00970102c5c011ab000045817004081b6
  | 7, 0, 9 => 0x40b2b86408a0000008b02e008794000205c885c0102325c040b17004081b7000d8040b0081060c020595c5c01020d5c0000080085c040a2800040b008108c1b64b808162e008103ce970102c5c0102431c00f50102c5c011ab00004b817004081b6000081601020788cc0005c105c01020a1800022c02c5c010f300004580584402046
  | 7, 0, 10 => 0x1290162e0c80408e00010ec1601020c18000205a7c02041ab0d8040b17004081b70116017041700408e00340081704008118000b17064020414300956a4058b8020471b008162e008103ce0001144162e00811800021d82c5c011ab008a20b17064020470025c042e0081036c02058b80293020d5c00000100408460da809360b820b802047
  | 7, 0, 11 => 0x8162e008e06ac004d00816570081180458058b83201023800d002058640204600008162e00a4c6ac0008009482e008118043b058b802040db80000021d8b926045010ec162e008103ce000102cae2e008d5820025202c5c01023800049b058b80204600008760b1724c08c000102c5c01021bd80036010b802040db000040b2b98802046
  | 7, 0, 12 => 0x102cae2e0081036e68010ec162e00811c040b2b8b802040f380020022c0b8020464b80817041700408e000102c0204180e1800020580408301ab000000205a7c023550000816014981060c000102c5c040a54d800000102c02045a280000020580408a5500008762e0081036c1001160162e00811c00022c02c5c01023000043b17004081e6
  | 7, 0, 13 => 0x81619008108cc000000816010202946c0205c105c01023808162e00810701b70102c5c01020d436e000102c324500811800000102c0c01022800045717004081b600008162e0081176c00979a0040b008118000205ae85c01023000002c0102c020450000816b81700408c000102c5c010207580002058b80204b73000040b17004e0046
  | 7, 0, 14 => 0x34008162e008106ae00000400401021194ca100102c5c01023800ca02058b80204600000040b008c070a00000081601180d54040b2b8b8020452b80000020595c0814500008162e9a8046ac00010b802041c06d800100102c0204233000042e008106a1b64b808162e0c80408eb001290162e00811c00021700526040db009480b1700409367
  | 7, 0, 15 => 0x102cae2e0081014e0070008162e00811804a4058b80204613809480b170040814770008162e0c80408e02558ec162e00811c00000000816010524bd2e02058b80204700008162e008d436c007a808162e008118040b1700408352fb800040b170043c3560019420021700408c000102c5c0102361800b0340081601023008760b820b802047
  | 7, 1, 0 => 0x12ac16571700408e0001290165700811800680102c5c011ab008b00b1700408147000000401020c036a0205c105c0149811c0000000081606022040043b058b80204700008760b1700408c021d82c5c1900811c00000595c0204142800040b17004083a6000081601020c036c00000085c011a86d4040b1706402041d3800040b008103c306
  | 7, 1, 1 => 0x162e0205050a02058b83201020d5c00360102c5c190231a0040b17004081e711808760b1700408e100102cae2e00811c00020595c5c01053000000205bb40204500008b00b2b80408c0205a48ae2e00811c040b2b8b83201023800042e008103c1b600268d0020580408c000102c5c011a97d80009010b802040db00020021d8b802046
  | 7, 1, 2 => 0x20361700408a004b808165700811800022c02c5c040a300000680102c08145000406c0b1700408c022c02c5c0168811c0010010b802041ab000000205a7c02045001a0042e0081036c0001290162e020518000205c105c011ab000040b008102846608008162e008106ae0008008ae2e0081180002058b802041ab1a0040b17004081b7
  | 7, 1, 3 => 0x8162e0c81070c02058b802040dc55c00100102c02041830000010010b8023550000134020580408a00014105c010206d800a4058b80204143000040b0c80408306000094e0b170046ac000102cae2e0c81180002058ba6a010230002002058b802356000085cfe0081036c0205c105c010206dc00000102c5c011aa800040b1706402356
  | 7, 1, 4 => 0x8008162e0081036e004b808162e0205180000048085c01022800040b17004081b608008162e008103ce02058b832010206dc00000102c0814232800b00b170040828600008162e008103cc00010b802040dc5580002058b80204863000001001004083050102c5c19008103ce0004808162e008118049b5202c5c01023808a258058b802047
  | 7, 1, 5 => 0x1a004580580408c9a0102cae2e00811c040b1700408350a39a0040b170640204700008162e02051b0c00080085c010206d80000010b802040da8012e0205c240204600040042e008103cc025202c5c0153011c00021706402040db0093658058b80204701290b00b1700408e0034009480b00811800021d82cae010230081657310b802047
  | 7, 1, 6 => 0x8162e008d428c0205c105c1900811c0002058b80204053008162e008106b1d700008162e7f00408c3c0102c5c0102079d2e025202c5c01023808760b17004082a701160162e008103ae00010ec162e02051800000102e4401022800040b2b804083560000016010211850a000102d3e2e008d580002058b8020452b0000002058b832385
  | 7, 1, 7 => 0x22c02c02042330081692820b802047
  | 8, 0, 0 => 0x102cae2e008118043b058b8020461b008162e0081192e02058b8020460000816010211940458058b802046001a0040b00811404a4058b8020460002c5c01020a140002058b808145000081657008114040b170040814600040042e0081142002058b80204600008162e008114040b1706402046
  | 8, 0, 1 => 0x102e082e008118d002058b802046000085c010206d4040b17004081b60102c5c010207980002058040830500008162e008d54040b17004083860102c5c01020d58040b1700526046
  | 9, 0, 0 => 0x2058b802045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0900003fe43ded0f0e0444003bcfc0f6ffffffc00000ff90c5943c00101
  | 0, 1 => 0xff90f7b401bc212ff0f004bfe40000f0ff08480003cecff00f7b40038010
  | 0, 2 => 0xf7b7c3ffefe0000000001bce9afffe0c44003bcfcc0e0fa23fffc212
  | 0, 3 => 0xf3b000380100f0004040003cec0f00f7b7fc00000ff9ef7f7fc03cec
  | 0, 4 => 0xffff0c4fc3fc212006f084bfffc313ffffcddc03ffefe0000f22003c7fef
  | 0, 5 => 0xff0004073383f88006ffbfbfc03c88ff000000003b074ff90c59403fffff
  | 0, 6 => 0xef7f7fe43165fff10c0ffc00000ff80f623fe43dedff0000000003c88
  | 0, 7 => 0xf0f1fbbbfc00000f0900003fc38010ffffcddc0184202ff9004040003064
  | 0, 8 => 0xcce1ffb8cc7c077cc80f6200187266ff90f7b40003cec000ef3f3c000000
  | 0, 9 => 0xffffffffc24000000fffffc03fffffff90f7b4003fcfef0000003f000000
  | 0, 10 => 0xfff0ffb7c240c88ff9ec5d7fc000000000f3b001bc212ffffffffc278010
  | 0, 11 => 0xff90040403fffffff90c597fe4000000ff0c4fc3c0200ffff0c4fc3ffefe
  | 0, 12 => 0x3f000000fffffbf800381110061fbbbc3c02000f6ffffffe40000
  | 0, 13 => 0xf3b001bf276fffffbf80000000cce1fe280007ceef0000003ff83f88
  | 0, 14 => 0xff9ec5d401bfefe00000003ffffffff0900003ffc4202fff1fbb83c3bdfd
  | 0, 15 => 0xf3b3fc03d8800000003ffffffffff10c0c003b07400613a2801bc212
  | 1, 0 => 0xff9ec5d7ffc7fef006f08483c00101fff0ffb401bce9acfe0fe243c03ded
  | 1, 1 => 0xff90f7b43c03ded0f0ff7fffc00101ff9e044401bffff000ef3f003ffefe
  | 1, 2 => 0xff0ef3f0cc78075fff13e2ff3c7f8af0900003fffbffdff000003ffc0301
  | 1, 3 => 0xfff1fe2c003bcfd000f004bc243c88fcfffffbffc3fedcce0fe23fffc313
  | 1, 4 => 0xffff0c4ff243100000f004bf3fff9a000ef263c3fc212000f004bffc4367
  | 1, 5 => 0xfff00800c07c076f0ff084bffc7f8bfffffffffe43dedf0f1fa2bc383e88
  | 1, 6 => 0xfff1ffbc003c076f0f0fbb0007c077ff6f084bffc3fedf0f00803fffff9a
  | 1, 7 => 0xe01d3fc78075000ff3f8000000000003223c038010fff0fe273f83fed
  | 1, 8 => 0xff9fc5dffffbffd000e00403c3c113fff0fbb0003bc98ff9fc5dffc03cec
  | 1, 9 => 0xc00f6203dbc377331f004c003c01200fffffffe43ded000e01d3ffc7fef
  | 1, 10 => 0xff0e01d3ffc03010000f3b3fe43101ff900407ffc7f8af090c193ffc7fef
  | 1, 11 => 0xcce0fa203c03d88fff008033e03165fff10c0bfe7b1750c00f62001bc212
  | 1, 12 => 0xff000197ffc4303fff1fe2c0038010030e01d4cc38074cc80c593fe7bdfd
  | 1, 13 => 0xffffffffff83e88cce0ffb33f83fedff90f7b403c7f8b301e01d3ffc3fed
  | 1, 14 => 0xfff0fbb33f87f8bfff10c0ff3c3fecffffffffc3c3e880f00f7b7fe43d89
  | 1, 15 => 0xff9ef7f7fe43dedfcf1fe28003fcfeccf1fe2c0383e880f0ff7ff3f83fed
  | 2, 0 => 0xfff10c0ff27bd980000f3b333bbffcff00f3b00184e8a0000f623c3f8210
  | 2, 1 => 0xff00f3b3fc380100061fa2803c43030000f223c3ffefecc00f223c3c4202
  | 2, 2 => 0xfcfefff3f3c7f8a0f00c597c243cecff9e00403c03ded301f004bc3fbefc
  | 2, 3 => 0xff80f620cc78075f0f1080b0380e8800603a23ffc3fed001f01dbfffbffd
  | 2, 4 => 0xfff1ffbc0000101cce0fe243c03ded030f01dff3c3f88000032230203c88
  | 2, 5 => 0xffeefff3fe7b175fff1fe280003cec00ff0c4c3c03d8900fffffb3387f8a
  | 2, 6 => 0xff0000040c00065fff1cd9ffe78010ffe1fe2bffc3f890060fa23fe43ded
  | 2, 7 => 0x1000bffc3365f0ffc9d801bce9af0f0fbb0cc7c077000ef3f3fe40101
  | 2, 8 => 0xff003223fe43165f09e01d33383f88ffe0fe240078075cce0ffb3fc00000
  | 2, 9 => 0xfcf10c0bfffffffff9ec5d403c7f8bff90f7b7c27bcfcfcfffff8cc7c076
  | 2, 10 => 0x3223f3fbf98fff1cd9f33bbf98000e3263c3fc212ff1f01db3203d88
  | 2, 11 => 0xfff1cd9fc3fce9a0f00f7b733bff9a006f3a6bffc4202f0ff0c4c01b8e98
  | 2, 12 => 0xff61080bfe7b175ccee0843ffffffefffecdd7fc3b074000001940000000
  | 2, 13 => 0xf003624cc440030f610c0ffe7b175ffeefe633383fedf0f1080bc3c4202
  | 2, 14 => 0xe00433383fecff0ec1d000440030f0ef7f7fe431650000c19303b8210
  | 2, 15 => 0xff0ef2600c00001f0ff09d80003ceccceefe603003dec0f00c597f3bbf98
  | 3, 0 => 0xffe0ffb43c03cecfc0ef2633383f88006108080003cecffee08400c3bcfd
  | 3, 1 => 0xcceefe63c3b8210
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5b65efeaadbc60a5be5e8eaafbc7c5a49a103fd26840aa92c18296d97bf
  | 0, 1 => 0xfffff181552439fff49a17fffffc60f0ff5082aadbc60ff49af7eaafbc60
  | 0, 2 => 0xe7febffc60a0b6508155b4f9f44480e72aafbc60c8e4f003ffffc60
  | 0, 3 => 0xbbbff18282f942005000e0eaadbc7c0f00af7fffffc60aabef1f3ffffc60
  | 0, 4 => 0xf0ff5083d7fd7bf50490001552439ffffff18002d943caaacf100000039f
  | 0, 5 => 0xff49af0f3393f80ffffffffffb7c40fa49a102aafb460aab6d18002d97bf
  | 0, 6 => 0xaabeffffff6f86055410e0ff926840ffedf102aa4b860fe49a1022293c00
  | 0, 7 => 0x5a41a173e926840f0ff5083ffffc60faffd1815504383ff49a102aa4b060
  | 0, 8 => 0xfff7ff8ccc6c07f88a4f003ff4f3e3aabef182aafbc60afbeffffe926840
  | 0, 9 => 0xfafff18282d942000b65e80000039faa92e1f2eeffc7ffa49a103f926840
  | 0, 10 => 0xeef6ff829649bbfaabed183fd2685faa92e1f1550439ffafff1f282f9420
  | 0, 11 => 0x2d9420aab6f182aadbc6000000e7f87d943f55410e7febffc7c
  | 0, 12 => 0xaabef183f926840fffff1f2aafbfe3fff7ff8f83d94205f49af7fff6f860
  | 0, 13 => 0xa00a173ff6f3fffffff182aadbc60dde5fe0eeedfc63f0ff5083ffb7fc0
  | 0, 14 => 0xaa9ac1f3ebffc7cff49a103ebffc60a0be5081550400055410072befbfff
  | 0, 15 => 0xa00a103ffb7fc005000e7fffffc6050410002aafbc6055412e7c000039f
  | 1, 0 => 0xaabef181550439ff0ff5080140039faab6d1815524b9fcde4fe0ebedbfff
  | 1, 1 => 0xafb6fffc28028401e09af03fd26bdf00080070000039faabef18002d9420
  | 1, 2 => 0xfffff1f0886807c55653e0f7397f80a0924083bbfbffcff49af7d1100380
  | 1, 3 => 0xdde5fe0eaafbc7f0000007ea2dbc20fefffff3fffffe0c8e4f003fffffe3
  | 1, 4 => 0xf5ff5e8ea24b0201109007ff3fffa0aabef183c7fd43f10090001550439f
  | 1, 5 => 0xeef6f180c86c07c504900037397f80feffff83bbdbc60d8e5f003ebb7c40
  | 1, 6 => 0x5f41af7ccc6c07feaf6f180004803fff49af7fabdbc60f0ff5083fffffe0
  | 1, 7 => 0x1200f3fd6e87caabef1fc040001f05002e7fc3fd420cce4fe033f93fdf
  | 1, 8 => 0xba9bc183ffffffc00080070542439ffffff182a2fbc20ba9bc1f3fd2685c
  | 1, 9 => 0x8ca4fe015d243df1109007c402401c00b650f03c02bdf221a01f3bbdbfe3
  | 1, 10 => 0xff5ba1f15504380000000722203000a0924083ffb7fc0aa92c183ffdffe3
  | 1, 11 => 0xcce4f002beb3fc0fffff1822a0304055410e02ee6f07c88a4f00141b4400
  | 1, 12 => 0xff49a17d550439fffedff0c442401c231a01fccc6c07caa92c183ffffc7c
  | 1, 13 => 0xfefffff3ffb7c40eef6ff833b93fc0aeb6ff800291783221a01f3bfdbfe3
  | 1, 14 => 0xeef6f1837797f83ff49af0fbbdbfe0ffffff83a3dbc200e00af022293c00
  | 1, 15 => 0xaabef182be4bbfffcf7fe82eaffc7ccce4fe0c02914001f09af7fbbdbfe0
  | 2, 0 => 0x54410e02a2fbc208aa4f103bbfbffceef6f1815594f8388a4fe0383f9420
  | 2, 1 => 0xaab6f183fd2685cdde5fe0c0000383a8b6f083ebffc60cce4f0034395400
  | 2, 2 => 0xeefefff3f3b7f800a008102aadbc60aabef182badbfe0311b00ffabfbc7c
  | 2, 3 => 0xaaacf100cc6c07c504100030391c0044643e03bfdbfff001200f3bbfbfe0
  | 2, 4 => 0xfef7ff800000383cce4fe0e2a93c401309017fb3dbfa0002430022293c00
  | 2, 5 => 0xfffffff2aa4b07cdde5fe003c02bdf11090e7e3693f8300b65ef33393f83
  | 2, 6 => 0xff49a10c0c0005fffd3cf8fffffc60ffedff0fb3dbfa0c8e4f002aa4b3ff
  | 2, 7 => 0x1101000fabdb460faffd18151b4f80fafff180c86c07cabbef1ffff6f860
  | 2, 8 => 0xff49af7eae4b07fa29a41f33793f83ffedff0c004803ccee4ff03fd26bc3
  | 2, 9 => 0x54410e03ffffc7cffdbe1f22293f83ffdbeffeaafbc7cfeffff80cc6c07c
  | 2, 10 => 0xe7fb3fbfa0fad3c183b3fbfa0002c3073d7fd7a3ff5ba1f33393c00
  | 2, 11 => 0xaa92cf8fc3fdc3c0a00a17373b7f80506d3073fd26840f0ff5e8d11b0f9c
  | 2, 12 => 0xff49af0febff460eefef183ffffffceafed183ebff4600000007c1400383
  | 2, 13 => 0x5002e7c440400355410e0fffffc60ffffff833393f9ff0d34083c124000
  | 2, 14 => 0x2c10033b93fdcfffff1800000003aabef1f2be4b3e30a00810383f9420
  | 2, 15 => 0xfffff1800400003f2ff51f2a82285ceefeff803802bdcaa92c183f3fffa0
  | 3, 0 => 0xffedff7c3c0285cfcfff0833793f9f00000e0e2a93c5cfffff182aefbc7f
  | 3, 1 => 0xccecfe73c3fd420
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 394 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 394 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 394 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 394 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 3
  | 4 => 348
  | 5 => 2067
  | 6 => 2867
  | 7 => 510
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xd74e80b5c11651ac21e2681f
  | 4, 0 => 0x2afa634528b80938288f94f227e4bf1026a10066266d3df525443725242a13a223651ded235b6da722b726b32228a7a520e8eb9b202e11171fcccb411ede7a441d8663401d8557701c1d2adf1b83eb731b6007971b233624199bf30e18b324f11883a4011828b4f517fcf70b17497ecf1683236e151ebf1914f3063713c6a815125d6fb4120df12911852ded10dd4d3e107c07680f3162550ec3e8d60e62a3000d923be20c58d06f0bd9330c0bd5bf4e0b46556d0ae071bb0a7f2be50a1b3be409e267e20786df2506a4edfc060c1ff705a5eb090575265c0544e56d04e0f55404583b82034a215e02d504090237cf6e022525c60120260900c839d200bf70ba
  | 4, 1 => 0x5fd52c425f5d4bbf5eca7c605ebe1ba85e97d6765e1524975c8028fc5b5ae8845b27ee4f5b0feed25ab20c63596ccf9759652a035770686556e281b9563698a455b93255558e7a2b55118b3b550201e454b62c52540d503153c2a25052c06dd15278c9b151c80566501fe29a50090dc64ff05add4f9ad0b84e6ee2fb4c76dd794c2596ab4a17a6b348b90e864601ee6a45b4bf114506217b44ec0bb0443d9c04412efba0408ac20d4011fe1e3f8bcd403f1002df3e8193f73d7340cb3cc619353c24c8e13bd29ab539737906391a62cb37e91cda3789a2f93772c0fe359d0ccf3562267e33fd08c2313d80922f3451242e481b592d5be8412bd67e7d2b7d8bf3
  | 4, 2 => 0x8c0c2c2b8b0b2f4b8aaa79fc8a28d67c8858e27b877dea4286015913857368608551876e853137c8844f77798397411a81b3f21881991d9c81913fdf810f859380f01ff180e11b0580ae3fbd7ffc496d7ec3164b7e25e0217e199fcf7de4ebf07cf284e87c64e2617ba40cfe7b717c9d7b4d38fc79d785ef781e5a1976ee8492767bcb81763b6fdd757829ae74e6ef52748498ee7332c9bd72b0356e725b6709723ba43f71e451d3719f91fa704caa276f6f92636ec2eea76e8493016e753e286b9f20886b71f2a66b369a3f6b31c3b0690e675f68a0bf736817f23967dfd6cf67b670f067647e036480772e632c8ac2622d54556173360760b295275fed3ca8
  | 4, 3 => 0xb898dd56b85a46d1b833a982b678d6adb6612c03b645e885b5ef03dab5bbd25fb58dbe04b48d22a1b47f79dbb477eeadb449adf6b426efc4b330380bb32976c3b2928472b1bbe064b1a96b8ab15a9a8eb08e3f71adbf184cac20776dab9b756aab172432aae888baaab5de5caa95398fa9684fdba9156fe8a816d243a7fb94b2a7bbbdafa79adf63a77060b2a680d584a667d9f4a156d880a0f84929a0f623319fdc19529fd4a00c9f7f78409f6db9a39ed950689bdbad3099a04dab961ef95d96108cd995df7fef94ff0a2e94cb7afd9435706f940592c1931a452892d6547a929d502591dea33a91a29b5e914f362e90f989bb90cd92ae8e5a4dfc8c7588f6
  | 4, 4 => 0xe49a1640e487148ae23b4821e19bf2dfe0a95affe048b095df429a6bdcfd25cddc5a6748dc1dec85dc0d192bdb6d5a87dad96df8dac094e2da8ca381d9045fe4d8acd165d8763e1ad7a109a7d757c5ced734cdd2d6b7d21bd63f4789d60459dfd5bee305d588c8a8d53c0748d528346cd5202d87d3d8130fd1ad9f5cd19fcd6bd19bb2cdd10c15aecf01357dcee35ee3cec450c4ce1520b5cd376c11ccce7963c90d8f2ac90611b8c82d3952c799cf7fc6de2cd2c62049bcc460c619c4356ae9c430016cc39bd064c27b47d2c13c8390bfe0158fbf04239ebe919da5bdbc09e7bcef808dbc327a36bc1ccd20bb7a04cbbb40ac35bab7d500ba6e7ad3b8c6ab67
  | 4, 5 => 0xffd0026dffa566dbff012ed7fee55da4fdf19284faa37a2af88a599df82e5416f7a71adcf77ff4dcf73f0ab0f66e6d9bf3010554f2aab9adf20971cdf1720d95f10d116ef0baf9e3eda36f03ed6d1174ec5c4922ebb3eaf2ebaace79eb475b81ea73c785e904070de8efc0fde6ed6cc7
  | 5, 0 => 0x824337a081fd4fb0817fd4a0804265407ff205707ce6dc907be8f2507ad2dca0795c0950772629b07642cec073fdd2d073066d406ccf75c06bf230006b5b46306aca5a9067ff5df063bf7270615f5bf05fb8c9105ec85ac05e6bf0105e3bbb2059bee8e056e1c1a0569301a05558561054b5af105407161053ff4f8053c812b0521111d051033d104becdbd04a3902c046465b0040f5e7a03fb8dfb03f3e90603e46a27037297e10318043f02cb878d02b6be690293fd8b0282b258027b31c60263adf70260efbc024e7f8002237b170204968001e0926e01ce700001c2354101aff7900173411800f4492d00ededa700da823c00bf70ba00677e3d0035c239
  | 5, 1 => 0x1015a4ac0ffc85940fbb47bc0fab84ce0f63a6900f186cfa0f15408c0f0491d80f0260ba0ee36fc80ee1bbed0edceb750ebaca1e0eae0daa0ea3dc890e9452be0e6ceea10e50c9fe0e3a7cc70deae8710d79f72c0d4156a00d2e66390d020d7a0cef0a220cd86c0d0cba6fb20caeed630c31ffec0c191e590bc451ab0ba23e0c0b97b04c0b8a289e0b6e49c10b6c9f520b46556d0b39d2750b34c7d40b2396a80af0e7ec0ae4ec910ae2cbbc0ae0dc4a0acdebe30a7f2be50a36cd9a0a360ac90a2f2ca009db6df909d22e5009c8a762099a336b097df3720972ab64094526bf0906c89c08ea62a708c6217908c553120866f17308656c2a0864dba3084923a6
  | 5, 2 => 0x18f711e218d3451518936fc3188cf623187169a51848039a17b8e082178a201d176a086b1732005c171e8e51170ce6011704e45a16e1138416993792163405f6162f377216136c5915e7894415d2c02015a71cec1541297f1505ed9214bbb67814aa60f014a62240142658f2141df59313e7916e13b8406913aca2451393c65413665ec013492828132f57c81327eeb41322391d1307c40312d869d612d6ffff12bb8e4d12a3dedc12866d2b126e69b612452b0b122527551224f7e7120bf2cf11eae35211d0c97a11ca6fe211a7996a118ca9c81189a8c31172b1ab116ce8f5112d3cc01126607d1123e81710b098a810aed71e108f09ca10802a2b101c8d92
  | 5, 3 => 0x205d5857204a67f0202963c31fda4c281fcfaf531fcccb411fc81ded1fb5a9131f8b4e431f811bed1f650db51f5a66cf1f37eee91efa6f7f1eb3b2031e544b931e50cdf71e3eab5a1dc34a831db860d31d85cfb61d7b9c641d79d3b11d71c1571d6b2a091d52c14f1cfc163c1ceedea81cee39b81ca24f8a1c81c9011c4df6e71c2b91e01c1b7f581bc984231b9d9e371b951f161b7687131b6c85751b4963ee1b47ad541b0d20101af656c11ade70681ac4bab01ac23d511abd66c21aadae611aa6e9011a93f6031a8e64521a6d70291a32b02d19f2025319da406219d06ad719bfe18f1984a791197c4b1119780a081971a36a193babf8191d273919085dd6
  | 5, 4 => 0x276a36b4270c88ba2703718826fd8b3326ef2db826c7ca3026c3268426b6c66526718773265c1ec82658a2a9262d14b5262811952617982725dcab1b25d415da25ccaf5225be9f3825b014a2259a064b2582cc05257901a125686b292555e0b4252b52e024d9ca4c24ca0d0a24c9dd9c24b611ec24b56554249ce18d245febd5245030a52439283e2416b1552390d7d1235c35052332f4d5232041ea22f2b31922dc3e6d22d5717722d04e1222ba67a3229056f4228cd0dd2286b533227de8cc226d0b3c225d97fa224fb61422425a69220bc566220ab23d2206263f21fe946f21f79d2b2111f10720d15f5420c64b4020b678b62088b8e0206e6df720649dc1
  | 5, 5 => 0x2f87c28d2f4810002f4793972f2826542f159bdf2f13c5f32f1332632f0e44542f00d6ba2f0011a72ef55a312ee893f32ee585da2eb75b292e9ece632e7f91852dec53182d6bb23d2d55cd372d51bffd2d29b6652ce3a50e2c9ddb2e2c8c09bc2c70b7152c6d48c22c217be02c0d275b2c0215942bece2cf2be123182bde9f402bd840602b9ebfeb2b6c2c032b6428622b6405512b1cdd962b0849282acd34972ab802332a81f6ba2a7ab8ef2a4e02132a2d7b912a26dcfd2a03604b29de22a229c8efe629824bc6297df84e2964560a29640d7b2938a51228f4724628dcb8d1289a2dbc2860cbab28537c0c2834717e27aad34727882bf827791861277599b1
  | 5, 6 => 0x373604d836c4694536bb738c369e1a453685c8453681ce44365ca22936592b57365690bf363d49db363685a6362b05f83626a4b735f30d1335eccc3235e4101635d7c83f35cce28635a2b6ea3591c73d35890cf33587f4ff355ec6a2354c2b603545ac643527c71d351f2d8e34faf53734ea6a5b34bd049734b2a69134999ea634910f4a3442a11f33f9ca0733aef9dd33895507334a0b6e333003dc33157347330d711e329e8b683298a6d632954739322d3797322cc0ff32276b4e31df2b8a31b317ad31a80ded31704d4a312807753108cf1130f3032030b4bb2f3097cb603090b3a03082fdae307a17073045acf73039e2cf300ae05f2fed80a52f91c974
  | 5, 7 => 0x3f7fdc583f4ce48f3f25f0563effb4fa3ef442173e7cbfc23e31a21f3e3005e33e2252603e000dfe3dedb1713dbfdf083d804aa83d0b254e3ce927973ce794043cb68c613ca3a3563c949f8b3c8904c73c7fed953c6772163c36c8163c369e5d3c2174853c1d7d613c0e1b6c3beecd093bd89ad53bb0afa63b9621353b5b77803b3849ab3ac88a3c3ac566ee3aa608163a9a5da43a53b60f3a4dacbc3a37dbd53a2e11393a1c9b033a11aee13a0fc56139d9fd8d39d9858639ce784a39c64afe396911013966d6b63962002738ed484338d6d09838d2ed8e386384ed3832c040382fb33037d17a6a37c8295637974aae378ce5ed3769c59e374e8c4c3748f53f
  | 5, 8 => 0x4906db9d48ff794548a65caa48451596483ea9b54837f6864835e7b5482efe7847f56eb647e480d947e3f05247833b03473611e746e20e0946c697db46c5c6174661b7de462908a845fad17545dbf3ac45d3a6e745ad47304599413745107b9544d3172544c40fa444a657f244904200442f3ad043dc562e43c1138143a6e1f6437fa8a7432c3f3943222c8f4319abde430ffc75430e71ad42df4d504253a80e424fa2394242cf41421944aa4206cd04420495aa4201a078420033b241e2f214416ebd1d415627ee40e5929140d97bbb40c9723c40ad5a3240a9f55340a2cf45408ac20d400b10c93febc3af3fb5cd7e3fb0ff783fac875d3fa3cb413fa2dd17
  | 5, 9 => 0x50a8cb805081d06a5081c643505fa4785051252b4fa2c30b4f9baed74f6355864f4db2d94f43afee4f095f504ee365e74ec8d04a4eb3ae044eb2df9d4e9fa99d4e893d0b4e88ac844e678a744e57cf444e5426374e52f8b54e48d5814e27f7354e208cea4e1f22f44defcdda4dd749cb4d95c7384d6cbc8c4d5bf70b4d27e0894cdd10164c5d105c4c5b2bd94c2a11814c0df6b64c0949fa4bfffa534bbefe1d4b8f39824b8eb8524b8bccdf4b60aea24b53ea914b4b14204b1d88fc4af08a3a4ac228714abc7a784aac1fcc4a9fd77d4a868b784a66ee8f4a64f6f64a4bed8c49e5ef7449dd143849bae846498a91a94987157c4976f7cd491ba84349154318
  | 5, 10 => 0x57fac21557cddb33579e410457923863577b37b5574d87b25748e18a5703268a56fbfe8656f393c156e79bb456e6fee756c49f9256b041f75688b9cb56514088563d3a49562b3f445619d8fc55e76ab755d6fa1a55d18c0755b4146e55a2fe7d55779f82556ba3f05567b447553c6d495535ce875517c907550201e454fc8b7654ebdba954c8bff454b0117154ac6c29547c3107545f92a854430c6754118ca853e8650a53db83d253ccf1f053cc9cbb5381cc48537da4205368d0b8533c5b15532e88aa52b7b59d528861855259916d525216ed523c101d520d9fdb520757ca520581da51cff98d51b8a3c551a43c04518fca975119ac3451039f035100b20f
  | 5, 11 => 0x6003cad45ffc89cf5febaeb55fa284fe5f5990455f1988375f13f6ca5edb86545ebc46a15e98fabf5e7fbe725e62e2745de1b7605d990bbb5d8c57e65d5c12fa5d3d52005ce2c3275cd9d2685cd78a745cbc92c95c99869b5c8a8a735c7648395c3840c55c32ad615be136ee5bd2fdf65bafac8c5b9dd5705b8d25425b794efd5b638bf05b51285b5b2d65085b2c6ff35b1939c25ae584b95aa2c7445a8e29675a4f5d865a17a9c45a127efe5a10684c5a05aed05a03b3f7596f5caf5943d7245920280658f0b69158c0aa9e58b8b21858a18b9358995eb3588b8cbb5878d0455873f9b6584cfbb85848f836584761725836835c5825ef8158178a6f5812b3e0
  | 5, 12 => 0x67a7d10c67a757f56771bacb67706aa7676d8c7a6767ce5d675f0e1e6753c587670c46a466d7652e66cd641966ad901966ace41066a7d17d669bd7756690a366666d2d6166512ea565fa896965e0397465c7a22b65c75bbc65c1137f65acdc8c654d70f4651eb577650ebca464ca9aae6477a6b6644921b96443f10664376bef641c84cb641c25aa63cbda23639ea60863108db863101bee63006bd962feefed62ea751662d8795262c6dc6862bec4c262b5ae94625468be624ab4dd624030a4623e14e262088733620213e561f98f2b61dcf56061d7a7e661d3de2e61c1db4961bf7b5c618b82ca615da407613c8ea160f731a860e63da060606ad5603071a5
  | 5, 13 => 0x6e43ed5d6e3d26ab6e2f26fc6e1388156e03ac316d6eb2366d63c4886d5bcc226d45b92a6d355f986cf7b3c26ce67f506cd96dce6cd73e566cb857ab6c7bc0056c73d2fb6c569df76bfedd6d6be01fa46bd2c0496bb4cb056ba7bb516b9f523f6b8f3eaf6b62ecc66b5376276b369a3f6b2d712a6b1db5fa6b18df6b6b096a556aedddeb6ae914396ab418976aa5048b6a689f396a28e8366a0ebba269f5480169edc73f69ce892d69b89e1769ab69e069a4bb8269a2f6cc699167cb698a83ac6979b0c8696358d06951e2df69487691693a360368d01625688ef12c688cff18684aea096829232f681bdc03680eb5df67e1783767c86de067c6e00a67c0a23e
  | 5, 14 => 0x774131637738320377302b8277009d6076e7dbda76e7a8e776e60d3a76ad79a676aa610d768b6e74768557eb75f897d975f3c14a75eba6bb75d1b04b75a803fe759148c17590cec37575fda475459a777532675f74ff440e74c9c710749a03087455ec65745212fa7402e1e473fe802473c483e373ba02cd73a6279973818df272ba17ca724f52937215b6fb720f231471ed84b471db567171d21f20717e1d9370e9aca870a61ab2708d34f07066ab6d704c862b701ccb366faebcb36fac57486fa6cf2c6f93298a6f46ea896f2b349e6f265fa86efd7ba56ef464736ede83b66ed4775b6eba51246eb138976ea428ac6e97e09f6e8fdc4b6e8f5d686e6d2a12
  | 5, 15 => 0x8076b6378061f8da8033b3b880157061800cfe9a7ffce7477ffb43f77ff6af677fe7b7db7faa9d1c7f9618ca7f59f5157f4b053a7f2fa2a47f0154f77f013c727ee5157c7eba25cb7e8769da7e4ba64b7e2e21797de2623a7d7961397d44e9ed7d2a141d7d2164e97cf284e87cdb46257ca09c707c5dcacb7c0d78397bf4df697b5754f37b3b3e2c7b2ab7967aff00567af0649d7abceb8f7a6b27b97a2a22c27a1b10717a06874779dfe3b979b3d8cc795292f6794df51a7948e7fc794760a9791d573f7919993978ecaf4478e61ad378d3b1b278d0bf9878cbe602786a39007848f0c4783ab72e782be6ed7822e57177f256a977ae63c7778b6a2c777ce31e
  | 5, 16 => 0x89bb94a189a7702b8990b98389612ee48929a5c9891f329488e6a59b88e3cf4188bdbfcf8879cf218877a1d0884619238808c35287f4f27487c6408b8764fab58764a88187426e2b86f7a139869b6b998643e50e863a4c0085c9023885b97cd485a6112985a5f8a4858d2bf1856fb48f85670efa8557c1938531b8b28511ff84850ee3918505b46f8503dd3b84e5d0f284abed858449fbbc843389d08424b0c68409943283f212c88363d7d48355d8288349ff3f83474bc78333db8f832afca282fd4e5782999b9b826ea744826561d4825b9885823f130f8219039d81f98e6281d378bd81d2e59e8188be4581828f298154d61e8114c6b1810ff02280df33dc
  | 5, 17 => 0x92949db791715b7691486d33914013db9111e70c90f9bfcd90d3d10090bd782a90b51e24909f82e69054c1e3904aafdd902cf479900df53a8fce61fb8f9cf4348f981da58f5b16fd8f447f218ef173dd8e98401f8e850a1f8e6d05798e5adf1b8e4d3ba58e3a4ea08e36fa498e2696d08e23c4498e0698ed8de40f278dd80e4c8dd713618dd525fa8db8af158d8b87d88d68969e8d52c4cc8d20e73a8cfacbc48cbd9a098c8662d58c6728b78c5e4b4a8c5c54338c4571448c408c5b8bec465e8bdf207e8bcc771d8bbfeae18b8a8d248b5c2cd58b5b305f8b40b7388b2c14488b1491498ac216848abd7f1f8aabeb4e8a6d2ada8a048e6c89f9d1bc89f16ed2
  | 5, 18 => 0x9a84959d9a7446479a6dc4549a1c20589a177c3599fbae3799f239a299dfc3d499cdecbb9997c5d399211b3298f36d1198d118b498c054e49857fb4a984b8bfc9847c1be981e159c9819e74b9814ac1197f8146297b8a17597a7a67697a65c04973433db9729956f971242c8970d34d596e89b4a96b51bed9654be2e963feac6961c59c4961a8dde9619016a9618b65595f408df95df357795da5ee895cab12a958a2ea395897aa795779a3c956433e8952ab0e694fdbc7794f852fa94d4365794cb530294adc3b294970d249491ccab947bcf93943086d593fa294693f85d7a93bc22ed93b702979362563b935f0e8b934fb56f934b3ea19301106592d08b94
  | 5, 19 => 0xa2211674a1fb1b90a1eba2b8a1d80bb2a1d4673ca1caee01a17da9d7a17aee83a1259829a12466b9a1220361a0fe2dcba0f62331a0dbc76ea0c0dc8aa0b7151fa06c74b0a060f454a05aa33e9fe9a6e79fe1f9799fc739eb9fae20419fabb0719f9829439f95accf9f77f9599f627fbe9f3964899f14e6c79e9811769e3d16699dd980d69dcc22829d5617529d4233829d350f7c9d1321bd9d0f9c8c9d0915d69cfb856d9cb48fcf9c98c5119c7f1b1a9c7083d29c307af59c2dec129bebc4eb9be83a029bcb2c649bbf435c9b9d0f2c9b4acc569b44fce99b3bc9569b3688dd9b28b5e29b24c5099b11d0759b113fee9adf74289ac7700c9ab08a9f9aa18e76
  | 5, 20 => 0xa9d7c812a9ccb172a9a661c1a98435cfa97d49b6a97522f3a96bb183a94e3bd2a91ac4e2a8ce7b59a8c23b07a88a1e62a8857ed2a85fa8cca82544aea8101144a7b4ca17a7adce62a7ad3ddba7a7ed91a79adf63a793bf33a75b2209a7571b4da75551a4a74c888ca743eaf7a726a520a7145f31a6e09496a6a66f83a6a01c1ba66d24eaa666522da656a039a64ca836a610f068a6073bf0a5a82c1ea59c7cd7a576a76fa5517f94a546e648a542463ba53b3701a4d18ba0a4c28f77a49ac451a453bce9a43f1339a41b70ffa419a000a40b9227a3efe5ada3ea4700a37c96dca31b8066a2c6f551a290811da26cf588a2681ef9a2624e58a23b48f7a22154e8
  | 5, 21 => 0xb031e6adafefae68afd9d300afc7a582af67e1a6aefd3370aef8456caecb0535ae60fea0ae5db6dcae528a94ae3fdc52ae3e22cdae3b11cfae24dfdbae211ccdae1eb810ae137814adde5ee3add63d2dadd517fdadcd9b97ad7ff2c5ad705dfdad1021c9ad07c97cacf12e12ace63e13acdc1833acc0b854acbbe1c5aca65d9fac6f3d55ac62a573ac5d887aac41b8d4ac402b02ac3631a0ac2c0c88ac0ccc59abfb0422abeba27aabd417ffabb820cbabb7f18cab88e670ab814fa8ab7fe543ab7084ecab56daf5ab54f50fab4af0d5ab178ec1ab172432ab11b04fab049e5aaafce0ffaae95cacaab5de5caa9cfa17aa73bbb0aa383343aa20af7fa9f99f7a
  | 5, 22 => 0xb7ffa405b7fdd452b7e49b06b7e0d7f8b7d2ccb6b79dd0f5b7767155b76a1c95b74989e0b72a66a6b70648b7b6f7440ab6db1144b6b14cefb6b0e93db6acd563b66ab86db65142b7b634c6c9b6224190b6097297b5ffe62db5effce1b5d71f4bb5b319e2b56fc167b55209b2b514e96fb51228dcb4d2c64db4d171b4b4bca90fb49efd4fb475b9b2b4247353b4184a26b3d9aa4bb3c82a37b3ba8b50b3b99276b3590055b334f9a3b32a4245b2f48d02b28d8546b234b315b22d35e8b1d36d3fb1bc4af3b1a95a8cb176af89b16d898db15ae7d3b15a9a8eb103a622b0e6cbd2b0b26bceb0a04fc1b0723cd8b0721909b06da937b06b8498b068df5bb0579e49
  | 5, 23 => 0xc0580c8ac050deaac03dd988bff25f1cbfbae4d4bfa1e944bf911946bf7b8d8abf35ea70bf22ddcebeea647abeb56251be9411edbe9226f8be8cf71abe85a9dfbe7a9fa4bd716084bd66ab3bbd3731f5bd103b40bd0f749fbd0aa61bbd0596e5bceeb12abcc55f92bcc2f7edbcae2ec9bc569e31bc297dccbbea8564bbe9a0f7bbda3febbbc3b8cbbbabd6ebbba224f3bb89d80fbb78fa15bb76e7a8bb762de6bb72969bbb6497cdbb429c86bb323d38bafa5d85bac516c9bac27475ba77d904ba6d02c6ba53bfe7ba4ad8f9ba074442b99d2dabb95e0d99b949d85fb931d4f2b8f912e9b8f27200b8ea8786b8e7e353b8b6201ab884e2aab88072feb85e66bb
  | 5, 24 => 0xc8c508fac8a34d40c8a2d86fc884e237c8800ba8c86d969bc80adcfbc8069769c7e24c06c7defcf3c7af4ae2c795549ac771678cc754f37cc748dcb0c7281941c70cc4d2c6c55210c6bb28e9c6b184edc6908509c68d2f8bc67aa2e2c65e908dc64a7ecdc64636bac635d578c61e0d0ec5e938f7c5bbcb45c58f20acc588bb98c536e32ac440c52ac4126f42c3e5d254c36b87fdc35a18f7c332a3bdc325c536c2893218c25407c6c25295f1c24164b4c23a5f23c20e7db8c209b523c1f3fcfbc1f2c1f0c1d562fcc1cb616ec1bbdb27c1a86f4dc19b3893c16a8ae1c169d2fbc11e9bc9c0f65fd4c0c5d9aec0940acec08c5fb4c08bb96ec0811a67c071081a
  | 5, 25 => 0xcfd84874cfbe7504cf7e460ecf7d7e27cf49e4dacf3e31cbcf3510e2cf1c3851cf103812ce803170ce49bd7cce23d565ce1330c6ce02bef9cdfcef0bcddfdb8bcd6aef76cd63298acd3cfa1dcd3cc9c1cd2e7754cd29a0c5cd16f90fccf49d82cced41d1ccecb14accdf4f2cccdcc625ccd4a74ccca3fb39cc981a27cc8bfbfbcc57e8eecc394b64cc12511ccc0ae481cbfe8899cbed5b35cba0e461cb9ebd9dcb9ab7c8cb77a5b6cb6bcbb8cb376017cb33b46bcb1958d8cb157800caffe7c8cae91fb0cab72b74ca933043ca84b48aca528b5cc9f2b73ac9f235bfc9f14586c9eccdcec9bae7f7c9922cd5c98e85d8c936517bc8d7ba42c8d59c2cc8cb6083
  | 5, 26 => 0xd6f5a883d693dc17d6526b64d64ea574d63d77ead6230240d6146af8d60e7ab6d5eea10cd5ec1458d5d96961d5d8d8dad5d6f19bd5c0f483d5a31409d59cd2e6d59123f2d578238bd5648b58d55e7994d5379bccd53760e1d525639fd5208d10d51e6551d51ac0fad4ea6ad8d4a5b58bd49f0020d49d9648d456a066d4401da5d410eb13d407e5bcd3f7355bd3ea8001d3c0077ed3a3bb1dd39741c7d389761cd37733a5d36fee7ad3677865d348b76bd3309f23d2de0796d2cf594dd2ba5009d2aeac45d262939ad25e1dc5d24cd9d1d220bc58d20aa3c5d1eda4d8d1656251d15accb0d12970bcd078ce19d04192d6cff45511cff3afebcfe0b966cfd8dc8f
  | 5, 27 => 0xdf9560a7df8c3a64df75481adf6949dbdf41e989df2af48edf19c77bdeff29fddee86084ded13aacde3ff7ddde2276ebde1fe8c5de028a0eddfa170fdddd38c4ddd8d343ddc13115dd77fb90dd6e8d13dd56fcf2dd3e0162dd207c61dd020db5dcf72796dcc558bddcb336e8dc7e2593dc647b9cdc423871dc3a354bdc2a24a1dc0335c6dbc6cac3db1500c9daee2c0cdac84fe1da845f33da64c3b0da5f3ce8da5625b6da3bfdf9d9c4ac0cd9b52d21d99f470fd974157fd96ae5dbd93d3952d8ef6482d8edd89ad8dd5626d8c382edd8af1fcad8883299d84bbbf3d82c7e7ad8060571d803761ed7d154a4d78425d7d76d3f8ad75dcddcd744aa82d719a69d
  | 5, 28 => 0xe637154ee62e0954e622a003e5de1545e5d93eb6e5cfb0c0e5c0c199e581a36ae55c07f1e50f4446e4fac21be4c4a4f7e4af1e7be4880b0ce4799b1be45b3308e44f996be3fbb924e3e2bd94e3806de7e366fabce361f75ee345ac09e33de85ae334c1fbe2f13772e2a154b1e287aabae272c22ee271198fe266222de24d7f7be23b4821e20f337ce20e0e58e2086098e1ec39a5e1e8b03be1a59ecce175cc4de1623dd1e14458f6e13f0746e1291b65e12171e5e112c789e10af8abe103f91ae0ff092fe0fae1e8e0dd4df2e0b99240e0a7a4aee04d8724e036593ce012ab56dff9b3e3dff08f5cdfd3cf5adfc1e463dfbffcf0dfb3d43ddfae5c37df99248c
  | 5, 29 => 0xed17817eed17665cececcb44ece9bb97ecda49e9ecb0f29deca14247ec86e792ec74afe0ec490353ec3ffc71ec25a1bcec2317daec0fcb90ebf17ef3ebe21f07ebcb2181ebc64dd4ebba4c4ceba33cf1eba2ec54eb39fbeceb15ac02ead282b4ead18636eab64269eaa9c68cea9da106ea9d091dea88b906ea6d7758ea65a29dea60ac39ea5a07f6ea575a3dea48cf57ea46e1a3ea367863e97dba26e953729be94bf58fe921c867e90b38e6e8f2f352e8e00453e8dcb0ffe8be9193e89c40fce89910bde890f5d7e86ea8fde8691078e84a2bc6e844153be840e9c6e82edeede79d3865e7791fb5e71b95dee717d9dfe6ec9effe6db156ee6aabfcce664b922
  | 5, 30 => 0xf5a25667f58f693cf57f4455f5738915f5664faff4ff74f0f4f26530f4c1a083f4a4eeecf4605aadf45b1a34f4482b35f4451d1cf3b16120f36de69af32769ecf303f54bf2e4b8a3f2ca5deef285a620f23e0a41f205fdfdf1f4321af1dee7e2f1c36120f195ff98f1749575f142a6f3f1425d38f140659ff13e78a2f11a027bf0dd32ccf0c6ebd2f05c7ac7f0579d5af0334063f0147e98f00daec8eff65784eff0b1c1efdbb8f5efd45704efd2a1c3efa8e237efa2dbccef918133ef7d08f2ef709df1ef4718f9ef462658ef1bc31ceefa6811eee894c9eed1170dedfd07b8eda36f03eda060eaed82817eed7a4502ed6ffd0aed1f252ded19827bed18ff2c
  | 5, 31 => 0xfcb268c3fc7e9182fc7be79afc530e2bfc4868a3fc471299fc240087fbec1107fbb4b0e6fbb0c0b3fb55bac3fb4d984efb47d377fb446f90fb34c847fae5cf7bfae2529bfac23efdfab50acefaaa774bfa53c4f8fa4f6e01fa493175fa35c60af96cebfcf94d85a3f9208ac5f917fd5bf8e2c673f8ba233cf8a3463cf87e4e36f873f685f865d380f827459df8260f21f81dd0bef816c1dcf8048daaf80426c7f7ef3e3bf7d2e910f7c4da93f7b1ea2cf7a394a6f73a002df7327156f72fb835f72ef489f729fa2df70c27e0f6f96faef6f3be1cf6ac866ff660fd72f61ba242f60dac91f60535dcf5e543e5f5d47d60f5bd5668f5ae51f9f5a65c3cf5a3ac71
  | 5, 32 => 0xfff9e769fff241d5ffc4ad72ffb2f470ffa04556ff88fc94ff2bcd47ff18e0e6fea949dcfe8c18a1fe56a65efe2439cffe18bd09fdfed3fafd6f998bfd2a614afcf23203fcc7d15bfcbe86fe
  | 6, 0 => 0x62624d40620e99a05e22e5705e0ba460596c744056cd5c0055960d805294d36050cd64404d4520b04cf780104c21b9504b207f8048ba5860487b8590476c3e9046910f6045f6f0b045daa99045c064e0447e2470408a9ea0406a7b903ecae3503cbe53403c203b403b23b3d03889f9a033603da032dbbde032722fd02f5773902d0804902ba013b02b80fdd02b6be6902b213df0294f83d0246c6da021f64a402042d1101f3c40f01cfd18201bd988f01a76ad501a3b737016f422b015c6f61015598340147a58f0127a0cf0111b8d2010aa023010a35cf010719fa0102b6b200ededa700d3e4e800d3cb8b00cb771000bba67e009e072800957d07004a4e6b
  | 6, 1 => 0xcef0a220cc5a5cc0cae7ed40caa99c80ca80ba20ca777590c962c260c94d4dd0c83a1b10c78b82e0c16d21b0bfe14e00bf6aff00b7065a90b70506b0b1418d30b042b3d0aec9e790ae4ec910ad816ef0aa24f1b0a9293bb0a91ce750a5dfa3b0a5d76400a59484a0a56f76f0a41bfc40a2989320a073c3409db6df909ca30890970e87a0962b60b09596e0a095072be0942c66609310292091e0dfe0906c89c08e3ad5f08c420d608a031c8087e8e670839925807ff982a07cc46dc07a6493b0703cf3906fa278d06ead3a906e2dcbd06d6ed4206ce64c706ccf75c06b4a15706a72c5f0690e2a60678c68706705373066597c10657c985065734db063ff759
  | 6, 2 => 0x1227ae88121d571611fcc6d211f08d6d11aacdcc11a4d704117e30de11795a4f115d18f1114ebebd1148cbba1113eb581112daba11071bae10d36257109eff39109756591086b07d1081d9ee107adf11106864cc105c44551052a7da104e422310478680102a3ea20ff9313d0fd5bec40fbbdd170faa640f0f97e1f10f92c8ef0f6570cf0f63a6900f5d2df70f30a6440f0260ba0ef615730ed801db0ec24c770ea8fe420ea4545c0e675d300e5af45c0e55db230e53f7dc0e489c360e4451050dfd82790dfaa44c0dead9580ddf9eb90dd376dc0dd33c3e0dc639170d874cda0d6fd6e10d6ebd470d595d890d56a5940d3706ed0d2e41ec0cff5a820cfc85b7
  | 6, 3 => 0x179be0b1178fbe48177e431f17796c90177483471769432917598dd5174500a11726eaa51706e5af16f75cbe16f15a3616ee3d4f16e1e88816da5d08169419ea16871c30168167b0167be314165bb303164f204115d2c02015ccc0cc15a71cec157e560e1573a2c615718516156b9b88156358d61545a4551524e27914f78c5e14dd986c14d1052f14ba2b9514a4a7bc149ac90014845aeb146641a11413797913f490c713efdd5113e5213113d9b16113b9ee25139c3db21365a85b134e83c41339910f1301da6612de679412b3618e12ae272a12a1e91f12960c41128d66fb12815324126d3776126c4ef712601c7b125ffa72124ef9f6124e5c661231e699
  | 6, 4 => 0x1cf4ffd41cf39efd1ced0c4d1cea1f711cbde39b1ca4970d1c5ec81d1c3839ed1c311d641c2ae96d1c2900301c2883c71bf81fe71bc5544f1ba1a5581b9d9e371b74ee211b287d5a1b1f66281b0515ff1acaa00b1abd542f1aae41021aa538101a66f0bd1a517d6f1a3e97a21a3a1c6b19e381c819e3579419da406219d4347c19c45e5419bfe18f1984a791197dccbb197221b9196db55719692a42194266c4193947cd192361bb190a7d7618ef6b1618dc7aaf18cc6aba18b8c51818a3deac18a2cecd1867f15e186170d2185bf1ef184fb42118469cef1844b25718270e4e17fe623f17dfecb217dc535117d2cf8b17b577d917b31bb317a94e0317a7a73d
  | 6, 5 => 0x22e0944b22cda0f022cd3ff9228e18f2228a96bc226a10812229f402222715d522256f5d222487af220bc56621f6dcda21d8536d2197c5a42181d8de21732bfd215521a7214a03612148cd0b214693852144faba212a21812126912321129f8c210cba9e20ef3df5208813c6207efc94206cfb8b206c2ea5206758162040f09e201e22751ff83bf71ff1c3521fc70a2e1fc69b7f1fc687291fc0070e1fb09a1a1fa33d7e1f67255c1f5eb9681f4e1a511f46ac961f3c3fea1f37eee91f30f4751edfc0371ecaf34b1e9b99321e9259a21e7a3dc81e5e18c61e4e0a351e3e24361e1a18021de9bcd31de8f2771dab1b571d86a4ba1d828aee1d40720e1d388894
  | 6, 6 => 0x29ba930f298a6629293b7b4c293946c128fd76b828db7cc628bde8e728aa4f6628a5e313289cf31e285bcd392840f8fb283685fa282aa33728205ba827e1edf027a1c1142794c97b274796882703ce0926edae0026ec559326c81db226c25da3269efcc72628a8b426160333260be18e260a8e44260a01d82601d22825fe55fb25ed0ac825d214ba25cb9ed425b35b5b25a358ed255d5962253c66e6253958cd24ee49e124dac6a924d83bcc24c9dd9c24bd8a78249e0b61247e8c362476f5f62445f5ae243122462407673223f6181023e703fe23c925fd23b7490b23af95f123ad893823899f8023826cce237f5e9c2371092e2367cd802362be742313ceb7
  | 6, 7 => 0x2fb3d8592f91c9742f62a5192f4810002f4793972f444de32f0479462eee9dc62eed953e2eea31642e95db242e3ee6f02e26d17a2e2551c32dfe9ca52df1c0532dec53182dd2c1752db8c6b32d771c742d585b7a2d3a8bb92d2ec19c2d1370da2d0c492f2cf5e89d2cdb97702cd8b1b02cc19fda2cbabf652c9b9c2a2c9b4f842c72e1272c472db92c2bdd7e2c286cbf2c18e5692be18b502bbed0842b9b895c2b7939922b75999f2b6246aa2b5df3ba2b3318932b1bb2282af376052adffb522ad7138e2aac23642aa970922aa15e862aa0cf382a97012b2a91b36c2a6bf2a02a4967b92a3a5d152a35bb552a03675b2a0144af29edc5f629de22a229d664f2
  | 6, 8 => 0x35a261653592ec3c3591c73d3558980c354fe8a03545f5b93543178c35417114351221f134c5507734b54fc0349ca16634996d14348eaec13483af6e3482c89a3479b080345c3c44345724423416765833e00ee633dda83e33d37dce33ab1adf338667e633665c0c33656e84334ab1db33289f1933179d5932f2014632ddc31b32cda42d32bda19b32bcee1b3270d0353267af7f324a5239322a61793222e6fb32160f36320c41293201eaf131f16bc53196c83a31749bf4315540e131477bcc31458b6a313e83d9311e216530c6c19f30b0ed9d30a0816f308cb95d308c56ea306826793060454f305ed37a304489c62ff901a02fde02f32fd9cc532fd05357
  | 6, 9 => 0x3b34db5f3b33e8e53b303f923b117e983aefddba3aeb8cb53ac566ee3abd998f3abb328a3aa69dd83a9ef4f83a7bba8f3a65af693a63e2f43a5a46793a384ab73a31799b3a08d0b939e3e82b39e1dfc439dfb77839c271bb39be004639bddbc439ad80d43983e33f39827f4d396d0f6e3963800b39259661391adaf538f3410c38c268bd389c7a31388e118b387b2a9e386388c1385ec8e53858689d3801582137acaae537a30f80378eeb793779f31f3775852f374c325e3748f53f37454767373ea58c373604d837038fac36d6ed0336c2daf736b68c023693d9ed368bd17a3678605a366cece33652e200363d7ee1363550a735f9b5be35ec4fc935e2c5d0
  | 6, 10 => 0x4095d37e4016a7b34011cba03feb420d3fe631363fe170503fccda6c3fcc3d4b3fb9dce53f68b5743f66eceb3f6479383f60ea063f48c81e3f35d7db3f357ba03f18a07c3f0d17403f0504ce3f0385173eddb1153ed8a3ce3ea6ff1d3ea1c3e33ea163cb3e70bac73e3a64f43e33a7ab3e207f3a3e10334d3dffed743df77bf03df0ee903ddac10a3dbfdf083db768393db6d7b23da10aea3d89bbb03d88c8f63d7269a33d5622633d1fc4d43cfbeaba3ce606333cce54dc3cc8bc903cb40ec83c9a3cf63c7964b23c55fb053c3985383c36836f3c3112243c19786f3c15842d3c046e2a3be7f7453bcc834f3b8099cd3b6a0ca93b3e29463b3adb843b38bf74
  | 6, 11 => 0x464470a64641a006462120fb460fb3a74609356a45f1ff2645ef979045c4120545bc7519458662524586417e4528e5eb451a4d8845160b6144c40fa44498c08c44649b3a445b5f664449c24c44400d4c442d42c943fade9543ea5ecd43e2ed1a43de1a7f43dbd31b43cbfcf343c9baf243be412a43bb62fd43a34d8743a0a6ec43986bba438ac265433c0afb42fab73742c99c0642c69a7542ab7d4b42ab3da9429a70ae428e2cdb4254bad2424fa239424f091342359e544212b09d4210f2cf4208fff341ec053441b1dcdb41a15c47418fe6e0416347be414c79f741454b464143b12a4141537a413cdcac413abf0941308ef441155e8941089f264098d275
  | 6, 12 => 0x4be8cbfe4bcf5e0d4bc13e3c4bb610ec4bb1ccb44b78889b4b74362b4b2c5a394b2772b34b113e464af6a8f64aa888d14a91c3e04a9186e64a8a631c4a7cb99b4a64f6f64a2b778b4a25c1144a0f37594a002b7b49f97ee149eb5deb49e1eac749df58bc497e799e496e22d5494e4b35493e937a4917f17f48d48d6a48d291ea48c860c948a34793489276a1484f567a483a82554837193d482e020b481d8243480d6023480134c747f1362947ed4c4247e3f05247c3ced547bdad0447affa7547833b034782cf6d477b066e476b8c7d47401065472c593846fa5c7246f67d4746f1be1046ee0c2646e5184e46c76c4046a6b790469a2b4b469a01d946527f73
  | 6, 13 => 0x51d808a751a43c04518fca97518b372d5154eee250fd74fb50f52e1950d2d96950ca7d4650b95ac1509ee3bb506ec6e65067279d5034b354501f9e91501b7105500970c75000fdb34ff307674fbfa50d4fbaf9fa4fb416ae4faa48a44f8e22664f80a0404f79499c4f674d0d4f5ead244f1f05124f1e15e94f1736344ee98b7b4ea3dc9b4e8861714e678a744e638d7e4e57cf444e47c7014e3973094e3228564e27f7354e21579c4deabbf34ddcc4a94dd102c94db72e954db527d74dad310a4da4025b4da15aa54d92854a4d6ef4044d6dac684d27e0894d251e534d10dcb94d0b67864cdd10164c9453c24c8d6c244c7b5ef84c2eb4744c1a46d24c1250dc
  | 6, 14 => 0x570ac21256e07a4a56aab0cc56998e475691195d567257fb566e4a325666e982564f04d656475b235637ccb3560359d75601af4f55ef288255e29c2c55de4e6455af57c25587bbaa5585ae1055855d3e5573caa2556fbc0e556ba3f0551ad0d854fbc0e454ed644f54eaceae54dabbbe54cb3a9f54c829a154c0314354b253e854b1f7ad54b10f3154ae349f549b8cb35482578e548180db5461b3185459a8be544a5a16542e7b9c542e167b541ee3ac53f08e0653de039153c3c797537e45e4536bac1a5361ed295352d1f5533c5b1553051557530247aa53000dec52d370a652d0e28052ce356c52cd42d452c3d8de525b1aab5245389d5218f25d52056dd0
  | 6, 15 => 0x5cf4d2525cd6dbfb5cc48cba5c88417b5c6442a35c5a95315c57afe15c5400c05c3200185c27dab95c074fd85c0095205bda70685bafac8c5b97805e5b7c3a935b6b58315b5a05995b3b780c5b32ebff5b31ffa95b25c0045afaeb635afaa1bf5af908cd5ae0715f5ad52cae5aad7fd05aa8f2305aa5b37d5aa561f85a980a625a954a385a92f2375a8a9c4d5a82bfc35a6fc5185a4d0fc25a41816e5a1c09195a127efe59ea6b8359d0c18c59be371759bc0dd159ae457c594220af593ff35e59282cbd5913a4aa5906eacb58e06fef5868ac1b58632e5758550ce0584b57125841244c58040f3c57e7ffa55777458f5767da5e571dd854570fab4e570c62ed
  | 6, 16 => 0x623b2fef61ef7ce361d22e4b61acb03861a18f4e619a1df1616127b160cce7b760c3122b60c3055160c0c54b60a7927060a3eec06090ce0160757dbe60509b4a602a457d5ff87fd45ff288a35fb324ef5fa23d215f968c355f95c87d5f911fc75f90f1ee5f57873f5f5742815f5524415f53c9ff5f4b24da5f4ab62b5f4421ba5f4337ec5f26cc2d5f16e8875efc45c85efaf5ab5ef9c9125eee2f685ed9e9945ed4fa5a5ebcee5f5eb3f0765e8cbbd75e63dae35e6198e25e5027555e4b50c65e30e82c5e1c01c15e119dbf5dfe58745dd032dd5db2fbd25da2436e5d9b55405d54a1855d3e64c15d2b39105d0e41fb5d06a59a5d01630c5cf8f4955cf7d03f
  | 6, 17 => 0x670c46a466f9b45d66f1504a66f07e5966e366c766e107e366ab59c66690a366668c46c966878c3466788788667211096671aa266635d6ce6635ae206621170e661f6d8b65f9e07365f04cc465e3a3aa65b1c52f65b14f3e65af9be56581fc25657ea5c665712574655b0a5465427a236521c88b6508971564b659f1649e736e647b2ff06474ef0f646c32f36462d754645699d56439800064112fd0640fd9c6640f71ee640a9b5f63f1c28d63ecc7b463e588e663dc1fb063ca105a6392aeb76387eea3637b88c6636b1eaa6366481b6365cc7963508bcf63452774633b63b7630bb27962d9dead62834ec4627c153d626757bd625d1b5f625468be624ff913
  | 6, 18 => 0x6e6c60216e5160eb6e427c2b6e1e4e476de87f5a6dd167646dbcc28b6dbc82246d7ce15d6d462ac06d380ad06d1a475d6d14221e6d0a27c86cc822866cb1906a6c9750a16c8b8d4c6c6c57596c6578936c5fa1ff6c14712e6c13a0b16c131de46c1291786c0b11836be3658f6ba384816b7825c16b62c8656b432fa06ad2e0a26ab495f86aaf4e376a974ce56a963e496a750d6d6a5f2a9a6a5522956a4c66796a01ab7769d19ade69cd826569b89e1769877af7696d0a13695a7f9e69255afa69174037690212fa68dfadc368de693668b6b4d468b472d368a4bde0689a5c57688e62de685a7c9d682e6a126805e3e367c1cfa367bb090267b261d167355130
  | 6, 19 => 0x73f2fc8a73dcc70273c7ccd373c1100d73aee3fa737de4b3737a59a37361c2ea7358d2ab734caeea731fcf417317d14d72f46f6372edaf2c72b92d6072897b41728038f4725bed0972143ea77204bd8871fd0d5571f2a8e071f0fc1171ede9b771db57cc71d16ef071ba33bc71a670aa719455f57176df1f71729830716ee3db716ad64a7162fa987132e48d712441c870fb9a3570dfa32e70bb4b4b70b4b304707671cf7075b74f70711bd67061ce1b7049d16d702fb8a070270211700fc5c26fdd77da6fd7207b6fc3cde36fabb0296f90f4156f8de01d6f80445a6f73b1986f546e036f4f97746f2ff0416f267e8c6f0df1656ecbae436e97e09f6e84f166
  | 6, 20 => 0x7a444a0f7a2459997a149e5f7a044b7779f7abfd79eda80e79e4cee479dc0d6e799dbe5f798dabdd796eebac795292f679526ff07927fa5a78f12a1a78ed963c78c1a38178bdb953785f1597785a3f087848f158782094dd77de6bd977cc752077bf204077beef8377abe78d77744bfb77729b8c7753fbaf774eaa58773851a777223e147713062577068a4d76d2ef897694e68a7671a9b3766ca3b6765adcbd765915037638428276084a6975d6fcac75c1648775b96b537566e07c754f7ac4753a7abb751af39674f63a5174d6d54e74c9c7107499627f7493c4e0747c190774690ff074689f7c7464168974628294744fa858743ecf717407ca1a73fa4796
  | 6, 21 => 0x803f422b803105608012ba5680125a637ff6c7217faa9d1c7f758de77f6ef0ba7f51d1eb7f3072e57f2f1f9b7f2e932f7f1adc227f082de07ecadc327ec7cfe27ebb796d7ebb14a77eb9964c7eab87007ea6b0717e83cfa67e6600e87e5a499a7e561b497e4844537e3555f97de8a5117dd5d5b67dcb66367da240927da2137a7d6da2187d43f9b47d40a7707d0c1f4c7cdff2217cdca1437cae1d127c8a54887c7bb8de7c6681337c5e27857c4cd73c7c27d5d37bf1a32a7bb1ae3a7bb056417bb003667ba45b957b9be9987b8ea1d87b85c2767b5c8d817b2c17f27b0a16d17af858007ad760e77aa338077a9e44987a97b8bc7a84557a7a6872bf7a59ca24
  | 6, 22 => 0x861a5b408611b33885d52f1785cc40fc85a0b141858c41cf8578f78b855fd0d9855e527e854fc02f854e96e385408fc5850e466d85028a028500fdbc84faef4c84dccb4d84c0d86c84af8ebd84ad009784a1fbd98446cfac8440437f843c374b8439af0e842a729e84125e4a83fba4e583f443368384ae538376170b83614d50835c61ca832afca283216b7d830b3d6582f1936e82e5501482d9cf9e82bb4f1882a69b5d828ee54e825512738254bf98824f001181ecc77b81eae5cd81d2e59e81cf257e81c2c39281aed30381a9e0e381a6ac4f81a1d5c081901cbe81729c49815a96278111bf8b80c915cb80c3c22a808ff7108069ad3d80694782804dd559
  | 6, 23 => 0x8c5c54338c3c2eb08c224cb48bfa8ec68be91fc38be232f28bdf46858bc59abf8bb137ed8b9791418b6e2c978b51bcc98b22dd288b1be5f78b121a6c8aa654aa8aa3461e8a9efbb48a72b65e8a6a1cc18a1ae8618a0b21968a06ed498a001e7389f2ee6d89ef0f3089e0929689bac38e89b7579889a9dbc0899d1d1c8996c181899352058980ea2f8970b1b18964e1d989612ee4895ee1208926b84988c625e088b8b0e888b7a9e9889c4b4e889b1e44889ae3a8884e98f28834f31e88326e23882d64ee8817587b8805f74e87d883a087ca3325876a65c4875e1704874f3a3c874c40ca8715e09a87112ec686ba2c9386ae57a28687e30e86312f11862ad23c
  | 6, 24 => 0x925c6e2e9249002c92487d5f91e6ed5791aca9409179596a91752b19912c7f739113e54390ea58f290d5e72990bd397390aba97b90a4daa590a4cf1e9092f2bc90802627907eb666907b02ff907948c5906c78e5904e97f2903d756d9022fe67901e14b39007aab69005eb169005b0c68fb963ce8fb3395d8f8041d08f6d99ee8f68ea0f8f58897b8efc54e58ee38c028ea476678ea0b3598e99398d8e8bedb18e73d1928e3259cf8e23c4498dd6bb158db8b7268da8be568da572488da228608d84a4218d8372178d7c57eb8d70c49e8d6d6b188d523b6f8d30c6878ce126a88cdc50198cd863f68c9020d68c8aed638c763ede8c6a76818c6816948c5eddda
  | 6, 25 => 0x97aea6de9761f5a59761ad099758390297269fa697245b3d971e51cd971e04f79713667296ff526196fe56a896e4b52c96d30ce696cd66c596ca345396b121d796927808968ddf07967b719a96702afa96510d26961dd61195fb970795f88d8495f5af5795da5ee895af59f095a917429575ac9b955b14c694e095c194c8807b94ae85c4948e9e0094717efb9462ba9d94540518944d7a88944b9204943b4790943086d5942a331094232c7e9415c43e93dfc3e193a9ea459379e3169374a8b293621e3d935251c393501530933760fb932cc9329301becc92ff237292e607d592e0eae292d0ea7292ce6ccd92cc13e392b88ef0929ce36292949db7927a0d84
  | 6, 26 => 0x9cb705f59cb3406c9caf53bc9c90b40f9c83f1a99c81e5769c6da1fd9c5ded149c3b6e389c1f488e9c1bdd469c0c5c279c045f1b9bfc68159bd6d5f79b96d74d9b9696a99b8c8cc29b7f7d029b705a969b686ca59b52e0149b43a7b69b1bb5e89b0338d49af512d39ade20459ad543079aceef429ab47a219a97309d9a6e4a0c9a6842819a5a7e639a2d307d9a1e77e69a06da6f99e31cfe99df69ef99b8b35899a5d8d799a00bd0998ac4079989c97c9937f8a09912bdf29905c1eb98e6210498d9722098d51edd98ac4769984ba601984a5424983a6a3c9839b91a9828166e9823176a9811d815980c5fc097fd558097f87ef197ef37ec97e58e8a97cb9074
  | 6, 27 => 0xa34ba89da346da19a30732c0a306e971a304027aa2db060ea2c09978a2b11859a2580f52a2080f4ca1f3eb45a1d413bfa1c8e1caa1963f0ba173978fa172e74da15e443ba1593653a15648f7a1378f1da124ce38a0c2dddca08b4f63a07b4c54a038fe88a00036789ffb5fe99f8e981c9f860c5d9f80909d9f3444fe9f2db08d9f150c9a9ef2eb529ee61ae09ea06c749e686f469e559f8c9e5117309e42a1ed9e3ededf9e30911b9dff4cd39decbbd19ddc4ec19dd6d8d89dcf6b729dcf54769db5935f9db502d89dae82859d892c919d85f0ce9d66a6939d5a2d559d5803979d54ffad9d544d899d532d089d1f6fec9d0ef0249cc8bcd79cc292439cbbdc84
  | 6, 28 => 0xa91798bea90a6dfca8e08df2a89ddaf3a891ae52a8680696a8354463a82c2d31a81e7703a7fb0529a7c57c39a7aea868a7aadd88a7a606f9a79b2020a78dbd31a7679a0ea74c888ca7352c74a6f5d577a6de132ba6db7267a6cf0f01a6c5ebfca6aee591a6ae0eeea6953519a6887a7fa67aeecda62f7472a61cb440a61b0447a618ebbba5f74489a5d08473a5b9c8cca5b8e519a5a38837a59f1bd5a594fc67a58dcb58a58d6115a50b9da4a50258b2a4f218d4a4ef51a3a4ed31a2a4be3201a4b9f954a4a340e5a49588d9a48bebcca47427a4a415b59aa40869bea3f04d9fa3e7da8ba3deee07a3aef473a3aad30ea391819aa38eb60ba355abb9a34cb811
  | 6, 29 => 0xafd2b5e1afd0a0d7afc0751faf93e06eaf91fa99af5bc96caf429725aeff1badaefed914aed38f28aed0e963ae877c75ae8465b0ae69320aae4a7110ae3a459cae20cbd3ae1c2f2fadf144beadafb70cada61232ad9591b3ad845ad2ad7ba438ad6bb3f9ad52cb20ad2358f7ad182b0bad0bd27caceceeb3acd4b50fac7db6acac73d6d3ac4f88f3ac4ac59cac484469ac2d6267abf801fdabd872c3abcd8933aba0569cab97bb5dab851faaab750991ab56daf5ab4dad33ab441eb1ab3d83b4ab279f2dab1c6550ab178ec1ab1126b5aabee991aab5de5caa9793ffaa7d7eafaa1a58f5a9abeef2a9a25ebea971d88ca967b509a952a3d9a932ea4da927e609
  | 6, 30 => 0xb5bd2c81b577dbf6b560cc6ab52921e2b5238496b514e96fb4f8b691b4ef4f65b4c9b523b4c04ba0b4b9f531b4b1bcdab4ac7a14b475cf24b448abe3b43f94b1b430ddafb3fe264bb3b9db8fb37dfef4b3785050b358a598b32afe92b32a4245b305a89eb3052fc3b2ea1c55b2e322a0b2d21e99b2a23ef6b271c9d8b2705803b26c6766b258b414b249d523b23210cfb2273fe4b20453a0b1dd7fdeb1d36d3fb1d34a39b1c33376b1857134b1720463b165b5a3b1518b80b0ecd6a3b0e43d06b0bf1527b0bd2598b0965ea4b0895a51b088ee3fb05f4622b05db235b0524cbdb03ba15fb0394243b0249487b018458ab00c713baff52644afe4be8eafdcf8fb
  | 6, 31 => 0xbab015dcba831b02ba793fcaba704d6eba6dbf48ba5837f8ba3bd9edba1a343fba040f35b9f7a6e2b9f37692b9e556a2b9a5028db99f2b1db99a0f15b994dbd5b960281ab948a61fb92ec065b9097407b8d6cd01b8d242ddb8cbfc16b8cbe5e4b8c09a81b8bb1d8cb8b8f57db8ac1506b8a5a5efb88d9d2eb871198bb8675a0eb854da44b8396726b82a2d66b81e5a69b816c095b80a71d5b8025fd4b7b65d2bb7b4f08db7b1869cb7a366fcb78fe42fb74e985db74bcbaab73beef0b738437db72d0ab0b7162664b7139d07b6d6d500b6c6d4c5b6c54c0fb69533f7b6891b2ab665e9e9b6520438b65173b1b6389ca0b6097297b604c80db5f0be62b5e00b40
  | 6, 32 => 0xc0000b1fbffd4df6bff9fabcbfde0114bfb7ce64bf99689bbf911946bf8fd7bebf67a6ecbf620db5bf5a3f77bf50d138bf0ca3f1bf0114adbea236b3be9aa109be8315e6be677f8ebe5d09ffbe3faa1cbe2d286cbe2693fbbdee239fbdebe19ebdea1b94bde482a3bddaeb48bdbae296bd998066bd2b2475bd230321bd2074fbbd0d2cfcbd0b03e3bcfd113ebcd50dd3bcc552a3bcc07c14bcbe1fdbbcb82261bcae2ec9bc9fabb5bc9f6534bc640ccdbc5f363ebc4c0229bc2ad50abc1deffcbc1dcfc6bc0e6f34bba84cd0bb9567c8bb9563e8bb940b97bb7e93f7bb78fa15bb4d0080bb35c8e6bb347462bb341e12baf34b15badb6f9fbac516c9bac25656
  | 6, 33 => 0xc5a11094c59e75ecc59958f9c58abfd0c5597508c5505ba8c54dfa2ec53d9780c50d6eaac4cf874fc4cbe381c4a7ee5ec47b5521c44f8164c432f720c425224bc4034cd6c3feac94c3e3b40cc3d9274fc3d292dec3c051f7c3b503d9c3a23c96c392af7cc379b3ecc35ab58bc34be56bc335e68fc303f270c2f55b28c2a0af9ac2a05befc2a03f58c28bfbdfc266b725c232fe10c2322700c22ab609c21f9c8bc21db647c21cad70c1f99d47c1e25409c1d92f79c1cd0059c1a9de74c1836e93c13ac633c1119527c0eac7e6c0ccab5ac0c89e0ac0c09abec0bef071c0b515ecc0a0f7aec0978a2dc0940acec0730539c011bf63c01171fdc004e44cc00353b1
  | 6, 34 => 0xcb686079cb66e21ecb4886e5cb366b4ccb00d8f5caf85888cae611f3cae1fc6acade44d0cadd4877cad38f64cacad2b7ca650e29ca59c00bca4a10ecc9f14586c9d5535ec9d52bb8c9ad59bcc999f352c98d3df3c95f92b3c94bcca7c93aa1c7c936579cc913cd05c8fa230ec8f81facc8cf723bc8a23fbbc89fea0bc8796decc861cffbc85da213c85d4f38c84a408cc80adcfbc7f74617c7e37840c7caac9ec7ae84afc7a93e0fc7790d20c7766985c74503a7c7402d18c73faf83c73bec75c73372eac6a20a28c69cceeec696a5dac688fbcac682bd46c67b6c83c657bacac63b215cc6335e66c616ba96c61514ecc60c631ec60bfdbac5f72b73c5aa7e8d
  | 6, 35 => 0xd02b1ff2d028e9cad0264963d01f41f3cff088d9cfbdec5bcf7e460ecf6d7179cf69d0a3cf5352afcf4dad23cf49e4dacf47125dcf3f7905cf3d33b5cf30958acef097ceceeefcbecee91731cecf0dfdce600c02ce4944bbce3d82bece37eb19ce0f06f8ce0b4e2bcdf7ec3ecdef792acde3d61bcdd2c2c5cdd28ae8cdc14d5ecd992039cd7439afcd5f040fcd2e02a9cd231f05cd1ed8edcd1590c0cd10ba31cd034539ccf19c38cca573ddcc999afccc94c46dcc7d0274cc59c724cc5336b9cc43321ecc37459dcc2d2a36cc15e9dccc14c776cc148e31cc11cbd7cc11b004cbf582fbcbe2f886cbdfaa51cbc6784acbbfc493cba7a07acb9dd82dcb6cf173
  | 6, 36 => 0xd4ec02b3d4cac705d4c94ab7d4c2106bd4b70d36d49e9185d49cb78fd49ca870d494355cd48cb3fbd47fd08bd459ef53d44b7ad2d4203277d3f4055ad3f270fbd3e48018d3cad621d3bc4a13d35a4ce8d3226381d315fc73d30ef984d2faac93d2dbdfc6d2d3d01bd2c6902ad2bcc8ead2b6a518d2b0e3ded2a7035fd2a393dcd29a3f2dd289a909d26cc9d1d25172c0d2502e8fd24299dcd1c2c4b0d1b7a3f9d1a3798cd19b5927d19a6c09d1690170d15eb9ecd15a4c69d15098f6d0fb1004d0faf1a8d0f87920d0e99b1fd0e47674d0cc87dfd0c36bd4d0ba9363d0b2de2ad0b1d339d09601b8d06f9744d05dc5d2d05607b8d0514e22d04192d6d032dc25
  | 6, 37 => 0xdb6e467edb56490adb4a1c69db48eaf9db1ab155daec4641dad7d92cdac84ddfda9a4ab6da90f8f0da75d3d5da617257da5f3ce8da451a37da4043a8d9d7ea41d9d72340d9d440dad9ab0381d97fc8e3d9586003d9520767d929f383d91be07fd8bc134cd89be6b8d89b3b3dd82c7e7ad7e7aeb6d7aea30dd7a23048d758d931d745f827d7030e84d6fb77a1d6f7c868d6e04b7ad6bd4951d6ba81aed69b2eb5d69311b0d6572792d6440d53d6366da8d63181a8d6230240d6146af8d606e91ed5ef881ad5d527d2d5d31d93d5cc0dd4d5bfbf6ad5afe01cd5a04a35d5957919d582b8dcd57ca830d579ca03d578238bd568b773d55e7994d50c53cbd4f36e81
  | 6, 38 => 0xe007e934dff08f5cdfe60189dfe12afadfdebdeadfceafb5dfab63d3dfa3359bdf9b2bafdf7e91acdf75aac7df33d746df23be9edf182a23df09ba00def09cbfdec3ffd1de9e3e57de989329de846230de2e8696de246280de1fe8c5ddebd722ddea5008ddd9cb45ddd2f7ceddc4a83dddc13115ddb4abc7ddb46de8dda72af5dd93e307dd8dbf1cdd39c8efdd37448ddd36efa1dd329d31dd0a8d56dd068bc1dcfbe3c4dcf0c09ddceac13fdce5d9b9dcc80b3bdcad02b8dca93faadc8024e5dc79e404dc7127e8dc5a9503dc502ae6dc2fcebcdc216462dc1cdfbddc1ae5c0dc194afbdc1624c5dbac415adb9f72c3db982ab3db880d09db79a3cadb7950ef
  | 6, 39 => 0xe4337a17e4228502e41e23bae3fb044de3dbabd3e3d75963e38f7d71e368ab18e35c799fe3415c56e33f4922e300b188e2f37350e2ee9cc1e2dfdcd3e2dfb736e2d4445de2c3367fe29b333ee28d363ee28c8149e2897330e2842d0ce2603485e2349584e226fc49e2233907e2216d29e1fb053ce1ec39a5e1e88f52e1c38495e1c0e00ee1b3c1aae1a654afe1a56f94e1a27677e18e47e4e175c3f0e168c70ae1686a0be1633861e1598475e1554ebee14c3756e13f0746e13be9d2e135b522e11a2a32e0ff092fe0eec47ce0e57557e0d6baa4e0cc79c7e0c4a05be0a9b2d5e0a88165e065e532e05ac0dde02c7f6ee021f484e01f22d2e00f6a0fe0099d8f
  | 6, 40 => 0xea7f4cafea7cb744ea7c2289ea730b57ea68569bea63800cea064b7dea0439c1e9f19c60e9e578c7e9de85a8e9d03ad2e9c96bfce97dba26e93cad25e92a7c6de927d487e90805fae8ee1f46e8c92918e89edf8ee88d4b84e885c85ce87ca502e83944f7e8255088e813940be80a7cd9e80754d2e802e323e7ec2142e7e3c378e7df5759e7974c62e7942bf0e778ff23e72c9ab4e717d9dfe70aa164e6c6b0b6e6622dd7e660c62de63fe7e1e62f5a37e62d59e1e626c09ae6256e65e62436c7e6215e4fe5f13f96e5cdca2fe5af5832e5a7ca1ce5a2c570e5520ea9e54deb55e5396fcce51ad9c1e519465ce4fac21be4f2db4ae4ba6dcce465933ee45d3440
  | 6, 41 => 0xf13b7d4af1378304f12cef4ff1098be0f0f5ccfcf0dc2aa3f0dab8cef0bc8370f0ac966ef09d9971f0909a69f068c24ef042964eeff65784efdbb8f5efb47e92efb43543efa8af33ef768df2ef6de54aef56d08def161545eed4ee9beed4dc10ee833659ee80b261ee762d9cee2cc0eaee1f2e05edfe2e8beded11d2ed8f562eed8e2919ed682b60ed62798fed61a48aed50258ced3fcde0ed3d852eed369c59ecfcada1ec690b7eec5d70a4ec490353ec41e588ec41c299ec12c2e9ebe0cf33ebb17d13ebaf3b12eb8db9c2eb878eefeb4889e1eb218b1beb19a352eb175e51eaf979e2eae53380eadfc42aead30ed0eac2dfeceab98928ea9ba96dea88b906
  | 6, 42 => 0xf73394e9f72afb4cf71429d6f6e77c2df6cf1cf7f6bc5e29f6baec54f6a54969f69b13b6f64b1d93f630f00ff61500dbf6128320f5e7b8ccf5e7239af5dacaabf5a88300f5a65c3cf5a25667f57f4455f5734773f570e60af55da707f5465c5af5462cecf5460c5af54135cbf5155268f5108d2bf4e4e716f4e41876f4ddc75ff4d6245ef4a8dc1cf468390df4163e31f40eb2f4f3fa0dfcf3f9d45ef3b4f85bf3af46b9f3902fddf35dc4f7f34ff844f334247ef3292da9f2edbf85f2dcc044f2cefa01f2afd637f2a788aaf29b0e88f26255c6f253f744f225bbb7f2225892f212ad8ef1e10263f18240daf16eff62f16ded48f16cf58ff15b8343f140659f
  | 6, 43 => 0xfca6f0cefca47da8fca1b134fc964010fc9147a8fc8bdfccfc80537efc471299fc4496c0fc412c40fc15fb48fbe52acffb8e573bfb89a348fb677209fb2b1d68fb216951fb051340fae49ed7fadfc848fadfbda4fac9d792fac96e6ffabceb67fab971d8fab5ebd9fa9e2a6dfa95c269fa907c13fa7dc7aafa625dc8fa59b48dfa493175fa3b7485fa2f28b6fa2ca798f9ffc893f9fbf3b0f996c049f973b633f963ea9af94d85a3f945d06af9291d39f8f7c24bf8d91680f8d8f5acf8b58e02f8885e5ff8867a53f87e283ff868503df841b76df818eb56f8048daaf7caefdcf7c5dcc1f7ae4812f791152af781eefef77cca8af77615d5f76e710ff73c304a
  | 6, 44 => 0xffea3b20ffe6dcc9ffe2ae78ffdffc19ffcdfed7ffc92848ffc1f434ffbdabbfffad3fd8ff7f26a1ff753840ff6e186dff599669ff3eff80ff2d1a91ff2603f0ff13f26afef176aafede5a23fed48bb6febae1bffea69ebffe94529afe8f32dcfe8d4fd5fe80a957fe7bd2c8fe32bd06fe1f5035fe1889b2fdfed752fdfed3fafdf21ea0fdda5d7afdd207b7fdc4daeefdafce7cfda1cc95fda16041fd98b8fbfd8f2cebfd689533fd66c216fd61eb87fd16224afd0b2ed2fce9cd6efcd5ac41fcd1e059fcbe0ad5fcb9bd0d
  | 7, 0 => 0x1a7060ed1a4c688b1a14885b1a0fb1cc1a053ebc19e3579419c45e5418e499a018dc7aaf17fbc88f177e87ac16d186f8163fe2eb15a71cec1550288014ecd21f148863f31468f87a1464c7e813a139f013567e6912a67e2d1240e3961227ae8811fc396a11785a7410ed2df110e85762104786801041971e1036f8d60fd568ce0fbd3f360fb6f6d10faa640f0f0260ba0e6d31dd0e1c23b80c94d4dd0bbb60490b95e6830a79df860a625f7c0a435b170921fd80091bc92c0911589f0874fc7307e169e4074316e90718309706b4a1570657c985062624d40620e99a0564f2f40458878d044cb8d60447e2470387678202ba013b0239403801b641ac00c68e68
  | 7, 1 => 0x3a9ef4f83a63e2f43983e33f396d0f6e38c9eb16380242eb37b9a1d8378eeb79370b87d33706b14436af15f8364a4db335db991834996d1434244cd333dd8ea331bbbe5531591f8f30983968305ed37a2dd52a4b2d2ec19c2cc19fda2c1b9e9a2b11d46e2aa5a5c729e79ab829ac770a2975b70c292b7fe527a96b342784bbb7277fe528271756642654ccfc2652d62d264dff9e2522e77224bd8a78249d61082474b238246fdba9240f300f240767322344c37d2329e705231b176622e7d85c22e0944b21eb28ab21c69581213b338821116d4c2094c343207b194c1fdf87c21f6545a61e0163cd1dfc70dc1c69f4651c311d641c2d5a561afd6b9b1af627c2
  | 7, 2 => 0x54a8fd2553f5649553de039153c2227e539d138e5391208552825055523241d650d7a08f50b6e673501b71055005f49a4ee98b7b4d0b67864cdd78354c71e21e4c2eb4744c2c264e4b7aca9c4b3751b44abbda994ab5f99c4a70b9254a25c11449ce25c84989f50f49860ae14961f8a1494e4b3548534c1b48483b8247abd11a477de1c94721669146fc9e734638bc034543429c451122b944a51890444636414442ab3143fade9543e9a7ca43cbfcf34370c8e142e8a51642ab3da94238598041a37f5040d654c540bef3c1408ebacf403a9e373fa6660a3f6af7753f4d42f43e9b48293d5622633d4ba73d3ce606333c55fb053c1cffa13bc27ef03ae318bf
  | 7, 3 => 0x775d86a777597b317713062575d6fcac75b96b53757f62b275706a7574be4a5f748c7dac7407ca1a7357987a730a8292721fbe9c71f4eae17023c50b7010d4096fe1fc7f6ee6bfc56ecbae436df8020e6decaa006dc3019c6daaec266cb2dc486b1f38d56a34a1546a303e1069c0e251698729596902bbca6895ca2568420393672497d56658f81964d0a7a46486d20264195bca63ca105a638b81de636b1eaa63526a756319122062227bba61f7de6b5fa284fe5fa23d215f4ab62b5e63dae35d6d0d235cc48cba5cc46df85af908cd5a42a6b559f7ac1558f63c6558f1d00358550ce057da183757aeab8f56fd873c56d22bfd56c9611c55a0467355997261
  | 7, 4 => 0x9dcf6b729d790b7a9d544d899d1f6fec9c0c5c279bc0aa169b069df19a1964e499e6bcf199c270789913292697e33a6b95eb042e94b9ce78949eeb849374a8b293621e3d92e607d5929fdabb91df43879113e543907948c5904e97f2903d756d8feb42498e23c4498dd355718bcce9078bc0cecc8aef01868aab8d5f8a9449448a8f72b589a9dbc089645a898902944a8816384d8749fe0e84d4feab84ad009783f3b09a83e8b5e682fcbece812576f38114018c80c7cbd680ae66f57fad04137f95e64c7ebb14a77eb9f2877eb9964c7e891f7a7db7c2577d43f9b47c4cd73c7b68356a7a364fe07a230fa47a0369e279bb6d7078f12a1a788f6c3178582beb
  | 7, 5 => 0xc22ab609c1d8da44c1c86a5bc125f06cbffd4df6bfbccff6be913716be2acb1dbda93293bd59f062bc7943d8bc640ccdbb341e12bad0695ab9a07a9fb960281ab8ac1506b7fd9d69b7de59b4b5f0be62b4a3fd61b47a54fdb3e83135b2ef4dd7b2a3e9edb2373e51b20d95edb1720463b038cdb0af93e06eadcb6826adb9122bad6b8212ace314b5acde3e26ac759e7dac70c7eeabb325faab97bb5dab3e2563ab29c3e5aa1a58f5a8d16653a876d14da828d88ca744ebc3a66fc64aa62f7472a6025012a5a38837a566c7cea533b691a4a5e337a3ff4a9ca3f909bba3f04d9fa3954a7ca2c94220a1d413bfa15648f7a0863de99e99734f9e90b7339e27559d
  | 7, 6 => 0xe57e4783e5549f1fe444800be178226be17805f1e13f0746e09e1052e0842ea5df7f7a95df287904de315142ddf6937addbd1ad3dd0d473ddceac13fdc3084fbdc186f85dbc30ec3db1e1da6daf47542d9ec5d2dd88f1b14d7bb76b2d7735298d6dc53aed6572792d5d527d2d57ca830d579ca03d55e7994d48aa8d2d2982310d23793b9d21de9c2d1f6c33cd1d8a209d1cd1ad8d1b845a8d0fd7416d01a3397cf1251a3ce1d5439ce10085dcdf7ec3ecdef792acdb1a519cd442ee1cccf1c41cba80f32cb523ccdcb321019caab03fbca6f9eefc890eb3ec84a408cc83e44ebc75c9e4cc6d05b76c60bfdbac59e75ecc5700b44c4261685c3c051f7c308c8ff
  | 7, 7 => 0xff8168a2ff13f26afe95579cfe8f0ff1fdf0d62dfdedc52ffd637212fd61eb87fd5a6acffd1d9b12fc9147a8fba20aa8fb854e1dfb04c917fb02aea3fafda435fa493175f91910bef87470a8f8151d1ef7eb74baf735a148f6194ea3f4e4e716f3b4f85bf39a6816f3959187f33df63bf31a83f6f26a795bf2563945f1dd6eadf1474e22f12da906f128d277f1252440f1098be0effdba4beff65784efa8af33ef92fa52ef6113a7eeaf4520ee82f3c0ed2719abecf6a2d9ebb17d13eac8395deaba5a9beab7ce76ea9ba96dea88b906ea42dbb7ea01995be987dfbbe88e5102e864a89ee7fdc9d6e7ec2142e75c6b78e732c314e59d0667
  | 8, 0 => 0xff8168a289a9dbc07a230fa478f12a1a771306256cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1824010080000018414aa4001c6020000000005289824018085851200c042c8010a60200324c5204000000108050049038c068028900602001000a202001022010030500214c04aa8010a60200000801056aa0042980800841008080000080200000280e20400000010828004000880882800926020040085201000800510015480008c05a82890060200000000036820042980d0085038c0400070804000010002200
  | 1 => 0x2464902000400388100000000008d132440302001006010080006038811aa2890060216400493010010a4210200000028415928010a602c9344403020010020100000c0200804000101c40855400493010011a20100000040088000042880408000000000668a0042980944c0200c04002000c4080021440200000800510200100324810a220900602000000a1000000000001000c910081000090804044140085301
  | 2 => 0x19201102000840288100042804402000484920100004031020004103880400000000000003080201000000308100000100410000000820000144802010001407100800d1210810000810a40200104022040000c0710080000008408004001c402003040a201000200510080010018810006480c408000080e201001202010100049100801a88010a60251030803012898a4018080000100409aa800926020021040204
  | 3 => 0x1920510215480100c04004000c40200214c12010008220102000410288100080092402000180a201001a2051020004003880800000000020020402201000140110080100314810000010a208002140e2010010a2010100100314808006080440200048852010000c0510200090304804004081c4020024402201000100310080012100810002481c402000000a102a890020180800c10388040000004208000000e101
  | 4 => 0x1020510200108304804004288240200000841040020064900800c90188040004182402003240e2010001007100800c1300804006280440800200022010018203100800c9214804a26210060200000061000000005082000910388040001014408000200220100000608808008100881000409004094021402301a010a0318080100214810000880c4080031480201000a001102000c5008804000100c4020032402201
  | 5 => 0x1a24290080041018810004080c402000000610400020649008004102880680489886020010006202001202090080010038804006281c40295400853010001c01100c0012214c04006080c4080034440204000a005102000c9104810002090a40200344402020021842900800c910080800070144028140085301000006488200100038804006281440800410c120200000200828000202880400001002020020406204
  | 6 => 0x18201102000d0204810006800440200314c92040021201100800c0018804000681840200000c0101602004298080004028810002080440200104802010018a20101000853008040062814402000440a20400182061008004103881000201004000001802204000924090080000020414006880440200124c1201001a042900801002348040048004408c54008530100000010808000c02080400828104030140085301
  | 7 => 0x10a03100800d100881000000922020024440201000004088080000324404004000440800000c5101001800710080080100804000018a2040000041101000822010080000104410000001420200000801040020a6490200040028804000000c20255200063010020801102000400088100002014400001240220100108011020009110081000608144080024440202000006288200101214804000001c2080001802201
  | 8 => 0x18a6210080090018804008099240800144022010018807100800c920481000001822040000009101001884010080040038804006280c402003100220100192401020009001881000288144080000008101001a00310080040008804004298a40200000c91020000040882000850388100008014408000000e102000000608080091310804004280c408002000a20400000608820005103880400620144020000085101
  | 9 => 0x8020200000c410100020031008000023440400429024020030002201000000288080011038804006490a40800000051040000006880800810388100028004402003000a201000a20110200085028810004001c4080024402204001000310200085008810002801c4020010406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x200
  | 4, 0 => 0x9000220d068341a0d08010080f07034180402028160a048200807030080a04020000602
  | 4, 1 => 0xa01042040b86408200387c3c01010343a1d0e03436040d064080d0c05c2c150a0080013
  | 4, 2 => 0xa8800424008341e11138280c04050842626038940821020902207020104601030680822
  | 4, 3 => 0x118341204160a83801078345002158a8401d08074220a148a03a280e87c080d020842002
  | 4, 4 => 0x308408040d04c08040d0083832020281e010c8104e3115034602f100845c1d05054142d
  | 4, 5 => 0x1b804082a008d866211a874681b10810322702068182f198a808210e0103a02008486602
  | 4, 6 => 0xa0080800000840e270501c34280081478060203476041d0ac201e1c8044038068a86410
  | 4, 7 => 0x1f8100e040881c842f068bc02410c8040e1615834803f00800081d1f0107a04038040000
  | 4, 8 => 0x990c343c068640e04020800e01090e41a0d0405008300985c0e2000834081d0e0840e2e
  | 4, 9 => 0x91182c4502010080410834881d02034340d008ac04010201c0811020040201020700406
  | 4, 10 => 0x20001a32020688604020080e470a80036190d07428140886408041c0100e06
  | 5, 0 => 0x29144100806810a02c0e13c844e11934084c2108c9629040b0384a0b8343849110340848
  | 5, 1 => 0x12044a8042e87c22472e16c105a27964185815134ae4d2b1548454210341a041101c9053
  | 5, 2 => 0x6934b2042119408043218cc4310b87008211318452602f85cb20420178080406810083d
  | 5, 3 => 0x249b47a221f10808171e85c081a1b120ba682c830d8322c9acd66a1e81046693419ca866
  | 5, 4 => 0x21174b259368f81a4e111c8080d10010ac59279c41a3d02020da4238150a85b379b8be56
  | 5, 5 => 0x1f810087838190083d3b8281004390c8dc0d3b1642e593a83022753a1cc9e0428120081c
  | 5, 6 => 0x409641a6334200f6540e1fc100d101f80c0827820627e04034467d3e1ec487a3c810d82c
  | 5, 7 => 0x6090440740870443d2b8e8103a1e890105727168f20d1d9c03c7002208466b13034083d
  | 5, 8 => 0xa2190a421fa10281c0e05102600f95c1a0a1482064081d0902e70419501a7b108fc9c7c
  | 5, 9 => 0x4296c9c0831011188b2a229066b02224383d3d844c02c2a1881a880221c08232a17c2824
  | 5, 10 => 0x6a446c901216416870012c4800159a4628f3d87008593d1884c7b431a0c88e102347e81
  | 5, 11 => 0x4b108901c03254ec754a05c380d3c8fc6e0449908fa082c9089e781324030082a1389292
  | 5, 12 => 0x498902e264d9080a2628a68b23f1f8112c992713d203e0226014044b89096660e830083d
  | 5, 13 => 0x359e51a9c2c81042960205c384f3a83410023e950104d1f150b24f05830900d3a8213089
  | 5, 14 => 0x2c8113c0b068981a3d4d8203849068789c4a0681008422983440084e8204c2913010ea5b
  | 5, 15 => 0x603c08172a1504c0b51a5892a248284aa0400280a66b3206408891e8350e0d4f95c1042
  | 5, 16 => 0x1e860080d160106e1e118fcc8043ca6c1a421d164da170e08d488621268e4890a1503a04
  | 5, 17 => 0x3312d36231ea58461c13820463d511348a1f12070b208341c02e89080309ca53c1503448
  | 5, 18 => 0x2b298ba79068349c862c810cc0d14810c0081b0b10e122112c627206a50385326884d054
  | 5, 19 => 0x4250224b3d96ca889541ed2ca706810080404164b25602010c87006834b82350834e40e
  | 5, 20 => 0x1b8b8384e1206d2017558b0f6aa5505d54a9040dcb219261d4a89d2b010103d18811523d
  | 5, 21 => 0x568e808870b82084541f88d380b02258b6084b05c6a854a0985214259647a0d212b084aa
  | 5, 22 => 0x3c05d20043408c22242696474ae2f92c461706a50a09c44810d8560206438701e95cac04
  | 5, 23 => 0x5820c043d269642e24068701a54480b01a902b9e5447d11834082606abd0c593587c0864
  | 5, 24 => 0x4b1e81a1e2b835362c3a88c38310693c7a96020f4a6041f9c0480d210e93c54271503826
  | 5, 25 => 0x2c9991a2d1397cd885061080e790e034083a2c9901a3d520ec9c0d020903c0d0227408b1
  | 5, 26 => 0x4e9d4d02c56190164c2105c141d1890808570b95892641d0f968b34385c264e021756496
  | 5, 27 => 0xa1e89c230201084230b924489b02148380d279ec463e46a14483d2988c9a562c9080810
  | 5, 28 => 0x81381a0d120343804268d8f2972d8f41a192ca7408420222458423a8909c3a1e938085d
  | 5, 29 => 0x2403400363c9e09cb51d9ac0827469a010551216c460b11a4120102a0100823120340848
  | 5, 30 => 0x510102e484b108081c272e57042118f8fa045b8347c0433174a8265b1c03249020400804
  | 5, 31 => 0x51890b6a92daf0846c46028a8bb120907a1c069d400903814846700b9343808068f57481
  | 5, 32 => 0x50e89c4e020206e75121917a2405034cca605204d054271f46485481d47a0a0409d1a4d
  | 5, 33 => 0x2a030083d04011067d191f4ea5921120ac3d602fc4890330f4d6480e12c481e5f1d41019
  | 5, 34 => 0x4134d0420b870200d211509e141e9d410045f304ea1721028d8042a0d8d60440a58b204
  | 5, 35 => 0x6193c164e40b08a68d022142e425f034106e02070d054021ecdc853807008231ea412c4b
  | 5, 36 => 0x2101020182e89c6219081ac2e97020341a102c89c1a420688cc8901b8c81a08188101ab1
  | 5, 37 => 0x11950b2263623458044085c10902a01008140217c44c42b0fcba542105c74c31c8102e0a
  | 5, 38 => 0x608c1a37020107a1811834ba5f210b1269041870100848108100d2b0340804278f40854
  | 5, 39 => 0xf258ee5321b18084e2ea503875042f44c4224021444f06a14faac483141a4202274465b
  | 5, 40 => 0x40194084d4b034100424034aa1402010a89602150ac3d4705cae5d268cd207e030701a5b
  | 5, 41 => 0x3a835284b3b804660d240c808083a9b4301764020b29a069388427639c158042e0209c5f
  | 5, 42 => 0xbb2c0804041a008640e145022716034eaca38030347b30958585b023247a042c9a0a848
  | 5, 43 => 0x148109a59668fc840406a8c101f621ec04762a010be042101038cc2a1b0ec0d1e9080876
  | 5, 44 => 0x1185d9e0240010386b5d3387a6750108c4232f85d361c068701a490215008083b8116e8d
  | 5, 45 => 0x6a883a0d0c1ac08d12a08d2090348801a042b020740b1195010a9449a1023d680906404
  | 5, 46 => 0x69a0e00d3b93c48323a990487d4496cd8d5429650cd4698201a04380b1a44204050b64b
  | 5, 47 => 0x6a0342e29032507a1c1e9341027210991259481909c243203554082a1642e59020101698
  | 5, 48 => 0x131653a96340109c645e011ae640c8b0086e34068a6a302358a85f4802c088d18958d625
  | 5, 49 => 0x418101021022796e1c3d965a82c3a8842e5402150388316108ea0402218920d020101017
  | 5, 50 => 0x508c5407069080e361600834770680cba0d1ea7458830695448782d891b03d272789c59
  | 5, 51 => 0x27a591a08211206c0d6d96484903a834d63d02098086806811b4170696408046caf07a75
  | 5, 52 => 0x389804274d83554dc10034f0900216446724f1512c040b8f4840426800086b2d0114623
  | 5, 53 => 0x824064173c920467d551d41059069e4a8de02170103d6e874fc0626a74ea83139644808
  | 5, 54 => 0x1f810087e021084c310baa808172816484040223416943201120086f88906360585cc859
  | 5, 55 => 0x6834b26b701507a276882020290405c462c038e82e0806834be4e19090fa0811150b224
  | 5, 56 => 0x689d067d708901a0d13034ea0d02010105f1185c04bc068341a5106ad91a83481841a1c
  | 5, 57 => 0x24a249a7e031501a5413810d6080b811c475430341a7929020ea04460102e5b188905811
  | 5, 58 => 0x12234a4e42ba04c00471810f0083c9a034172b9512c6824af0228f12108ce2306834086c
  | 5, 59 => 0x4a010843612010080d0b88c080d2c908be0412010d03d020342e043ba88084b0e8f4ea90
  | 5, 60 => 0x628084e6131d4083d2a031202c06a8c0c2702010e02702034ea0421035ca660205c083d
  | 5, 61 => 0x11a40c652368204008108201a0d04035ce1738034a87b4ea14aa086a80838312597c7ca7
  | 5, 62 => 0x210a48404123ad786b06240b65b6a0f4e8040e1edd46c1190808e94a2dc5882740703831
  | 5, 63 => 0x4a010384b4a164103d421743a753a810d620371901029040407a2206965d8044e810462c
  | 5, 64 => 0x1c17e31278442e0d321251a170d090c69d10a582068
  | 6, 0 => 0x7a23dc2232108d4e1779bc8b223789d4b2e30c3c1da0461980b29c53bbd1eee0e091da71
  | 6, 1 => 0x539d446e37b0e9262c2c88cb21711af1e2171622c48f030a84bec37a81178f0570911a61
  | 6, 2 => 0x5e180c2042cbe008560205c58080b834ea042a36142bc119a0b2c3388f4e0232b08dee04
  | 6, 3 => 0x1e9d5fa5b2e98008e161964ac2361a3c7af14597c10bc06bf0c8fb2c9481ae37d2f4c2f9
  | 6, 4 => 0x24159c2041e8ddfe6047835e2f2259b120241ea3dfca750af12c8d38bd186c3473e80859
  | 6, 5 => 0x2b2f203001196408041185de8237a29d342c46bd928231623cc02c3aa8578f80c0f5da59
  | 6, 6 => 0x2190ee5461a9c7af471a3d78592b010ea64508b11abc4ac00383d0238458f10215cc860
  | 6, 7 => 0x123c8ac610e0b008a73030c461c0208c7a8b3008cd0a753964467511a883823479349c78
  | 6, 8 => 0x47964ac042d984c03d2c8f408bc5e165e82c2cbc838ed7908ca4596c090467527285f0e1
  | 6, 9 => 0x478107e240229e0059303c41ac30240c08082729cb2425e2c41a4f3003458947a0f44702
  | 6, 10 => 0x243f0b21718980087530be0ac3d822707a9045180462302285f03d2b29d022c2c8101604
  | 6, 11 => 0x119d5863d303ee0a6b2c9c178e1020f5e0602108c082c16158087b5e3854e5911958c223
  | 6, 12 => 0x2070308f0e15178e13abc4ac233a9d51e560b9098623271f42eed160e87af31e95c083d
  | 6, 13 => 0x7688c3875323ecbe041eaf1e8572ca94b3005e181781c3a811f700118354ef878a9ca64d
  | 6, 14 => 0x53a40f0576c1a2007538a9cea777a164ea598030c586461810b29c023c458617e8911e48
  | 6, 15 => 0x7a0f4be0d61a2cb26b11a3c466130af07ae22c81210902bc1cc2612123d87061ea9d4259
  | 6, 16 => 0x803606c613a9e2121c11a0d7804618b06475618b058e17e37986a13b984ea423a9d40804
  | 6, 17 => 0x1183542751b42818fd1e88c58185e3c0c2753027e0c2376810be60309fc9e3d71a9c7a23
  | 6, 18 => 0xe02c84592b2f1c2750c3c0c2235e08d783d3aaf0eaa1069d586bc0e2849c59273c58661
  | 6, 19 => 0x800103cbc85bc0384c2ca70c259270f4c0040210846757d89084042c980b2c3321d4ea59
  | 6, 20 => 0x2c9658642119dc08e30208cc8d81e810c308341c4467550bd448426195142042cc311e42
  | 6, 21 => 0x20f586ed1ec3c6e563042dfa60163861c5d7c16586ed0208d4f0d1e984fe5f85a3de03d
  | 6, 22 => 0x8597c090c1eaf0588f0e3e038231e871f442163c8b26118964463d2fb8408f0781654ee3
  | 6, 23 => 0xe3d046a730284460402448c85d483d8c0ed6188e22fb2b3b520bc881d47b0b1ea3d1ed8
  | 6, 24 => 0x800f4b2bc7a2f04657021de188f1198446781e8b07e59020b216bc11c00ea6c020b01068
  | 6, 25 => 0x7199178bc3222db0f5059ddf4231238600c370c19865b479ec580d3030d203d5f1d5b060
  | 6, 26 => 0x29360b2ed211648460801861660119d4582330a9c083d80108084247908b20811af00859
  | 6, 27 => 0x790f4c20468010b6596193808238a2f1fa8f2995e261c478f5163d3ab60d6a1020b20060
  | 6, 28 => 0x380b210892c980087b0e1d4087561b0cc1081ea0538601187046493ac56007511a3db004
  | 6, 29 => 0x2c8f542428c010961745c5de63d2c8b1c2590242d86230e40cb2611e810382c86bc96d16
  | 6, 30 => 0x6188cb2c31e8b0a82370c02069480070fa750201216573c3e84604300b0b2758623d780c
  | 6, 31 => 0x769d5e25d5e33978041e81008f32cbb4462c70b1408592cbc0587511964c004160b0e060
  | 6, 32 => 0x8030c7a57301643c3d118b0e2591ec2cac610b9d4460461a714e177a274622c0240c4623
  | 6, 33 => 0x119a09c8f163b47a0430a70b22c1b1654261118b0462c3029c2f06618711e2376965c2f0
  | 6, 34 => 0x5b0c90602c8f4629c02012060806965fb008c83446043007186593a9d4183d2cb85da4e
  | 6, 35 => 0x47bb4b2f31638c9cbc2708c48bc3599186592d964ab1b161d4c2fb53810463d73c68b23d
  | 6, 36 => 0x2c9c51e810e1d5424d618dc08427098090a10f08da44f1ec2d871c3aa2c08a70b96484af
  | 6, 37 => 0x8f0f4c02c76b8c7a040688de8232b0f542041190811032b1642e905e1d448613a9c63a3d
  | 6, 38 => 0x90184c02347964b2813eaf23e598312838612ca0ce22c3a88dc2e10201200f8819d47aa1
  | 6, 39 => 0x11bd11e4b53964b20448180c22438984b2610213858701ec2cb25d880b0aec7323c9e223
  | 6, 40 => 0x1e8f4b2043e810c2756c109b0232c88c7af12c88d86230e16617192b0718675539d47afb
  | 6, 41 => 0x5088cb29d1b430e25b11830d623041b4eae330430ac613087178647688dc2567c1d4c82c
  | 6, 42 => 0x458f49cda2708cac0486400b23d3240192f427164d6fb160f51e7511890385e2c958ea3d
  | 6, 43 => 0x2c88c9e5916109862c7d3e1e2e10407c467581a7200563088c9c612b0707a043a181f859
  | 6, 44 => 0x76980ad0053a3dea612e88de81780190a4751e8b0eaf52b184482378a2e18232c9d4b259
  | 6, 45 => 0x40981f0048f23d2c59800902004040b0e2523aa71790040164b25b0208d17001185c469c
  | 6, 46 => 0x2d8b0580d1ea3c96a238a2d1ee32cc2c1ad12c9651e17539c0c1102d8b178f1119389e04
  | 6, 47 => 0x1ebe8587d47b60ea3f4e165e1002b9814ea10e484c0c350821f6d82bc00c02c2c9d44823
  | 6, 48 => 0xe1ad788f31164c2df241807a8f06be07a59388b1e4593a890465630871e40c8c834845d
  | 6, 49 => 0x3230de29002184ac641eaf046267dc1c08592cbc54ebc791d446047688d4204160b1e423
  | 6, 50 => 0x38964090826be08417118f51ebc2caf046753a9a4462302164eaed7d13846042c88d862c
  | 6, 51 => 0x7a09920311e8351e491e965e23d40a707af211965da1c0ba2e472246984b2f22ca84b21c
  | 6, 52 => 0x18b61c2983aa9c966b02279da3d023c846897f88c088f023eceaed38180845630ba808e1
  | 6, 53 => 0x619f4622306bc410f15e42047003240c584f30c013a6147a594e231e9647a5953be83910
  | 6, 54 => 0x61af0c07544c0dc253484907a710240c7afa0688c08c30e1380804121d408ed481ad1617
  | 6, 55 => 0x2109e85911bd4b3002cbc0c22311a3cd09d5e3e9da3d8f0f5022316158c22c02285c2f0
  | 6, 56 => 0x5123cc2c32caf178562c8b138232ba1810e10e08caa0853a3dca60322de00bc1b3c116f1
  | 6, 57 => 0x92810c2d880139c6233abb4c0c32b184385953c01168f0599174e1480f5e8564e08c4604
  | 6, 58 => 0x1193cc849308e94e2461bb4c12647870c2d81e958c2a0118f5ea1776bd2001e7c164388f
  | 6, 59 => 0x938f4583d02071b06805be8b28f53a40ae23160de00f0300f4461c13899e21c7c23c188f
  | 6, 60 => 0x45af07aa7800123c230405c9d00301d51e617688c58608faf01a611fa849c8f7c15818c3
  | 6, 61 => 0x50a3c9ca73a8f438490e2f0f6f81f88ce223271d5868916138583d30158086461a70c328
  | 6, 62 => 0x8022c2e5980180ea56069841a3d2cbc4466136360580470980c3292115846a7119087a23
  | 6, 63 => 0x211d408bc3aaf1b0f45081046593408d42e15e29c461c53a7600f078b8408754b3e046c3
  | 6, 64 => 0x28061e0592b011da9c2c980082361bb4846116010b2532112544ed479d51e23213c4c308
  | 6, 65 => 0x7d18448605e1d47a615e22d86751f95978d85395d1e5695010ea8b11990b2d861981786c
  | 6, 66 => 0x3abc410230e30e00c3768fde41c1ea251f008022cc07511a3de8bc022851e561ebc092c3
  | 6, 67 => 0x323b5f4f03001058600429e0e3d1b08c842c309d54259162f120232a284eabc46b0c4656
  | 6, 68 => 0x119649ce10e07008a72cb0cc04e2b18448231617d04594798038901608c089c4808dc604
  | 6, 69 => 0x11bfceaed04164088f30990587524a4046ed3088cc8042701046f5301657859801c458f0
  | 6, 70 => 0xe384b28f50bedec94388b07a0402211e45976a891275538f5868f80175e29b3a8b0581c
  | 6, 71 => 0x2b010c2902cbe18642793600842020b11261023c58623118b0849d11a58ea23302f1863a
  | 6, 72 => 0x801e808590229ceaf03008d1e752b3fc385302432562c0e30d7ec3163b4eee17905d1e61
  | 6, 73 => 0x1e8f542a7793c44675860b0d82385a3c38ed2cbc8b28d61980082c02384080b790107a04
  | 6, 74 => 0x120dde4681ec00ae7550bb4460d06b0c469051400ea172b3b610232c8f51f00618f51e3d
  | 6, 75 => 0x3036200a11eb0c08c31e981f42c3089d1a7b11a9d788f273b446590242c5808961814e1e
  | 6, 76 => 0x201008f045b60ae2c76964460b3d9202e1c801c00864804b600235ab841a231f965e817
  | 6, 77 => 0x1e980ac6178964b2bc301e07aa74e010c89d4b1d458591eaf010f2509925f2e5e0f408bc
  | 6, 78 => 0x214c48bc02182168f118dc1af45e1d4b2600208dc2546c2854f0050b611edd769850223
  | 6, 79 => 0x7c164c05945b6218bc2747cc07506811861c2ca71fe4d21034ea082c96601036c150460d
  | 6, 80 => 0x7aa84b2230208db0ed0e0b0c06081b0c58a74e1d4488f11a3e06606a8702e6002070c023
  | 6, 81 => 0x30af11e2c7b2509cf10b9b07afb8398084a12cbc9f423301651ed81b05de02c5e29d7875
  | 6, 82 => 0x2c8114e2c3abf11a232cc00d0237d3c4aca71ea2d86561205da8bc069801056304407a3d
  | 6, 83 => 0xe23cf8231218661000f13d1e601d0f51e592c88dda591e81116643a834462c7a9d43861
  | 6, 84 => 0x769d5c24211c7cb22302040eaa13a8f4b22353bec58591622c48f161af07a2350a9c46a7
  | 6, 85 => 0x3030df65947984650b0e1507a23069591731068704608021d51e042108c084e0e08cea59
  | 6, 86 => 0x1ec7c7a59241d586a77096586682b0f4c8f211a3cc2f483a3d78570416438f181870c8f8
  | 6, 87 => 0x4901138421ea2d86592b2f0085953c300856020f4ac61860f484f116168d8241ecc8470c
  | 6, 88 => 0x2caf0ac2c1e8f40804273fc1b33041594e4e2c9dc483d709d49cea309a142e30e1394e59
  | 6, 89 => 0x10c25626bd928230e166165612010a90c508f408c3
  | 7, 0 => 0x9a0f47a3d3a9d542f13ac007a230e01046e3119d4e2c311a9ceae32c958c23d47810eaa7
  | 7, 1 => 0x3a9d4ac612c8f51e9c119d5e060119d4467538b611e3d7c1d43823781c66ac33a88cea59
  | 7, 2 => 0x30a2d393561cd0ea592b185f0c34e3d046751188cea751e8707b001e8f4461c30164b23d
  | 7, 3 => 0x308f4c0c33a8f4b2619ab0ceafb9a08cc03d6c16600755e1847b353a965422c2cbe84656
  | 7, 4 => 0x3ab607a757829de8592c964583d3a9651ef21196586753a9647aa12c88d1e3d11cd046f0
  | 7, 5 => 0x11965863d7d88e063d4e0f51ea13023cea045e1d4ea044788d4ec33a980463d1ebc0b28f
  | 7, 6 => 0x1e9d4ea3d1e964ea231188c46f41e981c23d3a8707a23300b07a3d11b60583d1e88cea23
  | 7, 7 => 0x7a0107a2311bc8ea23768f54e3d5e0f4ea7538a9ceaa7858f47a3d790f4ea0453bec463d
  | 7, 8 => 0x21d458757a2f0ad00819d4463d70a9c38043a88ceb003aa9cea3d539d47a757d9d5e4a7
  | 7, 9 => 0x1e88cea5980165787538964b2592c9d47a753abb47aed1eaf0ea233a8f5c62c769d43804
  | 7, 10 => 0x7d958c20402270b2fa163b47abc3abb47a231eaf1783d1e870ea60709d446237c1d4c059
  | 7, 11 => 0x80164b23d30810463d2c9d4b2231188c46bc3abb47a3d459d4ea591ec2c7b00768f45859
  | 7, 12 => 0x2cb8d16233a8f47a8f118f47a7511bc0090b118b0387511be9e3032caf046ed1e9d57859
  | 7, 13 => 0x858f446231e9d5f0e31e8f4e2fa021d4463d1e8f6163d708f4463d70bb4b23d478f4ea59
  | 7, 14 => 0x3a9d4b25630c0c469c1e88c7a757d07200751e8f47a231e8f4c25911c2c7a7511a2ceaf1
  | 7, 15 => 0x7a3d81b61f0f23a9851e751e8f606e378bc87a1c0e22cea3d1e88c4735619d60134
  | 8, 0 => 0x3d3a8f4ea3d1e9d4ea3d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 3 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 5 => checkCutEntry dom_19 roots_19 5 s ws hint
  | 6 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 313 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 304 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 313 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144)))) (range_split (range_split (range_split z4_160 z4_176) (range_split z4_192 (range_split z4_208 z4_224))) (range_split (range_split z4_240 z4_256) (range_split z4_272 (range_split z4_288 z4_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 1408 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1416 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 z5_192) (range_split z5_208 (range_split z5_224 z5_240))) (range_split (range_split z5_256 (range_split z5_272 z5_288)) (range_split z5_304 (range_split z5_320 z5_336))))) (range_split (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416))) (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512)))) (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 (range_split z5_576 z5_592))) (range_split (range_split z5_608 (range_split z5_624 z5_640)) (range_split z5_656 (range_split z5_672 z5_688)))))) (range_split (range_split (range_split (range_split (range_split z5_704 z5_720) (range_split z5_736 (range_split z5_752 z5_768))) (range_split (range_split z5_784 (range_split z5_800 z5_816)) (range_split z5_832 (range_split z5_848 z5_864)))) (range_split (range_split (range_split z5_880 z5_896) (range_split z5_912 (range_split z5_928 z5_944))) (range_split (range_split z5_960 (range_split z5_976 z5_992)) (range_split z5_1008 (range_split z5_1024 z5_1040))))) (range_split (range_split (range_split (range_split z5_1056 z5_1072) (range_split z5_1088 (range_split z5_1104 z5_1120))) (range_split (range_split z5_1136 (range_split z5_1152 z5_1168)) (range_split z5_1184 (range_split z5_1200 z5_1216)))) (range_split (range_split (range_split z5_1232 (range_split z5_1248 z5_1264)) (range_split z5_1280 (range_split z5_1296 z5_1312))) (range_split (range_split z5_1328 (range_split z5_1344 z5_1360)) (range_split z5_1376 (range_split z5_1392 z5_1408)))))))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1609 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1600 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1609 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)))))) (range_split (range_split (range_split (range_split (range_split z6_800 (range_split z6_816 z6_832)) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976)))) (range_split (range_split (range_split z6_992 (range_split z6_1008 z6_1024)) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))))) (range_split (range_split (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split (range_split z6_1344 z6_1360) (range_split z6_1376 z6_1392)))) (range_split (range_split (range_split z6_1408 (range_split z6_1424 z6_1440)) (range_split z6_1456 (range_split z6_1472 z6_1488))) (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)))))))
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
private theorem z7_368 : ∀ i, 368 ≤ i → i < 370 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 368 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 370 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 10 := S_59.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0, 2, 6)] (by decide +kernel) (by decide +kernel) low_59

def target (x : Fin 6 → Bool) : Bool := (18157383380990751219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [12, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_128780__k11_aux

theorem PEqualNP.Outside.V_meta_128780__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157383380990751219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157383380990751219 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128780__k11_aux.upper, PEqualNP.Outside.V_meta_128780__k11_aux.lower⟩

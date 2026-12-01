import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109892__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xf0a0f000f0a0f000a0000000a0000000f0a0f000f0a0f000a0000000a0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a00000a0a0000000000000ffffffffa0a00000a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfca0f000fca0f000ec000000ec000000fca0f000fca0f000ec000000ec000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffa0a00000ecec000000000000ffffffffa0a00000ecec000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a0f000a0a00000a0000000fffffffff0a0f000a0a00000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffca0f000ecec0000ec000000fffffffffca0f000ecec0000ec000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(12, 76), (13, 29), (13, 77), (21, 29), (21, 85), (25, 29), (28, 29), (28, 92), (68, 76), (69, 77), (69, 85), (72, 76), (73, 77), (81, 85), (84, 85), (84, 92), (88, 92), (89, 93)]
def r1sG : List Nat := [12, 13, 13, 21, 21, 25, 28, 28, 68, 69, 69, 72, 73, 81, 84, 84, 88, 89]
def r2sG : List Nat := [76, 29, 77, 29, 85, 29, 29, 92, 76, 77, 85, 76, 77, 85, 85, 92, 92, 93]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [75922494790988]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8ec11b1a
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc000222222220000000022222222cc00cc0000000000cc00cc030303030000000003030303088880000000000008888000333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83e2363ec639cc7df880e3ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93ea767ee6fbfffff991ebff95
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(21, 53), (21, 85), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116)]
def r1sG : List Nat := [21, 21, 32, 33, 36, 37, 37, 48, 49, 49, 52, 52, 64, 65, 68, 69, 69, 80, 81, 81, 84, 84]
def r2sG : List Nat := [53, 85, 96, 97, 100, 53, 101, 112, 53, 113, 53, 116, 96, 97, 100, 85, 101, 112, 85, 113, 85, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [76025574012256]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x51ded0a4
  | 4, 0 => 0x5cff578e
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33000000330000003300000033000088008800880088008800880088008b000300030003000300030003000308800000088000000880000008800033003300000000003300330000000080000000800000008000000080000330033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d285
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83368daf1cc73300c0c00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3769daf5cd73721c8eb7ffd52148fffade
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (19, 27), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30), (28, 92), (68, 76), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (72, 76), (73, 77), (74, 78), (74, 90), (75, 79), (75, 91), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (84, 92), (86, 87), (86, 94), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [10, 11, 12, 13, 13, 14, 14, 15, 15, 18, 19, 21, 21, 22, 23, 23, 24, 25, 25, 28, 28, 28, 68, 69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 81, 82, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89]
def r2sG : List Nat := [26, 27, 76, 29, 77, 30, 78, 31, 79, 26, 27, 29, 85, 30, 31, 87, 26, 27, 29, 29, 30, 92, 76, 77, 85, 78, 79, 87, 76, 77, 78, 90, 79, 91, 85, 90, 87, 91, 85, 92, 87, 94, 90, 92, 91, 93]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [78130141535564, 94657255918677, 94623621270554, 30886558243357, 97922222660125, 82769712847436, 78164366465621, 75922528475724, 25354388720669, 97956717206045]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 39
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb1be399f717ee8eb
  | 4, 0 => 0xc5863667a03bd0885ffc7fd452f1576739aa3b791bde4cb9
  | 5, 0 => 0xf6b10093f38615f5f1f6a868dadd5941d85482c7d76cb2b6ce607f1bc5b5676abd116a81b12ccd0baaf3091a892fed467bbed76e7b29965c7ac1abfa709c261e703d34277025440366b9542f639856f05cbc3598589a54a2548fa91c4ea6701f4cfd3f1f48f09c9244fea7de41f5707b416eee503ef046d836b51eee36503a4433700c28294493801acd40240a917ce108741715078fa1b2021b4f11
  | 6, 0 => 0x848c29c183d52acc83ab731982638df18170ec5e7bee08717b23253e755dd77073da725172f21ec0729eb32e6f939ce36db588ec68b3f3bd683f260968086ff963a8b9fb5fd5ebf55eaae2525dc85cc05da51c825bbbb1cf5a855e085a38cf1f58f4d303589a54a257c1dafd577a95a05683237b525fead3524c8d8251b368b950db975a50338ef64e5a15a94c2626e2482f42f844274e6f42d54070427997be41e9521b40ea2a313ff00e5c3f0952ed3e11ed763d43f7053c52cfe237a98d653178bb003113e9d42e6b3fd02a630b0e274804902045feb61dd6fe441d317e921cf1f5361c5cb424127f44eb11cf43e60974d91a092fefa80335e0260007b398
  | 6, 1 => 0xfb1bb63cfa348c1cf9e68ae3f9cd726af5c2c6e4ec03eb5debd25177ea751bb2e76cd3d4e6298117e49714f9e02364a0e022180adfe749d9dfa85286df7d3487dc60e246d9667cead8236f0fd62ddf44d4d159abd4a329f0d105e12bd0550bdaca612a65ca1d1825c8b1ffdec819a5d8c7b68be8c559c52bc4d7f435c3a46f97bb610bd8baf7cf90baaba8f4b9a2527cb853f018b6d73b30b46ac370acf86ec9abe5e80eab346f02ab2ac360a9a734dda8bf9914a8beb3d0a78dd66ba6646c86a5f37014a34e6cd9a33ccbc8a2f67c1ca1a1198c9c065609981c673a97ed192a97e41e5b9329c63092613ec4901bf6448f0f263d8e6a34898e0fb6288a0241dd
  | 6, 2 => 0xfdef5360fde3a773fb3748e5
  | 7, 0 => 0xfe90c564fa27f0cbf9cd726af37fab4af0660ed2efc707c4ec0b32d9e63e0d27de7714cdde02a806dd0337f1dc0183aadbe94161d89c0bcfbf6890afb94a8c52b6d73b30abd398e1a78dd66b98d50eed981c673a937eb99491cea01a8d056f3f83d52acc7fb0708f755dd77064d78d5f635a9ce359870de04bba737539b48ded37a98d65315bc6452e5a3822263adc022045feb61a9ed4b00c971c4e0ab1a8840837428402700567
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a0ecec000000000000ecec0000aaaaaaaa00000000aaaaaaaaff00ff0000000000ff00ff00f0f0f0f00000000000000000f000f00000000000f000f000eca0000000000000eca00000ffffffff0000000000000000
  | 0, 1 => 0xcccccccc00000000ccccccccfafafafa0000000000000000f0f0000000000000f0f00000cccc000000000000cccc0000a0a0000000000000a0a00000ffff000000000000ffff0000eca0eca000000000eca0eca0f0f0f0f000000000f0f0f0f0
  | 0, 2 => 0xf0f0f0f000000000a0a0a0a0aaaaaaaa00000000000000000000ffff000000000000ffff0000000000000000ffffffffaaaa000000000000aaaa000000ff00ff0000000000ff00fffff0000000000000fff00000fc00fc0000000000fc00fc00
  | 0, 3 => 0xff00000000000000ff000000f0f0f00000000000f0f0f000cc00cc0000000000cc00cc005555ffff000000005555ffffffff000000000000ff000000ff00ff000000000000000000ecececec00000000ececececcc00000000000000cc000000
  | 0, 4 => 0x333333330000000033333333ff00ff0000000000ff000000ffff00000000000000000000a8a8a8a800000000a8a8a8a8ff00f00000000000ff00f000f0a0f0a000000000a0a0a0a0cccc888800000000cccc8888fcfc000000000000fcfc0000
  | 0, 5 => 0xffffffff00000000ff00ff00aaa0aaa000000000aaa0aaa00f0f0f0f00000000fffffffffcfcfcfc00000000ccccccccffffff0000000000000000005f5f5f5f000000005f5f5f5f0f0f0f0f000000000f0f0f0faaaaaaaa00000000a0a0a0a0
  | 0, 6 => 0xf0f0f0f000000000f000f000aaaaaa0000000000aaaaaa00fffff0f000000000fffff0f0ffffffff00000000f0f0f0f0ccffccff00000000ccffccff555555550000000055555555333300000000000033330000aaaa888800000000aaaa8888
  | 0, 7 => 0xffffaaaa00000000ffffaaaaafafafaf00000000afafafafffaaffaa00000000ffaaffaaaa00aa0000000000aa00aa00fff0fff00000000000000000aaaaa0a000000000aaaaa0a0ffffffff000000000f0f0f0fffffffff00000000ffff0000
  | 0, 8 => 0xf0a0f0a000000000f0a0f0a00000000000000000f0f0f0f0ffaa000000000000ffaa0000ffffffff00000000aaaaaaaafafafafa00000000fafafafafcfcfcfc0000000000000000ffffff0000000000ffffff00aaaaaaaa00000000aaaa0000
  | 0, 9 => 0x505050500000000050505050f0f0f0f000000000f0f00000fff0fff000000000fff0fff0eeee000000000000eeee0000fcfcfcfc00000000fcfcfcfcaaaaffff00000000aaaafffffffff0f00000000000000000ccccffff00000000ccccffff
  | 0, 10 => 0xffffffff00000000ccccccccffccffcc00000000ffccffcceeeeeeee00000000eeeeeeeeffaaffaa00000000aaaaaaaaffaaffaa0000000000000000aaaaaaaa00000000aa00aa00555500000000000055550000330033000000000033003300
  | 0, 11 => 0xffffcccc00000000ffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x83058341410483414084804082008040818383408182834
  | 5, 0, 0 => 0x3e7878500a1040c260d45023a1c02841030e005362078534a282081201450432141a841060980514107972ca107872a0d4a0410309a88184c9005220878500a2880f0a0d45041e1c72841a302835
  | 5, 0, 1 => 0x8309a900a104060a0145041ea01a8a083038351410e8706a2820f160d45040e9c1aa6103c2a5514107a406a8c68f0a0145041e88028410305805082109300a282190e0d45041e1c1a84403c2835
  | 5, 0, 2 => 0x2811d0a0d568a083c3a8a1e1c9035082030700a2822c0e0d4f881e155a8a083d5035
  | 6, 0, 0 => 0x2840f6448030014104056201800a08207b000c0050410743806002820858141b0014107855201800a5e2078534c00a0a103c292600282081e2c030014104074e018004103c99500c00504103d200600282081eb8030008206052a01800a082079306c0021b103c2806
  | 6, 0, 1 => 0x2821d0aa40300103c2922a01800a08dc78500c005041030380600282081ed80300141040f0aad800a08153a900c0168a0820785600d420d1e1403001420785240d8014141040f64c005041e14b806002820f0ea403001411a0f0a0d800a10cc29200c00504103c9806
  | 6, 0, 2 => 0x282081ec81b0014f440f7801801408207852ac0021f103c980600282081e15db00141042c0a01800a08207ba00c00504104d380600282021e141b00002820f0e0d400a082078572c10f881e14980700282081e147300141040f5001800a083c28706c01c04103c2a56
  | 6, 0, 3 => 0x282081e16130028282081e1580413e2078500c002081e14a8360000208184c0280141079352018004103029300c005081e14900600282081f00030008207b22a01800a08302a900c00504103d500600fc2081e4c0300141040f7c01800a0820e9300c00523103c2806
  | 6, 0, 4 => 0x2841d0a480300082068c0a01800a082230f0ac0050410cc28060050504103c3b00141078572a5800a08207b200c005080a9c900600284023a140300142078724018045082078500c00504103e216600282431e1c030a0808785000dc00a083c38006c0050410309806
  | 6, 0, 5 => 0x2821e1e14030008207ca2a01800a082192700c0050f0aa49006002820d1e141b0008207852a018014141041d0ac005041ef9480600282081e164b00141010f0e018004112029500c00510103c280600282471e140300149840f0a01800a082078506c00a0a08202a76
  | 6, 0, 6 => 0x2820f64a4030008202a72a01800a0820e8506c00a0a08206056002824e1e14030008207872a01800a103c99200c0050411202806002a6821e14030014104054e0d800a0820eb200c00a0a083c2a96002840c0a480300141040f0e0d8004113078500c00504963c2836
  | 6, 0, 7 => 0x1078552540300141040f0b4d800a082060506c00504103c380600110081e140300221040f0a01800a083c2a906c0050410319006001041d0a540300141040fa401800a08207d100c005041064280600282081f2803001410405a001800a08207cf00c00a0a08207936
  | 6, 0, 8 => 0x14104190e01800a08207d400c00504103ce006
  | 7, 0, 0 => 0x2840f0a48030a092c40f0a01c504115c78500e282081a3c280715582081e1403b5141040f0a01c00a082079300c282081e14980700282081814030a0822a8f0a01c00a083c2a900cfc504103c280700282083a14030a087c40f0a01c504103c29200e282081e140167
  | 7, 0, 1 => 0x141040f0a001b80141040f0a01852f082078500e282081e15e007141040f0a540394141040f0a01c004103c29500c2a684103c280700282081e141b0a08207c40a01c00a08207b200d60504103c2807141040f0ac8038a08207855201c014141040f0ace0504103c2807
  | 7, 0, 2 => 0xa08202a700c28208043c280700282081e1c030a08207850e01e08a082078500e29e84103c2807141040f0a012b8a08207850069c504682078500e28243103c2807
  | 8, 0, 0 => 0x504103c2806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x360366603380000fe00c0dcb61b766bc03f03f01ff0f003f000000000003801fc000000036003fffffc00000
  | 0, 1 => 0xcef38039f8f3f72fc000000f0000e3e0003380000e600000000036003ffc003ffe00000f360367ec3c00ff8f9fc
  | 0, 2 => 0xf003f0366630372d800000000fff0007fc000003fffffc0d0001b70003fc0fc0fe00ff0000ffe000003c03801ff
  | 0, 3 => 0xf00000fc00003c00038f9fc000f0000078cfcbfff923fffff000fc0003c03f00000000cef3e03ffec00000000000
  | 0, 4 => 0xf310c7fc6073c03f03f0000fff0000000000330d80dd9af00000fc07f00000d80d9980cec30039e083f80038fe00
  | 0, 5 => 0xfffffffc07ff0032d86d99af0ffc0fffffc3fbcfc0e7e3ffffc0000003ffff27f2667f0ffc01c180f0372d80d998
  | 0, 6 => 0xf003fe007f30372006dd9afff03ffffff3ffffff8f9fc0fff3f03ff8cfc8d2792265f31000fc60030370c06dd82
  | 0, 7 => 0xfffcb6fffe6bc3ffd87df9bf0dff6ff77ff0032006019aff0fff0000030340d86dd98ffffff1c180fffffffffe00
  | 0, 8 => 0x36e367f00000038f9fcf0d000ff7003fffffc6dd9acfdcbffbf7f83fbcfc00000ffffc0ffffff0372d86dc00
  | 0, 9 => 0xf0009e081903c00ff8f800ff0fffffe7ff33c0006fe000fef3fe3ffff037ffc6ddfffff03f00000033bffc0e7ff
  | 0, 10 => 0xffffff039f8ff3bfe3fe7ffccffbe1bffefc37fd86dd9af0dff60000030372d86019a3f2000e48803c00303f001c
  | 0, 11 => 0x3fffce3fffe3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8554b633666377e891ffeabc5dcb63b766beabf6ff6fffaf55ff824552a8176fc69fcddfa247ffaaffffffe09154
  | 0, 1 => 0x5cef384f9f8fbf77fe09154af5024f3e2a173a8813e6a3855024336223ffe893ffeabddffbe7fffeebd57ffcf9fc
  | 0, 2 => 0xaf55ffb367731772d8091100005db000550000001f6eabc5d8243b722815409009000fffa24fffaafeabf6ff6fff
  | 0, 3 => 0xfaaa00fdbaaebd57ffcf9fc58af184d9f8ce89f6f12375fffa24fffaafeabf6e00154ddffbe7fffed62a801366a3
  | 0, 4 => 0xa310c7b06073eabf6ff6ffffffa248240031772d8edd9afaafdbfdbffebd57fecd9dc5cee304f9e8fffe893ffeab
  | 0, 5 => 0xffffffffffff1772d8edd9a50aa007dbaafffffff3f7f7ffffff824551eaad273266750aa000c180f1772d8cd998
  | 0, 6 => 0xaf55fff3e7f31772d8edd9affffffffffffffffffcf9fc5dff3c4fdf8ce88d2712265a31004b060231770d0edd8a
  | 0, 7 => 0xfffeb6fffeef57fad8fdf9bffffffffffff023248e4d9affffff8245531772d8edd9affffff8e5d5ffffffffffff
  | 0, 8 => 0xaf55fff3e7f0000001c68a8fffa24fffaaffffffeedddeefddfffbf7fbfffffe09154ffffffffffff1772d8edd9a
  | 0, 9 => 0x2a0149c08192bd57ffcf9fcffffffffffff77e891ffeabffffffffffff1777fcedddeffffff82455173bfed3e7f7
  | 0, 10 => 0xffffffcfdfdffbbfeffefffddffbe7fffeffffffeedddeffffff8245531772d8edd9a3a2200c4888688030ec081c
  | 0, 11 => 0x3fffcf3fffeb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb28f96f58170ec5e78329ec908d46a43
  | 6, 0 => 0xfe90c564e976a105e5580a5de39e6ab2dd46188ddc0183aac884586cb5bdb607a7c2754f98a705a396cc6d9188a9509083ffe23780d06db92e5a38222620a48613f27ec21081a2b40c971c4e0b902f880285775d
  | 7, 0 => 0xd6cbe2acd309f04ab146d476a3407d8c681b1772305b944b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0100c0100c0100c0100
  | 6, 0 => 0xc01000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 50), (19, 51), (21, 53), (21, 85), (22, 54), (23, 55), (23, 87), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 50), (48, 112), (49, 51), (49, 53), (49, 113), (52, 53), (52, 54), (52, 116), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 85), (69, 101), (70, 102), (71, 87), (71, 103), (80, 112), (81, 85), (81, 113), (82, 114), (83, 87), (83, 115), (84, 85), (84, 116), (86, 87), (86, 118)]
def r1sG : List Nat := [18, 19, 21, 21, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 66, 67, 68, 69, 69, 70, 71, 71, 80, 81, 81, 82, 83, 83, 84, 84, 86, 86]
def r2sG : List Nat := [50, 51, 53, 85, 54, 55, 87, 96, 97, 50, 98, 51, 99, 100, 53, 101, 54, 102, 55, 103, 50, 112, 51, 53, 113, 53, 54, 116, 96, 97, 98, 99, 100, 85, 101, 102, 87, 103, 112, 85, 113, 114, 87, 115, 85, 116, 87, 118]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [78233220756064, 91359074934869, 91428165607474, 53976252101173, 78164767432789, 76025607696992, 42151200502624]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbbfbaf28
  | 5, 0 => 0xfa9df948edf52348cb3df28fac2ffefb926a9942685111c62324dafb
  | 6, 0 => 0xeda32f29e1bfe3c0d3ddc97064980b294678287543da4d093c112976254f94a3
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0000ec00ec00ec00ec00ec00ec00ec00eccc00cc00cc00cc00cc00cc00cc00cc0000ff000000ff000000ff000000ffff00ff0000000000ff00ff00000000ec000000ec000000ec000000ec0000a000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf0000000f0000000f0000000f00000f000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff00cc00cc00cc00cc5f005f005f005f005f005f005f005fa0000000a0000000a0000000a0000000000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ff
  | 0, 2 => 0x550055005500550055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xcec0814672ac0a33954053942902a0672854673040a3284805
  | 6, 0, 0 => 0x3b8ad48186771600640cee2b586e2b480619dc5081867795a0619dcc681803394205
  | 7, 0, 0 => 0x67715a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ff0007fce3ec00fde7fce38c00f1e73003ff00fff8000000fffff80ce000000007f0036000cc06cfffff0000000
  | 0, 1 => 0xf0000e00007cf03f0e0fe07c0db6a1ccd96efffff00f1e73ffc9fff33f9300000000006cfffff000007f00000fffffff
  | 0, 2 => 0xf2495e332691
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd20ff54a7fdebec6dfde7fce38c45f1e73002df00ab580ab6dffffffb7de9206d54a7f54b6028cc06cfffff92ab5c8
  | 0, 1 => 0xf4920e85407cf4bf0e8fe07c5db6a3ccd96efffffd7fbffbab49fd733f9354920284406c549200000048000006d54a37
  | 0, 2 => 0xa2495c332691
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb54d7cec
  | 5, 0 => 0x2de9d7661e63947514490db40a8f3c04
  | 6, 0 => 0x66c2c4d15fd6c4a355bc3de24c026c32
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x25040200
  | 5, 0 => 0x2104000040100001004000040100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 29), (13, 77), (21, 29), (21, 53), (21, 85), (25, 29), (28, 29), (28, 92), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (40, 104), (41, 105), (44, 108), (45, 61), (45, 109), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 13, 21, 21, 21, 25, 28, 28, 32, 33, 36, 37, 37, 40, 41, 44, 45, 45, 48, 49, 49, 52, 52, 56, 57, 57, 60, 60, 64, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [76, 29, 77, 29, 53, 85, 29, 29, 92, 96, 97, 100, 53, 101, 104, 105, 108, 61, 109, 112, 53, 113, 53, 116, 120, 61, 121, 61, 124, 96, 97, 76, 100, 77, 85, 101, 76, 104, 77, 105, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [23284180929565, 92617032676704, 98050766626892, 98101705913696]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeb7e5fe2d9902cf84f75ac0117a287a8
  | 6, 0 => 0xab927ca79edf3e5673bf584e67c369aa44e8cb8e328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808000008080000080800000808000000000000000000003333333333333333c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000cc00cc00cc00cc00cc00cc00cc00cc0222200002222000022220000222200000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333333333330000000000000000
  | 0, 1 => 0x303000003030000030300000303000008888888888888888888888888888888b3330000333300003333000033330000444444444444444444444444444444451113333111133331111333311113333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x435805435705643525432105
  | 6, 0, 0 => 0x64a35b6435cb064a3b1060435205435b2064a35906
  | 7, 0, 0 => 0x4a35b06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000001fffffff0e03e631ce6fc00001ffffe00f03c07c1f071f060006300078f1fc19ce31903ffffe0000000
  | 0, 1 => 0x380018c001b8c1b3918dad1fbff001ff801f83e4c6e7252e04f9fff9cfff87
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x42810294843e800000a5210da5e97e6b5ce7fea5a97ffffe10f43ca7c1f073f0e040e7210faa168194a31803fffff5adef25
  | 0, 1 => 0x17a041ad211fac3b3939dad3fbff041ffa11fa3c4c6c6252c04f1fbf18def05
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 4 => 1
  | 5 => 5
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa4114a99
  | 5, 0 => 0x7c77a30e76786a5d71fbcf1a69605bf72f4674aa
  | 6, 0 => 0xd89473b4d2953b03ce189fc0c3e03a508b634550
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x50048200
  | 5, 0 => 0x801000018020200300404002408000080100
  | 6, 0 => 0x200000004000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 26), (11, 27), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (18, 50), (19, 27), (19, 51), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30), (28, 92), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 50), (48, 112), (49, 51), (49, 53), (49, 113), (52, 53), (52, 54), (52, 116), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 98), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [10, 11, 12, 13, 13, 14, 14, 15, 15, 18, 18, 19, 19, 21, 21, 21, 22, 22, 23, 23, 23, 24, 25, 25, 28, 28, 28, 32, 33, 34, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 52, 52, 52, 56, 56, 57, 57, 57, 60, 60, 60, 64, 65, 66, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [26, 27, 76, 29, 77, 30, 78, 31, 79, 26, 50, 27, 51, 29, 53, 85, 30, 54, 31, 55, 87, 26, 27, 29, 29, 30, 92, 96, 97, 50, 98, 51, 99, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 50, 112, 51, 53, 113, 53, 54, 116, 58, 120, 59, 61, 121, 61, 62, 124, 96, 97, 98, 99, 76, 100, 77, 85, 101, 78, 102, 79, 87, 103, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 112, 85, 113, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [62772441931826, 78267580488268, 66070930332189, 81544640542048, 82666193772620, 94756765256986, 94657792794709, 82769712847436, 25491827805722, 78164900077653, 91445345471514, 82563353103386, 42981002844722, 92617066361696, 81562387177804, 98101739599456]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 90
  | 7 => 653
  | 8 => 497
  | 9 => 34
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf208b289
  | 5, 0 => 0xe25dad536d0288cc
  | 6, 0 => 0xc2cc1627c15b4dd1c0b8c3f2bd723b93b36cc8c7b2b15729b25b4aecb1c8ce8db02ed1aaaf60fb0eacf44a32ab95b2b7a7f8547ea6af55eba4ed0a069ffd7eba9aa0f1cd97ec637e90ee38c190739c8e8fc1a8108cf978fa8b72df238a41d6d389b6074e89891c6d82f3c59a77f062b376db58937684993c68f69b5b68e3c37e63195c0262ba4e0260e8edba601e7f3b5cffdb7c57fec88b573442c6532e0916531e286451d9a7c14d5e204c4b2352a04a748b6d4776b153468b792f451fede03dfb43f23d2ad4bf3c140ca73768ac973701c37134aef05334666d6a321f646431b116393081f67c2c0753bf2ad9ee08298ffe9a1e48bd78080017c8006fded1
  | 6, 1 => 0xff57df3bfed3f6a6fc50718efb16ba06f78c6874f5d78a13f38ae9f5f3551c7bf29c8539f25fb6dff08e08f9efe57be0eb735147e87d227be75091cae6c9c847e508611de1d0c08de1180627e044c219dc4218d6d9511ee8d12d4ba0ceda1efcca14cb7ac4500553
  | 7, 0 => 0x1ba3207c1aa030a61935201217f3691516ff47ca1677a17614d4142d1455064213cca60e1316358c122b4304122445001217d2181105c6a510e7060f1090d4930f7b6c2c0f5a12f40f3ad1d20f352e630f14147b0eda3acc0e6fa2b50e204cb00e18e35e0e150fb00d9ee53c0d69f8b30d4d708e0d3721ed0d16d6460c4aed7e0c451f2e0bfe21200bda75390b4e86960a373a720a35e04f09e4096708ff05a508b8619108b20ca8080d9ecc0800c97f07f001d1077c0398074f5184072b8fbc06e6a5af064302cb05b0d54a0593684104c274a204bc783904597f0c0453a71604359a7403747a5c03652a72034829b802f6ee530139acb00133703400e34541
  | 7, 1 => 0x3734ec3337235dc336e9b4de36c6481135e429ae35d2ac593547af68348bc674347febe23416267d335a973e3315346132bdc41632988ce53204fa4d3164e7e82f4f3ae72f3605002e1788322e06bcc32dc2b55f2db8c1c32cf1b2a32cdd6e902ca25c9e2c9af34c2c76e7bc2c46766c2c0bc31d2bb7946e2b895bc02b6264c42b5f5dba2b072acb2abb391d2aacedf72a3517812a23f4e028ab0abf2899f5ac2891e9e228124cda27b7021827658a05268b5817267a268c265d76572650a4c825ce7541259602d1254d36b02457c973244f18fe23daaaca23981680231151c2221de1df216f51192095c482205b4efb1f53c7001caf01861bf9dfd31bb75dc7
  | 7, 2 => 0x5428944e533f520a52effc0552e892b352a5646c522f72ed52052695517d032a4e53b6504e50438c4e28f4034e0b11554d9dd3c94d9b1f0e4d5727714d51dbb64d34ddb04cbfb1264c37c6724bd606374bcddd2b4bbb928f4ba9c4c84ba1a81c4b8ca2ce4ae415b54a80849f493fe19848eba98648a074f047c397f2472c79c2470492d14689f69e45d802204537fad14518c83344c5664a449cab7f446036eb425cbab8421dfd1941c9edef40f0e39e409b4a5c4080d437405830e33fdd1e233e5784fc3e43a00d3cabcc2d3c6e50853c01a6cb3b8dcaae3b6adacb3b5af21b3af7f12a3adbf7943ac3bfbf3976f41c3926d0fb39170b0e390a1faa3757743e
  | 7, 3 => 0x6d01e5086cd6c8606c1d2efc6ac05b6868cf74db68afb5526828ab6767f50e07679e922067690736675cdf6967429e446608295f65a07173647e4f7463eb2294630d9695630aa44262d1bbfe62ccf2c4625000bf620cbce16107235260fd27c860da198d60c68db65feac0205fbe7b1f5f57bf115f0aed525f02e4255ef28c9d5e0501665cc5affb5c8581a55bf685265bcfa0de5bcef71f5b5bdba75b2b97465b255c2c5b0364165ae63bb05a42c9925a25d20558ff5b2157fec88b57c8cbfa577cac4657105f8757070c4f56d2ddef56650c995660e57656522feb564b7952563011c75627727b5613d8ca556ef3b354c5c3a154907275548979ee5462dc16
  | 7, 4 => 0x884a06e78822531b87ef607b875cc5a786aec5f2868e90528563dec38550838c85070f14846c584a846045eb83d55b4e83b1fbbd8338b34d83273451831cc39283134f6282ee477482af60f182649a2081e2ca16811dfcd67f9565377e5895597e1641fe7d6c15fc7d65569f7d58310d7cea26557c049b887be6b32d7bce67de7b57b2a27b1c5cd87a665f63795538f878e2703778975718785591a877d0a064775bb9297747599876f2570576497d3375a999bc74ae44da73fad5ba73da92ed7347d38f7318b350730cbc5172311bb1716eb068713c407e70ec57cc70eaf74670abd6ca708c04e0705a60a27050e3036f4173fa6e93a4626e7d88a06e6c0d69
  | 7, 5 => 0x9ef5ef599ef5815a9ec525f09e937c8b9e5494c79e2165459e176ecb9e0b91d79d8adec59d693aad9d66ebda9d1992669cfce02b9cf576d99cc06a8a9c797e4c9c5450049c542b6c9b7673659b69b2ca9b02a3d69abd2e659a53094c9a383f6a99eba47299e8769b999572f69982f66d993a630597e71a9d97be88cd97bb0c7997b68f5e97acbdb197033c9d96ec295d9575767694b35c5a93dbdd1893da54a193d1fa3b9334d6a192c4af03926ace639267466c90c20f4b9079741d8ff2cada8f212ce38f0e14ce8eec82708ed7b53c8eac1c1c8deb1aab8d6196138d32f1478cafb00e8c0fcc978bd1c24b8ba885288abe55c88a4cadd089a81592893ffff3
  | 7, 6 => 0xb56e394bb55bb435b5582c3eb3dd09e5b3269d65b2df2d80b2a1d77eb2551fadb2519d2fb091e1dab03607c1afff8846afc067caafa095e0af7d8e39af7c2f46af5fa4cfaf5c0aa0af489187aef9a38eaee7b2ddaec2a81dadbefb81ada2c284ace75973acc4bd5cac124d99abb50135ab965530ab5f7f49aae116caaacc2962a9be5ca7a9979555a993b538a92d13a9a8b2df49a830697da825fb50a7158c16a6c3da80a6a46309a6572f44a5df2d46a4e76e44a4d3afe8a4c3c76aa4bc5e18a476667ba45b35b2a454e127a3f43a8ba2d4b0bba2d128c4a2b7fc6fa2754b28a20951b7a1d567b1a0a7deefa010f3e09fedda199fd86ce49f73db939f059b0d
  | 7, 7 => 0xcf007eb0cefcf6b9ceb9b6ddcdd1fc9ccdcaa175cd2b7e07ccf20270cc478247cb5a5184cb214f4fca4f05fac9d6be69c945605bc91b24fdc8ec387fc8677298c77d6521c72e71cbc7248ca6c6b2796bc67ed741c639282cc58af705c56630fac47e605ac45af3f8c41ba014c3f53530c3e25d53c3dcfd5bc3376a2fc2c02331c1e6d52bc1cad819c19d24fac19d0f9bc16ce0f6c0f75b16c0b3447cc07bc497c057779fbffc32d1bff9e813bf83f7c1bf4c849dbf2e94b3bec27b49bea24833be792b0cbd67066dbcd2cea5ba286b0cb94cd0e8b9375b9fb89a4bd5b7abe818b73af671b6e288a1b678c9cab624e5c8b5f12616b5cf45d4b5baa69bb57b861f
  | 7, 8 => 0xe3fe676ce3e840e8e3bb37c8e353018ae349c04be2989782e2646d41e24d3f82e243d4c0e1f47ebbe1ed1569e13de105e123dac1e1180627e0f8803fe0e9f8b1e0877466debad3e1de83f0e0de1a2c0dddf25f6fdde397fcdd749ccbdd455094dd1950dedc9f5b07dc8abbcedc8733d7dc420a23dc3e8f5edbbbd8b2db8b9fa6db2c0f0edac79d07da69977dda208f12d9c529f5d8c02ba6d8ab8c6dd866ca3bd8034276d6cf9d79d682427ad676759dd61ca357d600ba5dd5bf832dd544694ed4b8aee9d46a1c4fd409145fd39c51fed2f06e18d2ca58bcd275bea4d202a09cd1d9f268d1d670efd1b7081dd1833311d17678aed16c9a71d0dcd58ecf1008b0
  | 7, 9 => 0xfba9e25dfb9fd784fb763187fb755ad3fb531aaefb3647f0fb0291e7fa98be21fa87ee04fa0eb0fff905cab7f8b10098f85ab196f8534844f84907b6f7aedcd5f7958be8f78c6874f77d9447f6be1b59f5c805f0f4cad83af494334ef477ebd1f47418e3f441931bf42db7bff4264e6df417d57ff4119e02f3a93316f3412ecff2f19ae5f287ca2ff264f621f25056e8f22a66b7f1e4bf45efeb3a30ee85af4bee6744aaee5d2287ee5c41c7ee4b3756edc8dd90ed828e9eed7f06a7ed4a3ecaec953893ec0c0acfe9a35f3de87d227be854dd24e835be74e7c77049e776c717e744fa7de73c13c8e5d3c32de5b081b9e5abbc3ae53d78f1e500e72fe42b15fc
  | 7, 10 => 0xffef333fffa51c9eff873e38ff3887e2fe9888c1fde618fefd9c6aa0fd8d0b63fd5a7d4ffcef2995fc6db308fc5b0708fbb3eaef
  | 8, 0 => 0x20413c611f598dcd1f3737ef1ec5cdd51d29cf891cf51ab41cca14431bfa5e071baa89ce1b7a5e6c1b5837d81b5611741afe2ed51a8a871e1a017ca419cec221191da05118d249fc188644d0182316f117beeb92166637bb15ecdf7b13b9b299136e7e0313172ba7127e08431203cd3d12034bf411aa665d1134d98b10cf47f70fc3b1df0f3ad1d20f0eb80d0dc84fe20d82bce40d7d6c860d3268a60c773f860c61d3620c5d09e50c3965cf0b907baf0a7c280e0a7b81a90a6e173a09d68ccf08f35af207db97c807c4f17b078e7200074f5184072f7f9a072b4421069910f805dedabf053879fc04c0635402c61e3b021425eb01dbcf0800ddf2a300274461
  | 8, 1 => 0x3e70b6583bef7fd43b860e3b3b7a38d33b772aa23ac240543ab903833a93fdb63a5d6d8d3918c5e238b598033878e26b379bce5137933a55375cae673758d8c13740a3f836749073360b263135a915c735758c3a353ad8eb351f28e7351a71ab34fa3e95346eef693415ef49340a2dc333fa8a6f3380ffa732f7a626326090e2321af59831e4c1ee31cd2cc2316461b02e8161812e5e87332e5ad0f42dbc729b2d5db3a82b7606152b61d0852adb030f2a7f57d22a4383fa299e18fb298a64c92946da2728d33cda28c93b4a281f5435277001772629e4ba258b089325050bbd23d4433c23771c9922a83ace224ab55921fceae321b1134020d53b2f20d44a15
  | 8, 2 => 0x5df314645d2be6265cf92bd15c09abb45abc8ed05a718fc25a3189ca582c6ced5759a0dd5627727b55eec6f455b0691a551bf51d54b439e853af9a6d53a138d551e8ca485169f3c25146eedb50a5f51e4f402cf04f3dc68f4f23b3f54ee79c974ea4dd984c976bcf4c3413564c197ce34beff0934b8bd0864a80849f4999d4f84982a83a4979bcf248812873485d335648262bfc47aa86504729fcca460f732745f2116545ec0c41455186bb44fac76444cc331244bce07c44a1f9124464ac9d4424224d42a96605426ce24241bedf3841579f7d40fbaa5140c7e707404f1c0b403c12c6403b100f3f6bf1183f565a033ef803273ed3e4373eb9d19d3ea9d638
  | 8, 3 => 0x7be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47a915ed17a5260d57a4a86af79eed83c781bbe887656ba3b7610422375ae762f75a33844748f851c7433b9e77432ac4a73d6544573c806ee723112c2722f1a6070c409cc6ffad12e6db13d6a6c6fb5386c62fde76c3fb0cc6c3b3fd86c2af9786be59fe46bd100ab6bc50eb06ba28d866aad1ab5698745fb686b79bd67fd978d67f4ec4c67c38335670c27f966a83bea66a00faf6684927765ac0cb865a3f96a65a0717364fe0ced632cf89862fdb3836256236e61c4ca0961acaf4061aab76f60e28372606bdc575fe8db155faa0f485f8fb3395f0aed525ed814615e76f40d5e46c38d5e10b92b
  | 8, 4 => 0x9d4346a79cc887c49c702a6a9c5450049b53d30199f3538199eba47299d191d899a889eb9980045f99601a5b988a940b9856c76d976cea5a969dce7696598bf09510fdda9430861d93ef512a9258643392271bc38f7e85b78d6196138d4cfa1f8cf5db518c564a1f8bf9ac1f8bd5dd3d8abc432d8a80765f8a5c00318a4cadd08a31c0758a1e349e891d8b7389162207890870db88f3d1a288d9bf0887eccaff873abcfc86ca8c49869920c3863e8dca85a5fba68533b15684833e2e846c584a8379858d8338b34d82912c538160916380bf2f298065600a8059a2527fdacc907e439ce07e29734e7e1a41d17df89e587ddf8e827dbe67387cd1c3137cc8d37b
  | 8, 5 => 0xbf043721bee9bc69beaa9bedbe91cc00be33af47bd29a123bd0b56b6bceb6dddbbe65413ba7e2584ba6412eaba5dd02cba193071ba0fad65b9c254c7b94a71c2b8a6039ab7f3667ab7304f88b6e81122b6d8d75bb64c94f2b5f3d32ab54ee1f2b5416367b2eae545b2716118b1c03c6db1b9b89cb12b8a76afe6373aafb0ccd5ada2c284ad5b52d7ad2b887fac857047ac0707d9ac03c689aba938e9aa57ed2ba854886da850758ba8249728a7d6ccb2a787170ba6c36e48a641cd3da5e1048ba5131d6fa4c3c76aa4bc5e18a3bc95ada2dc573ea2856c09a1798e48a12276089fe86e8d9ed6f20d9e937c8b9e7fde839e6b37349e3da5289ddc40279d5b548d
  | 8, 6 => 0xe1daa23be18cd7c5e145aa89e079795be04b7191dffc3c88df995cf2df7e4a35ddcd5c28dd2676c2dbe4cf51db1f1e4fda3e4308d9ce1a0cd980a4dad9572f2ed8bf007fd76b586dd7244ef1d6d9413cd56a2110d513ef94d4faffb6d4950c5cd4289873d4029aa7d3360f72d305d437d303e22ad2ef3c3dd2e7ae7fd0a58c92cfe18f39cf539ec1cdd866edcd75390eccaea0ebcb56f0a8cb078035caea6e3dcacc134fcaada87dcaa8a944ca6f605dca247a61c749d4ecc6ac745fc6961c3bc5d12534c5abd254c4724e40c3c94e1ec35c2706c31a71ffc267a10bc25b793ec2054b3fc1c961a3c1a17268c1162fb5c05ae385c01f313fbffa6377bf203be4
  | 8, 7 => 0xff59cf87ff1600c5fe9888c1fe02d276fde618fefcd07d12fc481500fbb7c077fba678c4fb7f6cb6fb443382fa0434e2f889789af886cad6f7965a78f6b1a46cf5fca222f5d284e5f4a87c20f2d2750bf284aa95f2721ab8f1714c2bf1551f9cf0fd7c3cf0fa02bdf0cb414af0c94cbff08bbb4aef602a22ef463ff4ee9ef714ee43f5cfed046030ecdca221eb9a0147eb5d2db6ea6b2033ea52f08fe9c11186e98519f3e955a311e7a23e5ee5b9d19ce548998ee43e99c8e42de242e3db6be9e24d3f82
  | 9, 0 => 0xf4ea3e47ebbf6fd7dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1be137c31b777c4cfb398956eac905a35a31aba40a11191f49222e77090a7af9c904481bd85e9baae6aa615616992b6f75c4f4d0e586cdc5d4d8b8bdc4328eb012efa42272a92cbe4227957f713753dcd120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcfcf0f0fcfcf0f0cccc0000cccc0000a0a00000a0a00000a0a00000a0a00000ffffffff00000000ffffffff00000000fc00f000fc00f000fc00f000fc00f000fffffffffc00f000fffffffffc00f000ecec0000ecec0000ecec0000ecec0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffffffff0000000000000000
  | 0, 1 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5cccc8080cccc8080cccc8080cccc808055555555555555555555555555555555f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aaa00000aaa00000aaa00000aaa00000cccc0000cccc0000cccc0000cccc000000ff00ff00ff00ff00ff00ff00ff00ffffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000ffff0000ffff0000cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa00000000000000000000ff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f000005555ffff5555ffff5555ffff5555fffff0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000ffff0000fffffcfc0000fcfc0000ecec0000ecec0000
  | 0, 4 => 0xeeee0000eeee0000eeee0000eeee0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a81313ffff1313ffff1313ffff1313ffffcccc8888cccc8888cccc8888cccc8888afaf0000afaf0000afaf0000afaf00000000000000000000fffffffffffffffff0f0f0f0f0f0f0f00000000000000000aaaa0000aaaa0000a0a00000a0a00000
  | 0, 5 => 0xafaf0f0fafaf0f0fafaf0f0fafaf0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffffffffffffffff0f0f0f0f0f0f0f0fafaf0f0fafaf0f0fafaf0f0fafaf0f0f0f0f000f0f0f000f0f0f000f0f0f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fcfc0000fcfc0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 6 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0f0f0f0f0f0f0f0f0a0a00000a0a000005555aaaa5555aaaa5555aaaa5555aaaaccccc0c0ccccc0c0ccccc0c0ccccc0c05050f0f05050f0f05050f0f05050f0f0aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0af0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555
  | 0, 7 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fccccc0c0ccccc0c0cccc0000cccc0000f0a0f000f0a0f000f0a0f000f0a0f0005f5fffff5f5fffff5f5fffff5f5fffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5aececa0a0ececa0a0ececa0a0ececa0a0fafafafafafafafafafafafafafafafa
  | 0, 8 => 0xa0a0a0a0a0a0a0a000000000000000000000ffff0000ffffffff0000ffff0000fcfc0000fcfc0000cccc0000cccc00005555555555555555aaaaaaaaaaaaaaaa0f0ff0f00f0ff0f00f0ff0f00f0ff0f0a8a80000a8a80000a8a80000a8a800005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaaaaaaaaaaaaa0000000000000000
  | 0, 9 => 0xafafafafafafafafafafafafafafafaf131313131313131313131313131313130f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0000ffff0000ffff0000ffff0000ffffccccffffccccffffccccffffccccffff33333333333333333333333333333333ff00ff00ff00ff00ff000000ff000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 0, 10 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffc00fc00fc00fc00fc00fc00fc00fc00aaaaffffaaaaffffaaaaffffaaaaffffcccccc00cccccc00cccccc00cccccc00aaaaaaaaaaaaaaaaaaaa8888aaaa88880f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f
  | 0, 11 => 0x55505550555055505550555055505550ececececececececececececececececffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000fcfcccccfcfccccccccccccccccccccca0a0a000a0a0a000a0a0a000a0a0a000
  | 0, 12 => 0x50505050505050505050505050505050ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ececccccececccccececccccececcccc0f0f0f0f0f0f0f0ffffffffffffffffffcfcfcfcfcfcfcfcecececececececec55550000555500005555000055550000fcfcfcfcfcfcfcfccccccccccccccccc
  | 0, 13 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffa0a0a0a0a0a0a0a033330000333300003333000033330000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0
  | 0, 14 => 0xafafaaaaafafaaaaafafaaaaafafaaaa1111ffff1111ffff1111ffff1111fffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f003030303030303033333333333333333fffffffffffffffff0f00000f0f00000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 15 => 0xaaaa8888aaaa8888aaaa8888aaaa8888a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0cccccccccccccccccccc0000cccc000005050505050505050505050505050505
  | 1, 0 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffff5555ffff5555ffff5555ffff55550f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c333330303333303033333030333330300f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 1, 1 => 0xccccccccccccccccccccffffccccffffaaa0aa00aaa0aa00aaa0aa00aaa0aa00a0a0a0a0a0a0a0a0a0a00000a0a00000fffff0f0fffff0f0ffff0000ffff0000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0cccc0c0ccccc0c0ccccc0c0ccccc0c0c00005555000055550000555500005555f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 1, 2 => 0xcccccfcfcccccfcfcccccfcfcccccfcf0000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000cccceeeecccceeeecccceeeecccceeee00ff00f000ff00f000ff00f000ff00f0
  | 1, 3 => 0xfc00fc00fc00fc00fc00fc00fc00fc5f5f00005f5f00005f5f00005f5f0000ffee0000ffee0000ffee0000ffee0000ccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000ffff1111ffff1111ffff1111ffff111100000000000000005555555555555555ececececececececcccccccccccccccc
  | 1, 4 => 0x303ffff0303ffff0303ffff0303ffffa0a08080a0a08080a0a08080a0a08080ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc00005555777755557777555577775555777733333300333333003333330033333300
  | 1, 5 => 0xfafafafafafafafa00000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0afcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f000f0f0f00050500000505000005050000050500000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a055555555555555555f5f5f5f5f5f5f5f
  | 1, 6 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffaaaaa0a0aaaaa0a0aaaa0000aaaa0000
  | 1, 7 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0303ffff0303ffff0303ffff0303fafafafafafafafaaaaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000ffaa0000a0a0ffffa0a0ffffa0a0ffffa0a0ffff3333222233332222333322223333222233333333333333333333000033330000
  | 1, 8 => 0xffff0000ffff0000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0fff0f0f0fff0f0f0fff0f0f0ffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0f0fffff0f0fffff0f0fffff0f0fffffaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa80a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 1, 9 => 0xf0f0f0f0f0f0f0f0000000000000000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fafafafafafafafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffff0000ffff0000eeee0000eeee0000aaaa0000aaaa0000aaaaaaaaaaaaaaaa55555555555555555555ffff5555fffff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 1, 10 => 0xaaaafafaaaaafafaaaaafafaaaaafafaa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffffa8a88888a8a88888a8a88888a8a88888
  | 1, 11 => 0xffff0000ffff0000cccc0000cccc000055555555555555555050505050505050ccccddddccccddddccccddddccccddddffaaff00ffaaff00ffaaff00ffaaff000000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffff00ff00ff00ff000000eeee0000eeee0000eeee0000eeee0f0f00000f0f00000f0f00000f0f0000
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fafa0000fafa0000fafa0000fafa0000fcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0cc00cc00cc00cc00ccccccccccccccccfefe0000fefe0000fefe0000fefe0000ff00ff00ff00ff00ff00ffffff00ffff
  | 1, 13 => 0x5454545454545454545454545454545400000000000000000f0f0f0f0f0f0f0fafafffffafafffffafafffffafafffffcccc0000cccc0000cccccccccccccccccccc4444cccc4444cccc4444cccc4444fff00000fff00000fff00000fff000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000
  | 1, 14 => 0xaaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababfff0fff0fff0fff0fff0fff0fff0fff0555f555f555f555f555f555f555f555f5555555555555555fffffffffffffffff0f0f0f0f0f0f0f0f000f000f000f00055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 15 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f555555500555555005555550055555500ffffffffffffffff0f0f0f0f0f0f0f0f57575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff0300000000000000000000ffff0000ffff
  | 2, 0 => 0x3333000033330000333300003333aaaaaaaaaaaaaaaaa0a00000a0a00000ffff0000ffff0000aaaa0000aaaa0000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8aaaabbbbaaaabbbbaaaabbbbaaaabbbbffffff00ffffff00ffffff00ffffff00
  | 2, 1 => 0xf000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0fffffccccffffccccffffccccffffccccffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcaaaaaaaaaaaaaaaa8888888888888888
  | 2, 2 => 0xffffccccffffcccc0000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeff00ffffff00ffffff00ffffff00ffffffffccccffffccccccccccccccccccccf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 2, 3 => 0xddddddddddddddddddddddddddddddddff00ff00ff00ff00fffffffffffffffffffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffff0000ffff0000ff000000ff000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffee
  | 2, 4 => 0xfcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0000000ff000000ff000000ff000000ffffffff00ffffff00ff00ff00ff00ff000303030303030303030303030303030300000000000000003333333333333333fefefefefefefefefefefefefefefefe
  | 2, 5 => 0xffffffffffffffffffffccccffffccccffccffccffccffccffccffccffccffccfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaff55ff55ff55ff55ff55ff55ff55ff55eeeeeeeeeeeeeeee0000000000000000
  | 2, 6 => 0xfffffffffffffffffffff0f0fffff0f011111111111111111111111111111111000000000000000000ff00ff00ff00fffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffaaffaaffaaffaaff00ff00ff00ff00ffffffffffffffffffccffccffccffccfffffafafffffafafffffafafffffafa
  | 2, 7 => 0xf0f00000f0f000000000000000000000eeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffffff0fff0fff0fff0ffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fafaaaaafafaaaaafafaaaaafafaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0xa080381800a050200802005
  | 6, 0, 0 => 0x282018140f87980a1d0e0502e00602830281b0980180a080d050140060282018100b86580a0c0105c260060282030170b00180a08060502a0060285014090980180a1204030040060284410100780180a08060080c00602820180e0500180a08060081a00602820180b0500180a080100412006
  | 6, 0, 1 => 0x282054270800180a08148a02e00611014100c0a01980a080609c4c0060282028060008580a0806008020060282038070b80180a080605c4a00602830480a098018440504030281b60282028230480180a0c0a0182600611014100c0105d8440504050140960282004170008580a080605040006
  | 6, 0, 2 => 0x282018101a80180a1d0e0d02e00602820281b0480180a0806050660060282028320480180a08188402e00602844100c080c180a080a0bc12006028205c020080180a080105c12006028205a140508580a08160500c0060282056140500180a080a0282c006028201802050018440504030480a6
  | 6, 0, 3 => 0x282018141e0018440504030040160282018070500180a08010040021602844103b0805d80a1104040740060282018240d80180a08060e40c0060282070020080180a37040300400602820280a1b00180a0c010042600602820480a0480180a1d06050140060282018141180180a080a01812006
  | 6, 0, 4 => 0x282054140500180a08060e41400602820180e0300180a0806050360060282018141900180a1104030204460282020172180180a08060505e0060282018020b80180a0806008840060282018022080180a0806008004060284410100b8fd80a08060f8140060282018011280180a081e85014006
  | 6, 0, 5 => 0x292418140500180a0806040900060282018020011d80a08060084c0060282018140300180a4604030201760282018180b80180a0806114140061101418140504d80a110401c02006
  | 7, 0, 0 => 0x2a844100c0805c00e0508950201704801c440508820181029b81422082905c12007028445a100b84c42e0508820181028801c0a11040402e50003814100c0813c9800702844100c0b93800e0508820202304801c0a11040402e4d0038880a0806040144c70284410240b82400e0508830200609801c0a1104030960100381422081685c94217
  | 7, 0, 1 => 0x2970100c0a05cb4e052a030201726001c0a1104030205f003814100c2905c9800702844105e0b80042e050405c940926001c0a5d040302817003814b80806040b65a702844100c2c85c00e0504030481726001c0a1104030205800381410270805c120071101422080604036e0508820204104801c0a11040302057003814100c0815898007
  | 7, 0, 2 => 0x2844a80c3505c00e0504030041700801c0a11040302069003814d008060400c00702844100c0a19c00e0508820181033195c44050882056100bb8880a1104030bc1771101422080805c2ce050805c121326001c0a1104030c80600398c0a11040b42017702844100c3105c00e0504030204126001c0a0806040366100381422080618014007
  | 7, 0, 3 => 0x284410100b00400e0508820207104801c0a70040401409003814226f060402e007110142208060400ce0508820181037101c0a080e0502e09003814220806034da0070282034100b93000e0508820200600085c0a1104030960a0038142208360402e007028443a0c0803400e0508820202800801c0a6b04070200a003814d6080e0d02e007
  | 7, 0, 4 => 0x282018140081800e050882034790b801c0a110404002780038142208081dc120070282018100b9d800e2202820201704931c0a7004030201b00381410750805ce800702844100c0b9cc00e0508830280d09801c0a11041c8201710b814100c081c498007029ac100c0a02800e052e020181006969c0a11040ac200100381422080601c2e007
  | 7, 0, 5 => 0x284410142782400e0508820184141001c0a110605cda13003814220806050c20070282018140503400e0508820181740801c0a11040402e800038142208060d01a0070284418103f84c00e05088205a1000885c0a0806050141b003814220806040fc0070284410103e82400e050882018103e001cf60508820f4100bb81422080809812007
  | 7, 0, 6 => 0x2844921a0805c00e052e020181725169c0a081c030280a0038142208160400c00702844100c0821c00e050882018100f901c0a11040ac200a00381422083005c1200702844100c2f02800e0508820200a0b001c0a6b040702057003814100c081f4980070282018101313000e0543020181030801c0a11040402e85003a100a110403020837
  | 7, 0, 7 => 0x110142208060501ae054602038100b801c0a1104030208b003814100c0a0280c0070284418103384c00e0508820205b04801c0a11042282e09003814220806050cc4070282018100522400e050882018142b801c0a11042202017003814b80c0805c265a702844104b0b82400e0504030c01726001c0a1104030ce4a00381410100082498007
  | 7, 0, 8 => 0x11014220806040fee22028443a0c0805dc0a11060402e900038142408060501400702844100c0a1a400e0504030205b26001c0a08061780417003814100c0a0280021702844100c4785c00e0508820180200801c0a1104030c801003814220806040dc47702844100c0823800e0508820341046801c0a11040b4200a10b8142208060411a007
  | 7, 0, 9 => 0x284410100d82400e0508820181019801c0a11040406409003814100c0805d2c00702820520c0810800e0508820205304801c0a11040302095003814220c069282600702820200a0493000e050882018104a24dc0a9204030200a003814100c4885c980070283028170504c00e2202844100c0b9b5c0a11040405e090038145254060402e007
  | 7, 0, 10 => 0x2844105e0b82400e0504030201b26001c0a08062702e4c003814109b060402e007028443a0c0800400e0508820186405001c440508820181033b8153408060402e00702844102a0a05c00e050882018390b801c0a0806040a64c003814220815840b000702844100c0826480e050882020660b101c0a1104031300100381422080625c2e007
  | 7, 0, 11 => 0x284418100ba7c00e05040ac201726001c0a08061782e4c00381410100b8589800702844100c0827800e05088409e0909801c0a9d040302017003814220c081842600702844100c2285c00e05088209e4a04801c0a11041882e16003814220806004da00702844100c3092800e220284418140b84dc0a1104030f25b003814d0080604014007
  | 7, 0, 12 => 0x2844100c3312880e050892418102d801c0a1104030ae4a0038142208060414c00702970100c08004b4e220282018140b829c0a08062942e4c003814102c06050140070284410105202400e0508820181027801c0a11040400c0900381422080604146007110142208060d02ee055102018100b801c0a110403020a100381422080605d40007
  | 7, 0, 13 => 0x11014220c0803426e0508874181005001c0a11040b4206910b8142208150401a0070282018100ba9c00e0504030200626001c0a1106040cc13203814220816040020070284418140084c00e0508820181011801c0a1106040ae13003814100c08028c20071101422080603494e050882018102b001c0005040300401003014100c1384000407
  | 7, 0, 14 => 0x2844100c0810800e0508820200a1b001c0a1106040d2130038142208060415200702844100c1a00400e2202820181405001c0a1104030f20d003814220806041500073d8880a110404002e0508820c00100085c0a0814830202600381422081c05002007028205a100b93042e0508820181020801c0a1104030146d0038142208061a494007
  | 7, 0, 15 => 0x284410140080042e0508820181058001c0a110605014130038142249060401a007028441010008015ee0508820201757001c0a08568304e170038880a11040409e0970284410ac0805c00e0538020182405001c0a5c04030200a2d38880a11040302061702844100c082ac00e050882034100b801c0a11042a82017003814100c0a02802007
  | 7, 1, 0 => 0x2844100c1a02800e050407020175b001c0a111b820185e003814220856ad42e0070282018020800400e050882018105a001c0a080612ca64c0038880a11040302801711014220806040aee220284418172504dc0a11040402eb3003814220808004ce00702844185e0084c00e0508820181059001c0a11040a82e4a0038142208062c42e007
  | 7, 1, 1 => 0x282018105d13000e0508820180127001c0a11040f4200a00381422080605d7200702844100c080f000e2202844100c081a5c0a110e83020570038142254060404c00702844100c291f400e0504030285326001c0a11040302eb800381422080a0341200702820184b0693000e0508820206900085c0a11040402eb700381422081c17802007
  | 7, 1, 2 => 0x287418100b93000e0508820181427801c0a11040e0024a003afc0abe04030201771101422080605014e0508820bc0100085c0a110405cda09003814100c0a028120070284418012504c00e0508820207f04801c0abd040302017003814221d0805c120070284410105e00400e0504030280d26001c0a110403020770038157608060502e007
  | 7, 1, 3 => 0x2844100c0831400e2202844102a0805dc0a5c040402e092d38142208620402e00702820520c6185c00e05088e0200109801c0a08060502ec2003814100c0b9b4980071101422080617802e050882018600b801c0a110403020c100381422080813d800070284410100b9b842e0508820200104801c0a0806040fe4c0038141029060401a007
  | 7, 1, 4 => 0x2844101a0816c00e0508830144a09801c0a110403020ca0038142208060d0ae00702844100c0832400e050882190100b801c0a1104030205b0038880a1104030f21770284428170484c00e050612c2e1326001c0a11040302841003814100c638502e0070284410103382400e0508820184b0b801c0a110403020c60038000a0c0a02826006
  | 7, 1, 5 => 0x2844100c1203400e0508820181067001c0a110433420010038880a1124830201770282028170502400e050882198100b801c440508820180125381422081a05c120070284420010980042e050403196100b801c0a1104031221700381418140b84c9800702844101a0a05c00e2202844100c081f9c0a0806040ce4c00381422080092800217
  | 7, 1, 6 => 0x2844100c0814c00e2202844103808005c0a0806041a44c00381422080805da200702844a80c0803400e0508820187900801c0a1104030a40d003814100c29928980070282018100513000e0508820181068001c0a08060d02e4c003814520c0805c2600702844100d2502400e0508820181017801c0a1104040020067b8880a110604002137
  | 7, 1, 7 => 0x2844100c0a1c400e05040301a4a26001c0a110403020d50038142208060403600702844102b2905c00e050882018106a001c0a0c0814c264c0038142208062702e007029c0100c0a02800e0508820181069801c0a110403020320038142210068242600702844100c2f00080e0508820201600101c0a080609c200d00398c0a110404002007
  | 7, 1, 8 => 0x2844920c0800400e0504030286605001c0a5d040402ed8003814100c0835c9800702830200d0993000e0508820341006801c0a11042b450170038880a11040502e097029ac10100bb0800e2202820184b0b931c0a8c04030200a003814100c083589800702844100c2f10400e050403028170d801c0a5c04030f2172d3800440504030280a6
  | 7, 1, 9 => 0x284418102784c00e2202844101000885c0a0806070280d003814b849060402e5a711014220c0802826e220282018140b931c0a11040314a17003815b408060501400702844100c00a0800e0508820541005001c0a1104040c20900381422080613c940070282018100bb6400e2202844100c05129c0a1104030bc1700381422080805c2c007
  | 7, 1, 10 => 0x2820184b0093000e050882018dd0b801c4405040a418100bb81424080609c200070282018140b81800e0508820184125001c0a110403020a40038142208060400c00702b70100c0a02800e05040409e0926001c0a0806040c24c0038142208061e414007028201814050003ce05040a4201700085c0a1104030287d003814100c0a05db6007
  | 7, 1, 11 => 0x2844920c0802800e050605c941326001c0a11040682e4a0038880a0806040a64c7028304e100b84c00e2202844101006825c0a11060408213003814ba080a05c1200702820185e0100400e0504030280a00169c0a1104040cc0920381422080a004120070284410102b82400e050885c940909801c0a0806041be0a003814220806041bc007
  | 7, 1, 12 => 0x2a18100c0a05c00e0504030206926001c0a08148302001003814220806050b600702845c00c0805c00e0508868201709801c440504030200d2638142208081a4120070284410380810400e0504030481705001c0a0806040a6db003814100c0e0500c0070282018103313080e053582038140b801c0a0806050024c003814100c0815c98007
  | 7, 1, 13 => 0x2844100c3892800e0508820183900801c0a11040a986100038142208061801a0070284410e30805c00e0508820280a04801c44050882018e20bb814e008060289400702820184b0513000e0508820185e0011dc0a0c0e0502e130038880a1104030204f702844102b081f400e050438418100b801c0a1104030bc2600381422080630c4c007
  | 7, 1, 14 => 0x2844100c2583400e2202844a80c0805dc0a08060706817003814100c0a02898007110142208061482ee0535820381006801c0a087283028170038880a110405c940970284410102080042e0538030200a09801c0a110417802090038142208060082e007110142208060902ee050882018640b801c0a1104030d41772381422080612ca6007
  | 7, 1, 15 => 0x1101418100b84c98e2202844101a0805dc0a110439820670038142208061f49400702820520c0802800e050882018105d001c0a08150402e4c00381422083c85c1200702844100c0a06c00e2202820181725131c0a08060503e0a003814100c2f004980071101422100b82426e0508820181429801c4405040304e100bb8880a110403020417
  | 7, 2, 0 => 0x2844a80c0800400e057502018140b801c0a1104030a401003ba40a5c04030201770284410012502400e0535820381003001c0a11060402ee8003814100c3c85c9800702844102b0a05c00e0504070281700085c0a11040b4c01710b81422080a05c2c0070284418101304c00e0508820182400801c0a110403130170038142208738402e007
  | 7, 2, 1 => 0x284410100b8d800e0508820181000801c0a110403028060038880a7004030200a70284410100bbb842e0535820381725001c0a0806004944c003814220806041da0070284418600b84c00e0508840020909801c44050882018ec0bb814100c138400200702844102a0819800e0508924201704801c44050403038140bb8142208063ac1a007
  | 7, 2, 2 => 0x28205a0c0a02800ef302844100c08199c0a11043c820010038000a080a0281200602844102d0a05c42e0508830961709801c0a110403020f10038142208780402e00702844100c2d92800e0535870201709801c0a0c08004264c00381422080d0400200702970100c0a02800e0508820181077801c0a49060402e4c0038880a110403020717
  | 7, 2, 3 => 0x2844100c083d800e0508820144a04801c0af504030280a0038142208080980021702820181c0a00400e050882018107a001c0a1104030480a003814220806040ce00702844102b0803400e0508820185e06801c0a11040402c0d003814b8080d0402e5a70282070100093000e000282018020b80180a1106040b613003814104b0b82498007
  | 7, 2, 4 => 0x1101422080800412e0508820185325001c0a0806028944c0038000a0806050360060282018140b9d000e050882018100a801c0a110802812130038880a1104030207d70282028170493000e2202844100c08099c0a08060402ef82d38142254060401400702844100c083dc00e0504030280a00101c0a1104030a40a00381422080813c02007
  | 7, 2, 5 => 0x282020530493000e05088207a100b801c44053582038100bb8880a0806040024c70284418100d84c00e050882018106b001c0a1106040a6130038142208061780c0070282020012600042e05040a4201704801c0a11040b4200d10b81422080606c94007110142208061802ee0506040141326001c0a1104068200a003814220806041a4007
  | 7, 2, 6 => 0x2820520c3505c00e00028201814030018f6050882020010038880a1104030205b702844100c0835c00e0508820561725001c0a11040408267003814220806041f40070284410170b12800e0504030381405001c0a1109020185e0038142212040402c00702845f20c0805c00e050882018100f879c440508820184b0bb814221d0e0402e007
  | 7, 2, 7 => 0x2a18100c0a03400e050882018107f001c0a11043f420170038142208060380200702844100c3000400e0508820181010001c0a110403020fc0038142208081b8022170282018020805c00e053587438100b801c0a11040402efb67b814100c0814c1400702844185e0b84c00e05088402e1609801c440508820181065381410100682498007
  | 7, 2, 8 => 0x14d6080e0400200702844100c0841800e000282018240500180a08060502f0500381422080813c1200702844100c0818400e050403020178240dc440508820200a04b8142208060189400702844100c0840800e0508820181080801c0b0004030280a00381422087f8402e007
  | 8, 0, 0 => 0x29c02208060401a00802844100c790402e00800014220806040cc407000142208060500200700014220806040ae00700014220c0b9282600711014220806040020080282018100b8349800802844100c0d0402e00802844100c0805e100080284410380805c1200802844100c0805e0e00802845b408060502e0080282018102985c980080284410100b834120080284418100b82426008
  | 8, 0, 1 => 0x2844100c081981a00800014220806040d20070282018100b931b60080284410ad060401400802844100c0813c2e0080284424080630c2000802844100c850402e008110142208060402e0a802844102c0604014008028461208060402e0080297022080d0402e00802844100c0a05c005a802844100c0837c2e00802820700c0805c98008000880a1104030200d702844100c5a8402e008
  | 8, 0, 2 => 0x2844100c0805e0800802848100c0805c98008000142208060501400711014220806040140080282018100b9300021802844100c0805c82008110142208060402e09802844100c0805d320080284410103305c2c0080284424080805c1200802845b408060401a0080284410100b8240021802c302208060402e0080284418c30805c26008858142208060402e00802844100c0805df0008
  | 8, 0, 3 => 0x2845ea0806040e2008029c0220c0805c26008029a022080604002008000142208150402e00702844100c0805e1e008000880a11040302e4a702844100c080340093802844100c08034005a80001422080617802007029c022080605c94008028461c08060402e00802844100c2585c9800802c342208060401a00802844100c0805c0065802844100c080280200802820ea0c0805c98008
  | 8, 0, 4 => 0x29ac100c0e0402e00802844100c888402e008028441029060402e008029c0100c0805c140081101422080630c201780284418103305c26008028442408150402e00802845b4080605c9400802c002208061482e00802844100c080041200802844100c880402e00802844100c3305c9400802844240806040cc00802844100c0a05c980083d8142208060402e008000880a11060402e137
  | 8, 0, 5 => 0x2844100c0803498008028457608060402e00802844100c0805d8000802c34220c0805c2600802844100c0b928005a800014220c08004260070284410ad0805c120080284410e6060401a00802844100c0814c9800802c542208060402e0085f8880a11040302017802c502208060402e008000142208060049400702844100c898402e00802c48100c0805c9800802844100c0805ce2008
  | 8, 0, 6 => 0x29702208060502e00802844100c0805c00478110142208061e820178000000a08060501400602844100c0805cfa00802844100c0805c4c00811014e011040302017802844100c2f0400200802844100c618400200802844100c0802812008028215a0c0805c98008420880a11040302017802970220806040b60081101422be04030201780001422081c040020070284418100b84c005a8
  | 8, 0, 7 => 0x11014100c0805c9800811014220806040cc17802844102d060502e00802844100c0805d840080001422080602894007028463008060402e00802844100c0805c011780284410100b8041200802844100c080a02e0080001422080a05c120071101422080805c1200800014100c2585c9800702844100c0805d6c0080284410ad061a82e00802844100c0805e2c00802844100c0805ddc008
  | 8, 0, 8 => 0x880a110403020017029c02208060400200802844100c138402e00802844100c638402e00802844111b060402e00802844111a0805c1200802844100c0805d280080282018100b8049800802844100c0a05c004080001422080800400217028463208060402e00800014220c080282600702844100c0805d0600800014100c0a05c9800702845ea08060502e0081101422da0403020178
  | 8, 0, 9 => 0x142208080341200702844100c08198020080284418100b84c980088f0142208060402e008110142208060402e5a8029702208060401a008110161a11040302017802844111d060402e00802844100c6184014008000141029060402e00702844100c158402e00802844100c0805c2c00802c00220806040fa00802844100c0805cb600802844100c0b9289800802844100c0805c011c8
  | 8, 0, 10 => 0x2820184b0805c9800802844102d060402e2180282018100b8289800802844100c080340040802844100c0e0502e00800014100c080349800702845ea08060401a00802c34220806040fe00802844100c0805cf00080282018100b930e800802845b4080604002008028441120060402e00802844102d060401a0080284410100b8281200800014100c0814c9800702844100c8f8402e008
  | 8, 0, 11 => 0x2844100c0805e4400802845b408060401400802844100c0805e420080001422080b928120070282018100b8249800802844100c08198140080297022080605c9400802844100c081b80200802c002208060502e008000142208060409e00702844100c0805c3600802844100c08004005a8000880a1104030200a702c342208060400200802844100c0814c2e008029c022080604014008
  | 8, 0, 12 => 0x2844100c0b9280040802845b8080604014008028445a0c0805c2600800014100c0b9289800702844100c08028001e802845ea080605c9400802844100c0805db6008028446e0806040020080001422100b8242600702844100c0e0401a00800014100c138402e0070001422080604082007028464608060402e00802844102d0605c94008110142208060402e4c802970220c0805c26008
  | 8, 0, 13 => 0x2c002208158402e008028441075060402e00802c982208060402e0080284410100b82400cf80297422080805c1200802844100c928402e008028215a29060402e00802c002208060401a0080284418100b84c0040802844100c08028005a802844100c0805e480080284410c30805c1200802c34220806040140080001418100b84c980070001422080d0402e00702844100c0805c0c008
  | 8, 0, 14 => 0x29c022080805c1200802844102d0805c0021811014b81104030201780284410100b825b000802844100c0e05c9400800014220806040e200700014e0080604014007028465208060402e00802844100c0805c01288028441127060402e00800014100c0e0502e0070282018c30805c9800802844100c0e0400c00802844100c350401a008029ac22080e0402e00802844100c0800498008
  | 8, 0, 15 => 0x2844100c0805e580080284410e5060402e008028462408060402e008000880a08060402e4c71101422f504030201780284410103305c12008858880a110403020178029ac2208060502e00802c0022080605c94008029c0100c0805c98008110142208168302017802844100c0805c012b802844181c0805c26008000880a11040402e097028465408060402e00802a182208060402e008
  | 8, 1, 0 => 0x2b68100c0805c98008000142208080041200702844186a0805c2600802970220806040020080282018103305c9800802844100c0807c14008028465c08060401a008028455a54060402e00802844112d060402e00802844100c390402e00800014220806040fa00702844100c082501a008000142208060404c00702845b4080805c12008110142208060402e40802844100c0802898008
  | 8, 1, 1 => 0x3d8880a11040302017802844100c3005c0021802cc02208060402e008028441038060502e00800014d6080e0402e00700014100c080049800702845ea08060400200802844101c0805c002180284410100b824005a802844100c8f8401a00802cbc2208060402e00802c3422080805c1200802844102d060400200802844100c0a05c1a00802844102c060402e008000142208061802e007
  | 8, 1, 2 => 0x2844100c850401400800014220808028120071101600110403020178029702208060401400802844100c0805c00af802844100c0805d1200800014220806040b600702844100c08004820080282018100b930005a802844100c0805cfe00802c34100c0805c980081101422080607020178029ac2208060401a00802845d408060402e00802844100c08004004080001422080612c2e007
  | 8, 1, 3 => 0x29ac22080605c9400802a482208060402e0080282018100b9300103800014220806040a600702844100c0802800408028466208060402e00800014100c080289800702845ea08060401400802844100c0805cce008028441038060401a00802844100c0e0400200802844100c8d0402e008110142208061a820178028442408060502e00802844102d060401400802844100c0a05c00218
  | 8, 1, 4 => 0x142208158402e007000142208061782e0070001422080805c2c00702844100c258402e00802cd02208060402e00802970100c0805c005a802c0022080604002008029ac220c0805c260080284410ad060404c00802844100c0813c12008000142208060403600702844100c0805c0133802844100c0805ce8008028466408060402e00802844100c300402e0080284410100b82498008
  | 8, 1, 5 => 0x142208060400c00702844100c0800400478028465208060401a00811014232e04030201780284410380605c940080284418100b8342600802844100c0805e6a00802844100c0e04014008110142208060402e838029a02208060402e00802844100c0b83494008028442408060401a0080284410100bbec1200802844100c080340021802844100c082f02e00802844100c3504002008
  | 8, 1, 6 => 0x2970100c0805c9800802cdc2208060402e00802844102d0805c1200811014d611040302017802844100c350401400802844100c61840004080284410102785c1200802844100c0805e0a00802844100c0805cc20080297022080805c1200802c002208060401400802a182208060401a0088f0880a110403020178000142208168402e21702844700c0805c2600802844100c0805e6c008
  | 8, 1, 7 => 0x2844100c150402e00802844100c0a05c0200802844100c0805cae008029ac221d060402e00802844100c2f0402e0080284418100b84c00218110142208060502e008028205a0c0805c980080284410100b824004080001410100b8249800702845ea080805c120080284424080605c9400802844102d06040d2008028465c0806040020080282018c3138402e00802844100c0b92800218
  | 8, 1, 8 => 0x318142208060402e0081101422081c03020178029ac22080604002008028461c080805c1200802ce02208060402e0080284410ad060401a008029c02208060902e008029702208060402e5a85f8142208060402e008110142208060402e0d80282018100b9300040802844100c0805c00cf80284410cd060402e00802bd4100c0805c98008029742208060402e00802844100c081982e408
  | 8, 1, 9 => 0x2844100c0a05c1400802844100c080041a008000142208060501a007110142208060401a00802844100c3d0402e00802844100c0805db0008028465c08060401400802844101c0805c1200802844100c0819800408420142208060402e008028467208060402e008029702208061e42e008028457c08060402e0080282018100bc10980080284410ad0630c2e00802844100c0805cd2008
  | 8, 1, 10 => 0x2c00100c0805c9800802844106a0805c120080001422080605cda00702844100c08034ce008029ac22080604014008029ac2208060d02e00800014220806040fe00702844100c0805c00e48029702249060402e0081101422120403020178028441038060400200802844100c2f05c0200802c0022080805c12008110142208060402e218748142208060402e00802820181c0805c98008
  | 8, 1, 11 => 0x2844100c0b80494008028442408060400200802844100c0805cdc00802844100c080040021802844100c080281a0081101422080605c9400802844100c0805c0093800014b808060402e5a702844100c080283600802820186a0805c9800802844100c080040c00802845b808060402e0080284410100b8258000802844100c0805c001e8028455a0c0805c2600802844100c0a05c12008
  | 8, 1, 12 => 0x14100c0a05c1400702844100c080280c008028465c080805c120080284410ad0805c00218798142208060402e0080284410380805c0200802844100c0803412008028446e08060402e008028467808060402e00802844113b060402e0080284418100b8042600802844100c0805c013a800014220c0a05c26007028441038060401400811014220c0805c2600800014220806040ce007
  | 8, 1, 13 => 0x2d042208060402e00800014220c080342600702844100c0b82894008028442408060401400802844100c08034c200802844100c080280021802cb8100c0805c98008028441140060402e008029ac220806040ae00802844100c0805c013f800014220806034940070284410e6060402e00802844100c9f0402e0081101422085683020178028467a08060402e00802844100c0805c01038
  | 8, 1, 14 => 0x2844100c0805df60080001422080813c1200702844100c085082e00800014220806040c20070284410ad060400200802844100c0b92812008029ac100c0805c9800802a302208060402e008110142208060402e01802844100c618401a008000880a110403028177029c02208060502e00802844100c0805c3e0080284410100b804002180284418100b82826008029ac22080805c12008
  | 8, 1, 15 => 0x2844100c0a1982e008
  | 9, 0, 0 => 0x284410ad060402e008028442408060402e00802844100c0805c00218028441038060402e00802844100c0805c1a008029ac2208060402e008028465c08060402e00802844100c350402e00802c002208060402e00802844100c0e0402e00802844100c0805c0040800014100c0805c9800702845ea08060402e00802844102d060402e0080001422080805c12007029702208060402e008
  | 9, 0, 1 => 0x2844100c0805c005a802c342208060402e008000142208060400200702845b408060402e00802844100c081982e008000880a110403020177029c02208060402e00802844100c618402e00800014220c0805c260070001422080605c9400702844100c0805c1200802844100c0805c14008000142208060401a00702844100c0805c02008000142208060502e007110142208060402e008
  | 9, 0, 2 => 0x2844100c0805c980080001422080604014007
  | 10, 0, 0 => 0x142208060402e007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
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
  | 0, 0 => 0x3ff8003ff0000000000000f8f000000000000000000000000073800000000000003ffffffffff000000000000000001c001fc000070001fc00000000000fffffffffff8000fe01c7c0000000000000000007ff8000000000e7000003301980039c331ffffffffffe00000000000000000
  | 0, 1 => 0x1c0191cf9c50303cc6e6341e73cc81c7c001c000000600300007c7e007fc647318d78f8cc9a64de460cca07e00007fe1c1c1fc0fe071fe1fc038f8e03808000000000000f8f00700730000000e0e0000000373e003f03ffff003c7c7c07e03f1c03c07f8001ff8001fe01fff0007e001ff
  | 0, 2 => 0xe00e6e339ca1c1ccd966c86e7ccd01f80001ff80000660330007386638000000000070000000001b9c000071f0000000000000000001f1e0003fff003fff00ff0007ffc0fff007e0737ffce57f8e7fff365ff3e7ffffffc000003fffc000000ffffc00071f1f87c180001e3cf1e01f1fe3
  | 0, 3 => 0xfffffffffff1c1c00000006e7c0070073000000000000000000000003f0000000003fc03f80000fc003f807e00000001c1c000000071fe0001ff19ffffffe3e3fffffff9183ff81f80001ff870700000001c7f8003ffffc0000000003ffffff00003fe07ff0000000000000000001ffe00
  | 0, 4 => 0xe38fe0000001c1c00000006fff0000070701ce4000066c3360073e66bf1c1ffffffffffffffffffc003fe071f1c070100001830c1801f1f82fc0ff0000001f1f00000007e7f00000000000007ffffffffffffffffc0fc0000ffc000000000000000001c01cc000000000000000001ce000
  | 0, 5 => 0xfc0ffffc00f1f1f01f80fc7e7f0181ffc001ff870707f03f81c7ffff3fffffffffff8383f81fc0e3fc3f9c7fcc007fe1f9f9fc0fe07dff9fc03f00000000e0e0fe000038ff0fe00000001ce070007f03301c7387f00ffe00000038380000000e3ffc0007e00007fe00001e00f0001f01e0
  | 0, 6 => 0xfc000fff9c0ff00fffe603fe70ff81f80001ff80000000000007380007fc678ce72b8f8f3659b2e460f34071f0007c000001e00f0001f1fe003f00003ff0e0e0fe07f038180fe700737180050e0e00c8064373e0080fc03ff003f838007e03fe3fc007c01cdc67395c7c664d326f230665
  | 0, 7 => 0x3f00003ff01f1f01f80fc700f0181c7c001f000000000000007c7800000000000038003f80000e39c3f9ffffffffffffffffffffffe31ffffc0ffffc00fe0e0fe07f038ff0fe71ff371831d7e7e19c8ce5f0c61980e3e000e700000330198003fff31c7fcdc67ff5f9f9ff2ff97dff9fe
  | 0, 8 => 0x39c000000000000000000000007fffffffff8000001ffff8000ffe0000000000000000003e3c003fe32398c6a38399b2cd90dcf99afc0ff003ff01f1ffe07f00700ffe0007000000000000000000073e003fffffff18fffffccfe67ffc63ccfc01cdc6739400000000000000000
  | 0, 9 => 0xfc0fffff9cf1f1fcdfe6fc7e7fcdfe38381e019ffff810c087f800013f03ffff003c7070064032180300400001fffffe0001ffffff80001ff038f8ffffff0000ffffffc0f8ffffe38381e0f9ffff870c387f838073f0003ff0003fc00000000fc00001c01cc398c6a383864d3268dcf865
  | 0, 10 => 0xe00e60039c01c1ccc066006e7ccc00000719ce5000066cb364073866800000000003ffffffffff00003fe00001f80001c001ffc00070001ffe00e6ffffff1c1cffffffc6e7cff81c7c7e0000000078f000007c7f8f8039b8ce72870730618301b9f305f81ffff801ffffe67f33ffe31e67
  | 0, 11 => 0x1ff001cc630e3e0326990391803281c7c7e1fe600007ef3f7807fffeffffffff003ffffc07e03fffffc07ffffffffffffffe0000007fffe00e00e6e339ca1c1c00000006e7c007ffff8000000000000000000000000ffe3f0f8300003c79e3c03e3fc600000000000000198000001ce198
  | 0, 12 => 0x3f00000630e0e032019038180327ffffffffff8e0e66cb364373e66bf039bffe72800000000000000000071f1f87c180001e3cf1e01fffe3fc0ffffc00ffffffffffffffffff81ffc7e1ffe00007ef3f7807fffec7fc640000038f8c000000e460c0007ff1f87ff80001e3cf1e01f1fe3
  | 0, 13 => 0xfc000ffc00fff00fff80fff000fffffffffffff800066033000738663f1c1c000003fffc000000fc1c00007e00007fe1c1c1980cc071fe198fffff003ff0fffffe07f03fffffe7ffffffffff800078f3c7807c7f8f8039b8ce7280003301980039c331ffffe007381ffff980cc07ffff98
  | 0, 14 => 0xfc0ffe339ca1f1fcd966c87e7fcd0e380fffffff1f1fffffffc8007fc0fc03ffffff8383ffffffe3fc3fe00000007fe00001fc0fe000001fcfc00703c003ffff0e1870ff0700e7fffffffffff0700000001c7f8003800038ce70070033659801b9c335fffffc67395ffff9b2cd97ffff9a
  | 0, 15 => 0xe00e6e038081c1cc1860c06e7cc100000001ce00e0e66cb364373e66b8039b8c000070733640001b9f3343fe32380c09c7c660c306723066103f00003ff0fffffffffffffffff8000000000070707f03f81c7f87f00e3e3f0f830000000000003e3c003803239800a060600d0068200601
  | 1, 0 => 0xe00e60039c00000cc066000e70cc7ffff8e631affff9934c9bffff997f03ffff003c7c7c0000001c03c01c01cdc67395fffffffffffffffff000000000001c1ccd966c86e7ccd01c7c7e0306000018f0c7800c798ff1c1c0007c3fffc3801c0fc1c039fffffff8c7e3ffe03f33f8e31e03
  | 1, 1 => 0x38f8fc3e0c0000ffffffc0f8ffff00007180000e0066c800037386680000000e7000000000000039c001ffffe007fe1fffe0000007fffe00e00e6e339c01c1ccd966006e7ccd01c7c7e0006000000f007807c780c000007318d40000c9a64d00000ca07e00007381c1c1fc0cc071fe1fc
  | 1, 2 => 0x38f8fffe0f0000f1ff8fc0f8ff1800007e1ffe00007ff3ff800007ff8039b8ce02070733658301b9f335fffffffffffc7c664d326f2306651ff191cc635000000000000000007fffff19ce57fff8000001ffff8000e3e3fcff380003f7dfbe03e3ff607ffe007fe001fe000fe001ffe00
  | 1, 3 => 0x3ff8003ffc00e00007ff00fff007ffff8000007fff8000001f8c7803fe3f8000003fc70000000ffffc00071f1fffffe0001e3cf1e01f1fe3fffff000000e0e000000038fff007ffff806018ffff8104083ffff810000000000038f8cc9a64de460cca071f1f87f980001e3cf1e01f1fe3
  | 1, 4 => 0xfc007ffffff1f1fffffffc7000ff80000001c000000600300007386000e3e3f0fff00003ff9ffc03e3ffff81fffff39e38399b2cd90dcf99ae00e6fff9cf1c1ccdfe6fc6e7ccdffffc0000007ff00000001ffff8007fc647f1fdf8f8cf9e7cfe460cfbf8e0e078001fffe1c30007e0e01c
  | 1, 5 => 0xe3fe6e33ffa000000000000000007e0737fe0050f8e00fc064380600c0ffe3f0fff38383ff9ffce3ffffe07e00007fe1c1c1fc000071fe1fc03f00000000e0e0000000381800001c00001fe070007f03f01c7f87f38039b8ce72870733019801b9f3303fe32398c6bfffe67f33ffe31e67
  | 1, 6 => 0xfc0ffffffff1f1f01ffffc700f01800007fe007800000fc07e000000c0e00000ff000003f01f8003fc3f1c01cdc67ffe38399b2fff8dcf99afc0ffffc0001f1f01f8000700f01f0073719ce50e0e7fffffe373e7fc0e3e3f0fffc0003c79fff03e3fc7c01cc00738038380000000dcf800
  | 1, 7 => 0xfffff000000fffffffffffffffff800000000007fff8000001ffff803ffffc0f000ffffc006003ffffc01c7fcdc67ff438399b2cd90dcf99afc0e6000000ff1c0000003fe7c00000007fffff80007fffffe07387fff1c1c0c070bfffc304182fc1c031f8e0e0783e7fffe0000007e0e000
  | 1, 8 => 0xfffff000000e0e000000038ff00070073719ce50e0e66c8000373e66b803ff8ce73c707f3659bf1b9ff3407e00007fffc1c1fc0ffff1fe1fce38feff3fce1c1cfdf7ef86ffffdfe07fffffff8f8fffffffe3807fff803838ce72070033659b01b9f335c01cdc6001438380320190c01802
  | 1, 9 => 0xfc0ffffc00f0000000000000000070073701ce40e0e66c3360373e66b8ff9b8cffeb8383f81fc0e3fc3f807e00007fe1c7c7fcdfe6f3fe7fdfffff0000001c1c00000006fff00700730000000e0e66cb364373e6687fc647318d78f8fffffffe460ffe07e00007c01c1c1fc0f0071fe1fc
  | 1, 10 => 0xe00e6e33ffa1c1cff97fc86e7cff00000001ff800007f03f8007387f07fc6473ffff8f8cc9bfffe460cca3fe33ff8c7fc7c667f33ff230667e00e6e339ca1c00cd966006e70cd700737fffff8e0e66cb364373e66bf03ffff003c7c7fffffff1c03ffe001c1c070100001830c1801cf982
  | 1, 11 => 0xfffff000000000000000000f8f000ff8c8e631af0701900c81c0c01900e3e3f3f8f40003cfbe7d03e3fcff81cdff8001fe39fff0007fcf9ff00000e339ca0000cd966c80000cd7ffffffffffff807ffc001f8007fc00003fcff380003f7dfbe00003f7f81fe0000003e3e0000000e01e00
  | 1, 12 => 0x3f00003ff0e0e0f0078038ff0f00ff8c8e7ffaf1f1ff37f9bcff9ff78ff98000003f3f0000000fbff00007ff1f87ff80000000000000000003f00003ff00000fc07e000ff0fc000007e0000000078f3c7807c7f8f8fff8000003f3f0000000fbffc01f8001ff8001fe01fffffffe001ff
  | 1, 13 => 0x3f181c0634e0e03261933818332800000000000f8f80fc07e380780ff03fffffffc7c7fffffff1f9fffe071f00000000001e3cf1e01f1fe3038f81c0604000030618300f8f30fff800000007ff00000001fff800000003ffffffffffffffffffffffe07ffe007ffe01fe00000001ffe00
  | 1, 14 => 0xe00e6e339ca1f1fcdfe6fc7e7fcdfe073f1fce58f8fe6cf3663f3e66bffc03ffffc3ff83ffffc0fffc3fe3fffe398c7fc7fe64d33ff231e651ff191cc635fffffffffffffffff81f80001ff870007f00001c0007f07fc640018c38f8cc80640e460cc807e00007fe1c1c1fffffff1fe1ff
  | 1, 15 => 0x3f00003ff0e000fe066038e70fe0ff8c8e631af1f18000001c8c18000fc6400ffd7838ff81fcde3fcff83fe32398001c7c664d0007230665fffffffffff1f1f01f80fc700f01fff8f8fe31bffff993cc9ff8c1997f001fff000ffc7fffe003fc003fe000000000000001ffffff80001ff
  | 2, 0 => 0x3c1f300000e1870c00000e70073719ce5000000000000738003ffffc00000070700000001b9f001ffffffffffe0001ffffff80001ff00000ffffff0000000000000000070073719ce5000066c3360073e66b8039b8fe7ec70733e79f31b9f33dfffffff8001fffffff0007ffffff
  | 2, 1 => 0xff00000f001f00000fc000f007e07fffe007ff8ffffc07ff807fffffffff0f833ffffc79e3cfffffc7ffffffffc19ffffffff1e7ffffff038f8fc3e0cffffffffffffffffff1c7f7e1f060e0e78f3c7837fff8ffffe3fffff3ff83fffffcfffffffc01cdc673940001830c1801c1982
  | 2, 2 => 0xffffffc3e0c0000000000000000070073719ce50e0066c8000300066bfffffffe72bfffffff9b2ffffffffffffffffffffff9b2cd97ffff9afffffffffff1c1cfdf7ef86ffffdfe0007fffffff807fffffff8007ffffffff0f8300003c79e3c03e3fc607e00007c01c1c1e00f0071fe1e0
  | 2, 3 => 0x1fff9fcfe3de3e3f3ef9f79f8ff3fe0007fe0007fffffffffffffffffffffffffffff3f3fe5ff2fbff3fdfffffc6739400000000000000000fffff000000ff000000003f000007fc7fffff078f8ff8ffc7e3fc7f8fffc03ffffc3fc03ffe000fc003ffff1fdffff9dfe39ffffdf7ffffff
  | 2, 4 => 0x3ff8fc3e0ce0e0f1e78f38ffff1ffffffe1ffe7ffffff3ff9ffffffc0fc0000e7038383301980e3fc33000000007ffe0000000fff8000000fffffffc000ff00fff8003f000fffe00381e0018f8f800c006380000000000000003fffc3861c3fc1c039c7ffdfe7ffdf9f9ffefff7dfffff
  | 2, 5 => 0xffffffffffffffff1e78f3fffff1ffc7c7fff067f807fffc79ffc7ffffffffffffff8383ff9ffce3ffffe07e32000c6a01c60003268030600fffffffc000000000000000000007ffffffffffff8e7fff365ff3e7ffffc67ff18d7ff8fffe64dfc60fffc71fdfe7f9c00000000000000000
  | 2, 6 => 0xffffffffffffffffe07f03fffffe0e380806018f1f18104083c8000100000000000003fc001fff03ffc01fffffffffe1ffffffffe07fffffffff00fffff0000000000000000007e0737ffce57f807ffc001f8007ffffffffffffffc03fffe3cffe3ffffffffc67ff5ffffff2ff97fffffe
  | 2, 7 => 0x3f000000000000000000000000071c7f7f9fe7000078f3c7807c7f8fffc03ff0003ff83ffe000fffc3fffffcdfffff5fff9fffff97fff9fffffff003ff0e0e0fe07f038ff0fe7ffff801ff8000000000000000003fffffffffffff83ffffc0fffc3ffffffffe7f9dfffffbefdf7fffffb
  | 2, 8 => 0x7fffff19ce50e0e66cb364373e66bfffffffffffffffffe000fffffffc7fcdc67395f9f99b2cd97dff99a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6fffa6d7ff0c5c5faa7d533fcffba0491000840141422011006738222492564a94bfffffffffff014a800da490da94a1da01fd40007e52bffff6ddffef7fffffffffffff7bfffb3cfd24084036b6aa51528ffffaad0248884e700a0a3301980339c331fffffffffff252556bab5c108154
  | 0, 1 => 0x5493b39b9c52b2bcc6e634de73cc93c7c341c0022a2e8534289fc7e8c7d8647318d70f0cc9a64dc460cca97e444affe1d1d1fc0fe079fe1fc278f8e838084545d1a68d13f8fd1f04f32008401e1e2241120773e22ad03776a003c5c5c07e03f0c03c07fa491ff94a1fe01fff0007e52bff
  | 0, 2 => 0xe09e6e339ca3c3ccd966c8ee7ccd25f9112bff854547703b81673877382589004200f0a11208803b9d1144f1f09020008a8aa1450a27f1ea302db70035af00ff0007ffc0d6a007edf77ffded7f9e7fff365ff7efffffffd204203fffd528a94ffffd564f1f1f87c188a8be3cf1e27f1fe3
  | 0, 3 => 0xfffffffffffbebeefdf7eeee7cef704f3200840080800000000420003f4921b52943fc03fa8000fca57fe97e44002101d1d0a8054079fe0a81f619bfef7fc3c3bb7ddbf1183baa5f9112bff874747f03f81e7f87f3ffffd2042024a480000008210000dfff4902101dbdaa9454a7fffeab
  | 0, 4 => 0xe79fe4810807d7d54a2a51ffff55b04f1709ce4161666c3360773e66a61816dfbdfe4a4aad756b80002a84f1f1d070108a8ba34d1a27f1fa3f49ff4810803f3f44a2250fe7f458000000000036b6aa51528fbdfaad2fc8895ffc20202a8154082102a9c13cc802100707088044019ce088
  | 0, 5 => 0xf49ffda908f3f3f45fa2fcfe7f45b7ffd36bff876f6ff53fa9ffffffffffffffffffebebfd7febf3fc3f9d7fcccaffe1f9f9fd0fe87dff9fe4bf22255ad0e8e8fe02a03cff0fe24d9112bde874147f03301e7787f1bffe9204203b7b5528a94ffffd5697e444affe18181f40fa061f81f4
  | 0, 6 => 0xfdb6afffbd0ff28fffe603fef5ffa5f9112bff854547703b8167387707d866aca52b0f0e64d326c460e624f1f0d87c008a8be14f0a27f1fe30b600256f70c0c0ba05d030180ba704f36108451e1e22c9164773e2292fc8a4a423fa3a1556aabf3fc151c13cdc67394a2a33269932338731
  | 0, 7 => 0x4bf22257ff08585aaa5552384fab93c7c361f0022a2f853c289fc7f8d26c88956b43a0a3f80880f3bc3f97edbbffdeffafaf77fbbfe631f77b40ddda800f7a7a555aaadc7b05455b6263231d6a6a19c8ce590c61999e7e9a4e701b5b7729b947ffff77d7fcdcefff5f9f9ff2ff97dff9fe
  | 0, 8 => 0x409222139c000008804400084088000005bf7bfb6b6ffffffefbdfffdbffe92042031715428a14cff3d463ec32398c6b5d5ccd966cdcc78ceb40dd6d6f701717aaa5550300fabb04f120084016162241120773e22afdb777b18ff5f5ccfe67fcc63ccfc13cdc6739420211228910108110
  | 0, 9 => 0xf49fffbb9cf3f3fcdfe6fcfe7fcdcc302816019c949010c0870000012d03776a003c585807603b0803004000016fdefe000156bab58000154278f8ffff7f4545fbffdfd3f8ffbec38381e0f9dd5d070c3876038073f4923ff2943fc03ffe000fca57ffc13cca9ad6a7878cd966c9dcf8ce
  | 0, 10 => 0xe09e66139c03c3ccc86640ee7ccd20491519ce51414668b3446738662492564a94bfffffffffff014a800da491fa94a1da01ffc0007e52bffe09e6f7ffff3c3cefdf7ecee7cef13c7c7e0d0022a2f8f14289fc7f8f8279b8ce728f0f33659b23b9f335681bbb5001eaeae23f11fa631e23
  | 0, 11 => 0x1f6081cc630c3c03269903118132b3cfd7e9fe636b6fef3f78fffffeffffff6a423ffffd57eabfffffd57ffffffffffffffffffffffffffffe09e6e339ca3c3ccd966c8ee7ccd7ffffa40840494900000010420001bffebf0fa331717c79e3ccff3fc681244423180505198044019ce198
  | 0, 12 => 0xb600044630c0c032019030180327ffffffffffdf5f77efbf7773e77bf6fbbffef6a4842ad712282102a8cf3f5f87d18dadbebcf5e3ffffebb40ddda800f7f7f55faafdf7bf55b7ffd7ebffe76f6fff3ff9ffffffc7d8642000030f0c408204c460c42dfff5fafff98b8bf7cfbe67f9ff7
  | 0, 13 => 0xfd248ffca5fff00fff80aff295fffffffffffffdd5d77afbd7673877361c1c000202eae8100080b01c01097e444affe1d1d1fc0fe079fe1fcfffff6d7ff0fffffea7f53fffffffffffffffffebebfdffeff9fe7fdf8279b8ce728e0e33459a2339c331ffffed27381ffffb94dca7ffffbb
  | 0, 14 => 0xf49ffeb39ca3f3fcdb66d8fe7fcd8c300dbf7bfc14155aead700005512fc8adfffffa3a3fd7febf3fc3f8000004adee00001540aa00000154900050280033a3a041820cc030047fffffffffffd7d7faffd7e7f87f38258b8ce700f0a33659803b9d335fffffd67395ffffbb6ddb7ffffbb
  | 0, 15 => 0xe09e6e038883c3cc5862c0ee7cc520491109ce016166643320773e66b8279b8c6300f0f33648903b9f3343ec32380c09878660c30662306614bf22257ff0ededfea7f53ffffff8000000000034342a01500e3d82a09e3e3f0f8311517c79e3c4fe3fc62803231000a060600d0068200601
  | 1, 0 => 0xe09e66139c03838cc06600ce70cc7ffffae6b5affffbb75dbbffffbbed03776a003c5c5c07e03f0c03c07c13cdc67394fafbbb6ddb3ffffbb000000000002c2c4482240e63c451386c6e030622a298f0c7898c798f61c1c0507c2eae83801c0b01c0396c9bbb5085e2fae03f33f8621e03
  | 1, 1 => 0x278f8fc3e0c4545f1e78f13f8ff1f04b1718c601e1466c9100773a6690248884e700a0a3301980339c331ffffedaffe1fffffd4fea7ffffffe09e6e339c03c3ccd96640ee7ccd13c7c6c080622a2a8f14789fc7a8c000005318d40000892449000008897e444af7a1d1d1fc0dc079fe1fc
  | 1, 2 => 0x278f8febe0f4545f1ff8fd3f8ff1800005ab7be000055a2ad000005538279b8ce320f0f33658b03b9f335fffffffffffa7a776fbb7e3387751f6191cc635828222491260000227fffff59ce57fffeedb76dffffeec9e3e3fcfd391517e7df3e4fe3fe605b6e006b4001fe000fea01ad400
  | 1, 3 => 0x2db20035ac00ed0007ff00d6a005fb6ea400006beb885042998c788ffeff9204203fdf5528a94ffffd564f1f1fffefe8a8bf7ffbfa7f1ff7fffff481080ffff54a2a53ffff55fffffa46858ffffab555abffffabc0000000000105044082044460c42cf3f5fa7f988a8bf3cf9e27f9ff3
  | 1, 4 => 0x90005b7ef7f1212ab5d5ac0000aa20491101c401414620310067386209e3e3f5fdf11517ef9f7c4fe3fefe93fff7739e7c7d9bbcdd9dcf99ae09e6f3b9cf3c3ccdde6ecee7ccd7fffd2408407ff6aa51529ffffaac7d8647f1ddf0f0ce9e74fc460cebb0e0e0781a175741c3040580e01c
  | 1, 5 => 0xebfe6e77ffa9090ab1558a0840aa5a0666d40050b8a00fc064180680dbffebf5fff3b7b7ff9ffcffffffe97e444affe1d1d1fc0fe079fe1fc0b600000000c0c0100080301801025d9112bfe874347f03f01e7f87f38279b8ce728f0f33659b23b9f3343ec32398c6b8f8e65d32ee631e67
  | 1, 6 => 0xb40dddaa52f171701fd5fc300f0180000494007800000ac05600000010e48894ff01a1a3f01f8073fc3f1c13cdc67bde78799b2efd9dcf99ab40ddda8000171701f8050300f01f04f3719ce51e1e66cb364773e6689e3e3f0fcbd1517c79f7f4fe3fc7c13ccc273807879990cc81dcf99a
  | 1, 7 => 0xfffff481080ffff54a2a53ffff558000000000036b6aa51528fbdfaafffffd2a420ffffd52ea97ffffd57d7fcdcefff57979df2ef95dcf9defdbee481080ff3c54a2243fefd55a04915bffff941477afbd6673877361c1c0c070aeae8304182b01c031b0e0e0783e775741c30e1d80e01c
  | 1, 8 => 0xfffff481080fafa5402a03cff054704f3719ce51e1e66cb364773e66b827df8ce73cf0ff3659bf3b9fb3497e444affffd1d1fc0ff5f9fe1fce79feff3fce7d7dfdf7ef9fffffdda06efff7bf8b8bd5feafe1807d5f8278b8ce720f0b33659b03b9f3354018984001428280320190401802
  | 1, 9 => 0xb40ddda800f121201580ac000000704f3709ce41e1e66c3360773e66baff9b9dffebe3e3fc5fe2f3fc3f897e444affe1d3d3fc4fe27bfe7fdfffff481080ffff54a2a53ffff55f04f32008401e1e2241120773e2287d8647318d70f0cc9a64dc460cca97e444afda1d1d1fc0f4079fe1fc
  | 1, 10 => 0xe09e6e77ffa3c3cef977c8ee7cef2049112bff814147703b8067387707d864739cff0f0cc9b76fc460cca3ec333d8c7f878666f337e230665e09e6e339ca3c38cd96688ee74cd704f37bffff9e1e77efbf6773e77ad03776a003c5c5c07e03f0c03c06c13c5c0711058598b0c581dcf98a
  | 1, 11 => 0xfffff481080d7d750a28533fcf518fb0c8e631ae1611924c9380c01909e3e3f3f8f51517cfbe7d4fe3fcffb7ddffb5a1fe79fff4487fdfbff00000a3294a000089144880000887ffffffffffffc97ffead7fd6affc00002dcbd380002a5552a00002a1681ba9000002e2e01400a0601e03
  | 1, 12 => 0x4bf22257ff0e8e8fe07f03cff0fe2ff9d9efffaf5f5ff37f9beff9ff7aff99004203f3f1520a90fbff154dfff5fafff90101568ab441081544bf22257ff0e8e8fe07f03cff0fe128247e050022a2f8f14289bc7f8fbfff9204203f7f5528a94ffffd57fa491ff94a1fe01fff0007e52bff
  | 1, 13 => 0xf6181c4634c1c132619331183328000000000002828050028180780fd27fffffffcfcffbffdff3f9ffbe4f1f09020008a8aa1450a27f1ea3278f85c1604454570e38713f8f71fffb52408407ff42a51501fffaaac00002dfbdfdb5b7ffffff7defffe05b6e006b5e01fe000fff81ad400
  | 1, 14 => 0xe09e6e339ca3d3dcdb66d8fe7fcdf84f3f1dce59f1f66cf366773e66bffdabffffc3ffa3ffffc0fffd7fe3ed3a398c7f87ae64d33fe2316651f6191cc635efef76ebb77f7bf77a5f9112bff874407f02a81e5687f07d8643118c30f0cc88644c460cca97e444affe1d1d1fc0fe079fe1fc
  | 1, 15 => 0x4bf22257ff0e8a8fe07703cef0fe0fb0c8e631ae1e19934c9b88c19952fccc95ffd7a3aff81fcdf3fcbf83ec32398421878664d1026230665fffffffffff9797abfd5fe384fabcfb0e8f631be9e9993cc9f88c1997f4937ff294ffc4bffe003fca57fe0000000000000000000000000000
  | 2, 0 => 0x3c17300000a1850c00000a704f3719ce51c1c668b3446738663ffffd204202faf9120890bb9f115fffffffffff252556bab5c10815400000b7ef7f0000ab5d5ac0000aa704f3719ce51e1e66cb364773e66b8279b8fe7ecf0f33e79f33b9f33dfffffffb5a1fffffff54a7ffffff
  | 2, 1 => 0x9500000f001700000fc000a007e96effe52fff8bfffc07ff94ffffffffff0fa33ffffd79ebcfffffd7ffffffffdb9ffffffff5e7ffffff278f8fc3e0c6d6df5e7af1ffbff5f3cff7e1f463ebefaf3d78fffffaffffebfffff3ffb7fffffcfffffffc13cdc673942829932c9905c9992
  | 2, 2 => 0xffffffc3e8c9292a1450a20840a0704f3719ce51e0866ca244752a66bfffffffef6bfffffffbb6ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe9247ff7bfff807ffead7f94afffffffff0fa335f5fc79e3ccff3fc697e44487d01d1d1e80f4079fe1e8
  | 2, 3 => 0x3fef9fcfe3dc7c7f3ef9f73f8ff3fe9247fe5287fb6fffd529fbdffffffffffffffffbfbff7ffbfbff3fdfffffd6739525251228914108110fffff481080ff9254a0003fad555dbc7eff5f07ababf8ffc7e9fc7f8fffdabffffc3fe03fff540feb57ffff7fdffffbdfefbffffdf7ffffff
  | 2, 4 => 0x6fffafc3e8cededf5e7af3fffff5ffffffebffe7ffffff3ff9ffffffd2fc8884e703a3a3701b80f3fc37000000004a5e0000000ab58000000fffffffdad0ff92fff8003fad5ffc80028140018909000c006000000000000000000a0a0100080300c011dfffdfefffdfbfbffefff7ffffff
  | 2, 5 => 0xffffffffffffffffffffffffffffffd7c7fff2e7fa2ffffc79ffcfffffffffffffffffffffffffffffffe0482200084a01860003268020400fffffffdad09292ab580020840aa7ffffffffffffdf7fffbf7ff7effffd967ff39d7ff0fffe64dfce5fffcf3fdfe7f9c202152aa950108150
  | 2, 6 => 0xffffffffffffffffffffffffffff8c300806018c141010408300000100000000000001b4000a94014a801fffffffffe1ffffffffea7fffffffff6afffff09280ab5d5020840aa7edf77ffded7f887ffe245fd6affffffffffffffff5fffff7ffff7ffffffffdefff5ffffff6ffb7ffffff
  | 2, 7 => 0x4bf220010808080000000208400073cff7f9fe72aaafcfbe7c9fe7fcfffdabff6b43ffa3ffea80fffd7fffffddfffff5fff9fffff97fffbfffffff6d7ff0fafafe07f03cff0fe7ffffb6bff849495502a810420553fffffffffffffebffffebfffd7ffffffffe7f9dfffffbefdf7fffffb
  | 2, 8 => 0x7fffff59ce55f5f66cb365773e66bffffffffffffffffffffffffffffd7fcdc67395f9f9bb2dd97dff9ba
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 323 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 323 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 323 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 323 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 60
  | 7 => 437
  | 8 => 490
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe4a1aef054266fea
  | 6, 0 => 0xede4d075ec1c8518e520edb4e451d096e3d21c8be1f3f8b1df1f1ac5ceac8b67cc64c6cac755bbecc469f106bc230078b55aab0dadf58eb9adf19100acf73c85aaf7b49faab85cb7a84d7033a515b296a296240fa0bc83df9e731fde9a4de649890e09fe8880aca488412aec8647d490828e96dc792f912b78cef915727b8fd27154b3706be3239f5ca3be805c3138f658c51c39561d88854d21f2fd4c9e28434733439045934dcb44a3527f42befc8f3db8981a35a915c735940c86316da8762f9a27a92e2ef0322c2dda752b3116182943a73724dc511d221c36c51dfe6e9617d72e3717d2312d03b1b2dc03aa6b8f
  | 7, 0 => 0x1ec5cdd51d9eec041cbc460c1c70dd7c1c1b4f211bf30c731bcad3701baa89ce1aef50f819a8d3dc19a37236195f3bea1925f70c19011df918f726151813dd12175e0d3117219a4d16e0cb6b16d9da46166030cc165ad6cc14f1262514351d661403919013db80c4131c538f12c994d312c267c912ba189012373fbc120d0f3e1101aadf10fc50510f9e0ce50f0a59680d1898a10c51f0e90c3bfefa0c33e2950bb16cc909568153093f0f0e0891d3ec088a59470854b334079ebdd607950f8f06702c4b060a6a3f05f64e7405566afd053151330392df6f037143a702f837d302d6b59702869e590285c8da01ed0a5801c1d4af01adefc000c27d4b00774d64
  | 7, 1 => 0x48471d16471b1eed463a581f46163cbf45ec0c4144b8bfaf438a343e428bfec13f0ca2f23f0028873ed3e4373e9706b43df1af803de036ca3da1925e3cf292863c7aba583c1464d73bdd40a63a1b4a3b3a12801f3945b0c3394086793878e26b38548d8338095fd833809181332c4b1d32dee432328181fc327dfa05327d376f321e405131b8a78d30c1874830166e862fdd181c2f64298d2f45eb3b2f2ce4cc2ea2529b2df7d7e62d9f33e42cc663a72c9534402c6d3bcb2c5edd722be875e42aff625129d8b8d128e73446278b7ca525302d0b24b2ba81249ed592243b38fc2304fb0d227764612211e9c121f97daf2086e9f02014f6c6200418631ee4a5a6
  | 7, 2 => 0x6cf2dada6c91e0be6c3342826bdcb7e06b7413c26b71051d6af397156a5d6d8d6a0c04bf69d17f0b6931d89668c173d966c92d0465f834e6659d2edb64e7d4c564e4a61b64b2fce363e0daa362feb19d614187b8610e0eaf5fe378585f8fb3395ea905645e542e935dfc1d035ca815a85c6f7e7f5c51bbdd5bc1c96e5a5679105a3f1ea559f7832757b1f5d2578501455756bf36572a3662571c0e9655e5f96d55d15a34550f262354dbdb8654a55c0b54663b8f53b74a9a51a930b25149e0dc50163bdf4fee32ef4daf51624dabed604d5d4d194d5c74de4cafc42b4c9f72924c24f2014baf72cc4afd03094af7ca634abd171449632c6448e36a4a48d1af47
  | 7, 3 => 0x94c06ab993646bf09302f64c92cbdb9a92584caa913b0c589113a2ba90a7af9c8ff1716e8fdbb7558eb24bdd8e4a8ecf8e112fb38da15e9c8d51fa1a8cd699228c5688328beace428b7973b78ac96ee1899abba3888e14ad87e64047875bae16872c744a87127ff1862fafed858fcc76848e986f83b5fb2482bfffd282295fee8159c9f0808e49ac800e90317e1a41d17e09bf007e0913087ddf8e827d475ee27d2b15527c4bf31e7bc7bc8f7b4e07a07a804b1679a807f8798842d377cd98d3779641dd776d562d76d780d6768856e275b65fd372b2e13a72962d19725cb80172395a88722f1a6071f0a60171a14ffc719d52437199e6aa6eb3f09e6d25bd34
  | 7, 4 => 0xb78e6097b777c4cfb6595b28b5a174f8b4098ec8b398956eb3839ff3b2b75b7eb2754e97b1c24a7fb17be717b11c225aaf95b2a8af476e04af2ac814aedbb414ae1cc239adc0bf04acd84cc7aca69d44ac9d4b7eac5bd2c7ac21d75daaa6637baa69b3e6aa5056b2aa1d5a1ca92095bfa5b70c88a5131d6fa4a9a228a401d783a378b4b9a33e5c86a2f4d02da2afe7d0a232df28a1d88848a1bba7cca13bc272a11191f4a0d8e4b19e9ddfd89e1a3caa9dbd96649d56dcac9cbee8b19c54b09a9c16ef6f9b3747c49ab5ef7f9a5a1d339a4de64998d142879886f9ef9813b1fd980a52c197976eaa979656a296f2cc389699924595ac903995a3c70c953208b3
  | 7, 5 => 0xd83290d5d76397dbd74b9fccd7244ef1d70b250fd63ff00fd633f60ad61f5ae6d60abbadd4faffb6d4a27a0dd46bfa92d42cda16d40d082cd3fe8630d3e96be5d1b12bfdd1834255d14c61b5d1172375d107ce69d04f9d58d02833bacfd87c68ce7fff8fce5dcd96cded8847cd97494dcd88a925cd679067cd3d5fe9cb761153cb312bdccaf6788dcae30c34cac3a190c9af3318c8807e8fc8395986c75d741fc7560acdc6e1bd74c5c6048cc5321e52c506b13dc44bc600c37c0453c2c5603ac1ef4465c18604b2c11c134cc0b3ed53c047c27ebf46046bbe57f228bddaf3d7bda6d551bbc864ccbace1b3bb9e1e8c2b979e7f2b89cd3d3b87582eab7a1f54d
  | 7, 6 => 0xffd52eb8fe427481fccf5712fc29c4fafb3c0fc5fab9ac8ff8aa079bf86e9ce7f78a13eaf75ce064f746a627f54c801ef522f740f3e928d1f22a077af1dab175f1d34823f0af8180f0a61e59edb1d2a7eda63b9ded853575ec1a5c24ebe9a055ebbf6fd7ebaa6696eba35667eba172a9eb31f22aea86bbdde9d2a346e96b3a0fe8881260e79dce45e776ca17e76e486de7028e7de563cd62e4cb9d88e44dda14e37f4679e2443485e1477028e084a31fe01c9ac7defaa3caddd6be4adda7b50cdc185a64dbef145fdaf1cd85da78801ed9ec8cf9
  | 8, 0 => 0x2a23fcd82a134ad929d9da5e29c14690292cd5a028e43b1e27de871227b71d742603f20d254a64ef24adcced24582c842406283b23d66c012337f35b22643afd216a7a5e20fe59dd209f67771fa9e4991f233dd11f1de2f31e7a9e281dedaf2f1d6cc1251c4f9d401a69146e1a5449f419056fde18d98dac168f19c1165c071915c9f8f413e03d4013741cbf12afea6011f56dd8102bbd8d100ddd37100673930fd78a7a0f3fa5900dd52f760dcb36fc0b2a663c0b0609310a944c7d0a39349c09cffd8209b19a35090539cd0833f08107d6e69c068a02260674480d05576b5804d926380449746d03c5ab720373a729029f3d0300e490f200af7f790028e6e6
  | 8, 1 => 0x4f47666b4f18fda44ef8d9b44d4d1ae64d1f0d0a4d0926484b7de2204ad6c4c9479eb2bf4732c7a14719203d46a00c7e46710d20454ab35b4518904743ef3faf43007ac4429c681a4273a13c4210a9cf42012852416b83fa4127055140bb7374404bf1993fa2db913f4c73e93d5b38783d4653de3d421e443cecc7523c82caf53c73fa773c5a87423c5548163c1a0eb13b833cf43ad1ad2e39def1f93958a0f338e1339038d659e237839df336b8da2f36a4a3bc36703f89366502913517af4532624d2e3209bee431f62cad2efd20052ee480802ecb0af82e4d59812de250752dc2dfc42d8fa4172d85324f2c54b4db2c15bd4a2be090c12b6edaf12ae4618f
  | 8, 2 => 0x6905f1de689a8b93687be4eb65a9e554658d4dec6589e6d0653f8376650d018564551b28640b0b2163e0daa36388f31c62e4a824629d57ab623d59bb619d587e615fcb7161437d3a611f4c9560de9ed7608c27d860800df65f23f9495f09e6af5f0070025efc72495ec4e5225e9179445e6fdd7c5dd1ec855d85382e5d2251fb5d220a4f5cd9d4965ccd19515c83f2055bd6234d5bc117205b75e7395b642e405b104e755ab1743c5a85d80d5a659f515968daf458afec95586cdc5d5843cc145790b90a5709eed657071c3856f6dacc55ca6f1f54faa4b654e7127f547a381d536d36bc53064a7252f4ce4052d9dbb352c743405288adbf4fd860234fb65641
  | 8, 3 => 0x7fc58d287fb76cb07f3218677eb1fcf27e66cd0b7e29b6107d7af2fe7c5139427c29ac4f7c112c327bf5a68f7be224367b34b1e67b0689127a73dcc57a72d59579eac4a479925e63796de2c778bbf1df789c2ad677cb535677a9b5ef775fe21d7718055977039448769239d875835276757c98e975799391744b2fc6742490e173f5bfea73f2d574739aba4d737e3fee72973ea371df6540716e180b71246430709f29e0709007b3706ee5426ffb47d66ff842d26fefbffa6fe72bac6fdeeb236f9042026efb5b9c6ecdba586ecbe70b6e9f6f316def1a866ddf9bf86d7021b16ce1db266ccba2d86bdfc9916b6945db6a9ca6ba6a08f33d69a020e96990f250
  | 8, 4 => 0xa22ad984a1f93924a1b7ccb9a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209ea809f79db428559d99e6009c2db8489b2729919af4a6149ac5a49b9aa275e79a6434249a24df759a1ae87b98a02c33980b9786973ed5bb971b78fa971576b396d0746a96bfd52d95beaa3692e93b1e92e0a5cc92b76c1d92251e76916cbbed90f3b9b090bff9e990bdf752904481bd903fd50c8dbb17a38d8d8c8c8d7050208d217f1f8cf9d90f8cbc55858ca08ee28af104c3896c6154887fc317878f7c008679d8ee85d2e5c48552cf17848e7339847d64f5847427a684554d61838f11738335bccb81a96b4a81825f168166b81280f8674380761e00805cdfa1
  | 8, 5 => 0xc74fc98cc6ff1725c5b466f5c520b378c4fea445c4c3a943c401c7bcc2838668c24a4dcbc1c7c6d9c0b1d38bbea0b357be46a967be447e4cbe3cff8dbcb2b5c1bca76cc7bc61b383bc493651bc1bf5eebb73ec4ebaf6b536bac7e909b9a9397fb917cd8fb91526ddb8c5c946b89cf869b7bcff6cb6c6f64cb6b87180b6a9a102b68da774b6074455b4bc9425b428e0a8b36f1e86b359fd8cb2b08fa7b1835a13b0ba412eaec60e88adb40031ada8e087ac905a35aba72f48ab24231eaaab0016aa8f5ebaa9dcb0daa9663719a9167427a8b166afa8adeb37a87d0737a85be6eea7b45779a7a52599a7325707a69ea38aa6132c8fa595d4a4a583c668a4219285
  | 8, 6 => 0xeb6e52dfeb693e5beada512aea5ac554e9b0e5b2e98d012ee90c618ae815afe5e7b46f4be7919837e7484ecae6c5ad87e646e807e5e6e061e5b3348ae5439b84e4f1973be4ee52bee48b24f7e39c45fae2699555e0ad28e6e052c65fe02ff8c6dff6d8e6df752a01df39d17bdf333469deea97d0ded08536de2301cdddbe99a7dd5b6bc8dcdb46dbdcae7700db9cc1d4db22e5a3da3bba91d92f797bd8a178c2d8a058a1d85ec19bd7575791d74a8cf3d744e4e4d7202886d5a17579d4e71ac7d300a4b9d2ef6187d2cc32a8d12c9509cf7e006acf3c511ccf2bfc21cd94c6eecd087d4bccf7257bcbf8a2e1cb9ed109cb4cccc0c85c2247c8056c20c78ef939
  | 8, 7 => 0xff4ee851fe1aa226fdf36a02fdcbb131fdae81a5fcfd74c7fc959272fc53be82fbd7cab9faea3f8cfad91c3efa8ae9a3fa3b72c5fa15893bf9a74440f9305a69f7705476f65a6128f589f083f54c801ef52ca743f50052a3f4ea3e47f43ab31cf3f7ad9df3b5d1abf3481209f2d80fa1f2cdd8a2f27bd459f1585dc2f11ca230f0ca0198f031a44bf023cf4befced22eefbf048eef56e089ee287bffed4cb68ced407379ec02065c
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fcd087d4bc56e85b2c2f82f95b2f317fab0f7c4aeaa83b7faaa1797797be7163e7b9511f563e0daa3475dbbe83f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352eaf124019d9378515d5932112859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1b82c900600dc16480300
  | 6, 0 => 0x6e0b240180000c8310800006c08040200028c02010010260100c1100058c08006218040000600c4201001b020100c0104038c08000d18040384401013020002c60100c7059200c0b008221060400018c02010018060900800c4300802080d20060400028c02010010860100c7059200c08006218040104029003020030062100c7059200c0b006219060000210c4201001906210000059200802382c9006040030016201
  | 6, 1 => 0x18005100c1100058c0b008221060400310c82000030062100c0104038c0800208104011c16480302c220080981000c001880700822106050440115302820348018147059200c0a382c9006040036040201820148018100015020800002c9004011c164803020003460100800d8100804000d180402003000e201c62288a981000c0310800006002c40200018c0201
  | 7, 0 => 0x1000b10100180310804008020840400310c02000012840101000120288080000188200004000e202002080910100000300404002c900404000000e1000020880101000064008080000180202000480a202000000308000000008404008201440400164122020000040080000c430080000001802020000000000000000508000104400808000000000200068c020100000600808000000000c000018020200310c0200
  | 7, 1 => 0x4008000000300404000000c202000004010100024011010008003880800000000000016480202002080110100094200800000000c20200000081000020880101000000284000060182402000188020200032091010010445480800001802020000000001000140110100000038404000018020200000c0101000002008180180454808004a1004040046085202000144010000000300400000001c202000480a202
  | 7, 2 => 0x1884010000080058808000002c2000000000001000000000080098008808000019020000000061000002403101000000084040000100200000280e202002288a9010011810480800000000000006880202000000000000000000004000500c40400009152020000000000800003004040000000006004600620200032051010000003840400c020a4040040016202000000000000000058400000000000400000c0101
  | 7, 3 => 0x240b10100104058808002c90040000000c41010000062080800003004040000100200000281620200300649010000000000c000001c20200000c01000001c8a901000020188080080202404004100e202000002008080000018404000000000000401042020000c8a9010000010040400822104040016412202000006008080000300404008c10a404002508020200000000008001203880800c422a4040000002101
  | 7, 4 => 0x3008a901001044208080000180202000081620200000000008005904880800001802020042508202000244010100006200800000a82840400410802020030084901001150588080000180202001649420200014401010000030040000822004040020081202002008210100002038808000001c2020006880202000144010100019028808008c004404006010d20200300429010000020040000000142020000016100
  | 7, 5 => 0x310404000008020200620c120200300429010001a4008080000004202000000e1000000c0b10100000310400000c82440400164802020020009101001144548080082200404000000210100000070800000000840000000000040000000001001008a9010000a400808000301c40400000c0101000000b0808000020040000001082020000000000000000000180180254808000002c2020000000003
  | 7, 6 => 0x508080104400808004010240400000c0100000002008080094254808000008020200000000030000060080801044008080000000000000000a101003008410100000000000000b01c404003000e2010000c401010000000000c0040102400000488020200000000010000031040400001802020000008100002008a9010000020040000c421a4040016480202000b24010100098054808004002c4000000000001
  | 7, 7 => 0x2088010100000320400008c10a4040002915202000b24010100080058808000002c202004100220200000050808000030040400001002060000080100000000000000000038400004a1004040000000001000006008080104048808000018020200000c01000003440100000064008080000014200000480a2020000062080000800388080082014404001641220200000000008000000000400822004040046041202
  | 7, 8 => 0x7080800190288080000180202003000a201002000b1010018041480800000000040000002101000140110100000000004000008020200000c41010000003080800003104000000100200000480220200000200808018042080800820044040000008100000006008080000300404000922a4040000000001002000710100019048808000000420000310c8200000140110100000020400000018820200000c0101
  | 7, 9 => 0xa038808000018820200000c0101003188a90100006038808000710040000621152020000000001000003204000000004202004100e202000006008080000300404004c004404000480620200000000018000000840000822004040046041202000000708000114454808000d1004040000040101001886010000184454808000000c2000002806202000000b0808000032040000000802020046006202
  | 7, 10 => 0x3008690100180214808004a100404004600220200208801010001205880800001802020016480202001300a901001040588080000100200000000000200000400800000031040400822004040002816202000000508000002038808000000000200000c0101000000308000180324808000901c4040040101202000040310100000000008000002c200004010420200208841010000a038808006002c402000000a101
  | 7, 11 => 0x3006410000059048808000102c4040000000001002088010100000300404000000c2020042508202000244010100000300404000a828404004108020200300849010000603880800822004040000000001000006008000059250808000010020000000c010100000620808000a200808000000c202000000000100000000008010440080800001902000000040101000000508000000058404000102c404000640a202
  | 7, 12 => 0x1801884548080000180202000290020200034801010018830480800822004040000040101000000708080006058808000c824404001648020200180621000000020040000001802020040012202002088010100000018404006218040000000c410000000600800000a40080800001802020000016101000006008080000300404000002c202006009520200000070808000010040400c022a4040000016100
  | 7, 13 => 0x20081202001284a901001802548080000180202002000e202003008410100000320400000018020000018c02010000c401010000030040400000000020041080202000000108000188434808002c9004040026015202000000108000000000004000b01c404000000e101
  | 8, 0 => 0x180000058408000002c2020000006102000000000080000038408000021020400000c51020000020881000000000040000000002000000000100000208810000004840800000000020000002101000002008080000000008000000000400000000010000082081000000284040000180202000008010000000000008000000000400002002040000100102000000108100000000000000000c2040000002102
  | 8, 1 => 0x8a081000000484080000080202000001210200000408810000000000000001002040000000001000000b081000000084080000208204000000a102000000508100000000004000000000200000d5102000004008100000100404000001420200000151020000000000000000000080000208204000000a10200000000000000005840400002122040000016102000000708100000404408000001c2040000000002
  | 8, 2 => 0x4a08100000000004000010020400000000000000000000800003004040000100204000000000000000010808000040040800001822040000002102000008008100000250408000002c202000000210200000800810000041040800001802020000104102000000108100000058408000000420200000161020000000000800000000000000000002000001610200000000008000045040800000000000000105102
  | 8, 3 => 0x50808000030040400001aa2040000100102000000708100000320400000001c2040000100102000000308100000000004000000c202000010410200000000008000003840800000000020000040101000000000000000310400000000420400000c5102000000908100000018408000000000200000c91020000000000800004544080000188200000000000300000000008000003840800000000020000000000
  | 8, 4 => 0xb08100000000008000001c2040000094102000004a8810000000000400001882000000006101000000b08100000000000000000000200000000000000005081000000484080000004204000000e101000008a88100000008408000000000200000000000000000000800000184080000180202000000000000000000000000000840000000142040000000000000004288100000018404000012a2040000002100
  | 8, 5 => 0x100000200408000000000400000000000000003080000000000000000000000000001610100000000008000000000400000000040000104102000000b08100000000004000000c2000000000002000000000000000058408000001c2020000105102000000a08100000300400000002420400000c9102000004008100000200408000020220400000c410000000000008000000000000002082040000000001
  | 8, 6 => 0x800000084080000024204000008510200000200808000000000400000042020000012102000000308100000000000000010020400000000020000080081000000000040000028204000000000200000840810000000840000001002040000000002000000b081000000084080000014204000000e10200000000000000000000c0000004200000000a102000008208100000310400000001c2000000006102
  | 8, 7 => 0x8008100000200408000002c200000000000100000030800000000000000000000020000002101000004008100000154408000000000400000161000000007080800000084080000000000000000210000000608810000040040800000142040000000002000000b08080000200400000021a2040000000000000002a881000002044080000000002000000000000000050810000001840400000000020000104102
  | 8, 8 => 0x70810000045440800001002040000000001000000b0810000031440800000000020000006102000000000100000400408000000c200000008010000000000010000010440800001002000000016100000000a881000000184080000188202000000210200000010810000000000c0000200204000000e10200000600808000005840800000000000000006100000008008100000038404000000c2040000000002
  | 8, 9 => 0x6a881000000284080000200204000000a10200000000000000005840800000242040000000001000000a8810000000000400001802000000016101000000000080000058400000001c204000010810200000848810000030040000000142040000016102000008088100000058400000002c204000010d1020000003081000000000000000000000000000000000000000008000000000400000142020000000000
  | 8, 10 => 0x60080000001004040000100204000008010000000090810000000000000000000020000000002000000b08100000000008000001420400000801020000005081000004504080000080202000010510200000000010000003840400001022040000012102000004008000000410408000002c2020000104102000000908100000200408000002c204000001610000000090810000020040000000042040000006101
  | 8, 11 => 0x100000300404000020020400000c0100000000000080000454408000001c2000000002102000000508100000048408000001c200000010010200000050800000020040800000000000000080100000000000100000000000000000000400000c0101000000000000000028400000000000000000c01000000001081000000000000000004204000010010200000608810000000000800000000000000094102
  | 8, 12 => 0xb08100000038400000000c202000009510200000050808000002840000000142040000000000000000000000000000004000022a20400001041020000042881000000284000000000002000000000000000428810000000840000000000020000000001000000708100000400408000001c2040000000001000000308100000300404000000000200000061020000003081000002004080000024204000000a102
  | 8, 13 => 0x70800000000000400000000020000000002000000000180000038408000000000000000801020000001081000000184040000004202000008010200000050810000000000400000142000000016102000000b0810000004840800000142000000000000000000708080000104408000002820400000000000000007080000000000000000100204000000a10200000090810000032440800000000040000104102
  | 8, 14 => 0x80000000004000000c2040000000001000000508100000000000000021a2040000000000000000908100000000004000002a204000000000100000090810000025040800000042040000000001000000000080000424408000010020400000801020000000001000000000040000000002000010010200000010808000002840800002082040000108102000000108100000038404000000c2040000012102
  | 8, 15 => 0x2000000e1020000000000800000000040000014202000005510200000800810000025440800000aa2040000012102
  | 9, 0 => 0x400000000040000000002000000000100000000004000000000400000000020000000000800000000080000000004000000000100000000010000000000800000000040000000002000000000080000000008000000000000000000020000000000800000000000000000004000000000000000000010000000000000000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 90 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 653 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 653 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 497 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 497 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 34 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 34 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919895084940255476831087493120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109892__k11_aux

theorem PEqualNP.Outside.V_meta_109892__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895084940255476831087493120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895084940255476831087493120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109892__k11_aux.upper, PEqualNP.Outside.V_meta_109892__k11_aux.lower⟩

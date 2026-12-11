import Example
open FrozenReach.Example
#eval ("t=9, since=0",account (prices.take 10) 0)
#eval ("t=9, since=4",account (prices.take 10) 4)
#eval ("t=10, since=4",account prices 4)

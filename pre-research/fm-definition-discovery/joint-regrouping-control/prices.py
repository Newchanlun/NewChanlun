import csv,sys
from fractions import Fraction as F
with open(sys.argv[1]) as f:
 rows=list(csv.DictReader(f,delimiter='\t'))
assert len(rows)==1106
for row in rows:
 a,b,c,d=(F(row[k]) for k in 'abcd')
 west,east=(a+d)/2,(b+c)/2
 assert west==east==(west+east)/2==F(row['index'])
 if int(row['quote_no'])>=1103:
  print(row['branch'],row['quote_no'],row['index'],row['west'],row['east'],west,east,sep='\t')
